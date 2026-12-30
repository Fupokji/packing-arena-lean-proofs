#!/usr/bin/env python3
"""Token-free Packing Arena Lean pipeline. No LLM in the loop per case.

  python3 pipeline.py classify          # counts by template class -> queue.json
  python3 pipeline.py gen <family> <n>  # statement file proofs/<family>-<n>.lean
                                        # (proof body from templates/<class>.lean if present, else sorry)
  python3 pipeline.py matrix <class> [limit]  # .github/workflows/batch.yml (matrix, <=256 jobs)
  PA_KEY=... python3 pipeline.py submit certs.zip   # unzip certs, submit, ledger.jsonl, counts only
"""
import csv, json, math, re, sys, zipfile, urllib.request, urllib.error
from pathlib import Path

ROOT = Path(__file__).parent
FAM = {f['id']: f for f in json.load(open(ROOT/'families.json'))['families']}
ROWS = list(csv.DictReader(open(ROOT/'lean_targets.csv')))
POLY = {'square','domino','l-tromino','t-tetromino','x-pentomino','tan'}
SHAPES = {'circle':'Circle (Real.toNNReal %s)','semicircle':'Semicircle (Real.toNNReal %s)',
 'quarter-circle':'QuarterCircle (Real.toNNReal %s)','triangle':'RegularPolygon 3 %s',
 'square':'Square %s','pentagon':'RegularPolygon 5 %s','hexagon':'RegularPolygon 6 %s',
 'heptagon':'RegularPolygon 7 %s','octagon':'RegularPolygon 8 %s','tan':'Tan %s',
 'domino':'Domino %s','l-tromino':'LTromino %s','t-tetromino':'TTetromino %s',
 'x-pentomino':'XPentomino %s'}

def classify(r):
    f = FAM[r['family']]; n = int(r['n']); v = r['value']
    if re.fullmatch(r'\d+\.\d+', v): return 'decimal-value (check exactness first)'
    if f['piece'] in POLY and f['container'] in POLY:
        return f"poly-{f['piece']}-in-{f['container']}"
    if n == 1: return f"one-{f['piece']}-in-{f['container']}"
    return f"hard-{f['piece']}-in-{f['container']}"

def lean_value(v):
    # CSV value -> Lean expression (same forms lean.py emits for these)
    v = v.replace('sqrt(', '√(')
    return v

def statement(r):
    f = FAM[r['family']]
    piece = SHAPES[f['piece']].replace('(Real.toNNReal %s)', '%s') % 1
    cont = SHAPES[f['container']] % 's'
    val = lean_value(r['value'])
    if not re.fullmatch(r'[\d.]+', val): val = f'({val})'
    return (f"theorem {r['family']}_{r['n']}_optimal :\n    IsLeast\n"
            f"      {{s : ℝ | Nonempty (Packing {r['n']} ({piece}) ({cont}))}} {val} := by\n")

def gen(r):
    text = (ROOT/'Definitions.lean').read_text()
    head, ns, body = text.partition("\nnamespace SquarePacking\n\n")
    head = head.replace("public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic\n",
        "public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic\npublic import Mathlib.Tactic\n")
    thm = statement(r)
    blocks = body.rstrip("\n").split("\n\n")
    def name(b):
        m = re.search(r'^(?:def|structure) (\w+)', b, re.M); return m.group(1) if m else None
    needed, seen = set(re.findall(r'\w+', thm)), None
    while needed != seen:
        seen = set(needed)
        for b in blocks:
            if name(b) in seen: needed.update(re.findall(r'\w+', b))
    chosen = [b for b in blocks if name(b) in needed]
    tpl = ROOT/'templates'/f"{classify(r)}.lean"
    proof = tpl.read_text() if tpl.exists() else "  sorry\n"
    # template placeholders: {family} {n} {value} {piece} {container}
    f = FAM[r['family']]
    proof = proof.format(family=r['family'], n=r['n'], value=r['value'],
                         piece=f['piece'], container=f['container'])
    out = head + ns + "\n\n".join(chosen) + "\n\n" + thm + proof + "\nend SquarePacking\n"
    p = ROOT/'proofs'/f"{r['family']}-{r['n']}.lean"; p.write_text(out); return p

def matrix(cls, limit=256):
    rows = [r for r in ROWS if classify(r) == cls][:limit]
    for r in rows: gen(r)
    inc = "\n".join(f"          - {{family: {r['family']}, n: {r['n']}, proof: proofs/{r['family']}-{r['n']}.lean}}"
                    for r in rows)
    yml = f"""name: packing arena batch
on: workflow_dispatch
jobs:
  certify:
    strategy:
      fail-fast: false
      matrix:
        include:
{inc}
    permissions:
      contents: read
      id-token: write
      attestations: write
    uses: Darkstorme697/PackingArena-Verify/.github/workflows/certify.yml@main
    with:
      family: ${{{{ matrix.family }}}}
      n: ${{{{ matrix.n }}}}
      kind: optimal
      proof: ${{{{ matrix.proof }}}}
  collect:
    needs: certify
    if: always()
    runs-on: ubuntu-24.04
    steps:
      - uses: actions/download-artifact@v4
        with:
          pattern: '*.certificate.json'
          path: certs
          merge-multiple: true
      - uses: actions/upload-artifact@v4
        with:
          name: certificates
          path: certs
"""
    d = ROOT/'.github/workflows'; d.mkdir(parents=True, exist_ok=True)
    (d/'batch.yml').write_text(yml)
    print(f"matrix: {len(rows)} jobs, class {cls}")

def submit(zpath):
    import os
    key = os.environ['PA_KEY']
    ledger = ROOT/'ledger.jsonl'
    done = set()
    if ledger.exists():
        done = {json.loads(l)['case'] for l in ledger.read_text().splitlines() if l}
    counts = {'submitted':0,'skipped':0,'error':0}
    with zipfile.ZipFile(zpath) as z:
        for name in z.namelist():
            m = re.search(r'([a-z]+)-(\d+)-optimal\.certificate\.json$', name)
            if not m: continue
            fam, n = m.group(1), int(m.group(2)); case = f"{fam}-{n}"
            if case in done: counts['skipped'] += 1; continue
            cert = json.loads(z.read(name))
            import base64
            pred = json.loads(base64.b64decode(cert['dsseEnvelope']['payload']))['predicate']
            def fix(x):
                if isinstance(x, bool): return x
                if isinstance(x, int) and abs(x) > 100000: return str(x)
                if isinstance(x, list): return [fix(i) for i in x]
                if isinstance(x, dict): return {k: fix(v) for k, v in x.items()}
                return x
            payload = {"format":"packing-arena-contribution-1",
                       "case": pred['case'], "kind":"optimality",
                       "value": pred['value'], "certificate": fix(cert)}
            body = json.dumps({"key":key,"payload":payload,"ai":True}).encode()
            req = urllib.request.Request(
                "https://xmdxifmetlunjegcxihx.supabase.co/rest/v1/rpc/agent_submit", body,
                {"Content-Type":"application/json",
                 "apikey":"sb_publishable_whoZkiuXs32Dq7GXPBZPug_fN4sjwiv","Connection":"close"})
            try:
                res = json.load(urllib.request.urlopen(req, timeout=60))
                counts['submitted'] += 1
                with open(ledger,'a') as fh:
                    fh.write(json.dumps({"case":case, **res})+"\n")
            except urllib.error.HTTPError as e:
                counts['error'] += 1
                print(case, e.code, e.read().decode()[:200])
    print(counts)

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'classify':
        from collections import Counter
        c = Counter(classify(r) for r in ROWS)
        for k, v in c.most_common(): print(v, k)
        json.dump([dict(r, cls=classify(r)) for r in ROWS], open(ROOT/'queue.json','w'))
    elif cmd == 'gen':
        r = next(r for r in ROWS if r['family']==sys.argv[2] and r['n']==sys.argv[3])
        print(gen(r))
    elif cmd == 'matrix':
        matrix(sys.argv[2], int(sys.argv[3]) if len(sys.argv)>3 else 256)
    elif cmd == 'submit':
        submit(sys.argv[2])
