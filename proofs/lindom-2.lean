/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/-- A domino, the rectangle of sides `2 * side` and `side`, without its border. -/
def Domino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < side}

/-- An L-tromino, the square of side `2 * side` minus one of its four quarters,
without its border: three squares of side `side`. -/
def LTromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < 2 * side ∧ (p 0 < side ∨ p 1 < side)}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

theorem lindom_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (LTromino 1) (Domino s))} 2 := by
  constructor
  · refine ⟨⟨![⟨Equiv.addRight !₂[0, 0], ?_⟩,
        ⟨⟨fun p => !₂[4 - p 0, 2 - p 1], fun q => !₂[4 - q 0, 2 - q 1], ?_, ?_⟩, ?_⟩],
      ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 0]) (y + !₂[0, 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro p
      ext i
      fin_cases i <;> simp
    · intro q
      ext i
      fin_cases i <;> simp
    · apply Isometry.of_dist_eq
      intro x y
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      congr 1
      simp only [sq_abs]
      ring
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · show Disjoint ((fun p => p + !₂[0, 0]) '' LTromino 1)
          ((fun p => !₂[4 - p 0, 2 - p 1]) '' LTromino 1)
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have hx := congrArg (fun z : ℝ² => z 0) hq
        simp only [PiLp.add_apply, Matrix.cons_val_zero] at hx
        have hp2 : p 0 < 2 * 1 := hp.2.1
        have hp'2 : p' 0 < 2 * 1 := hp'.2.1
        linarith
      · show Disjoint ((fun p => !₂[4 - p 0, 2 - p 1]) '' LTromino 1)
          ((fun p => p + !₂[0, 0]) '' LTromino 1)
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have hx := congrArg (fun z : ℝ² => z 0) hq
        simp only [PiLp.add_apply, Matrix.cons_val_zero] at hx
        have hp2 : p 0 < 2 * 1 := hp.2.1
        have hp'2 : p' 0 < 2 * 1 := hp'.2.1
        linarith
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        show p + !₂[0, 0] ∈ Domino 2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      · rintro q ⟨p, hp, rfl⟩
        show !₂[4 - p 0, 2 - p 1] ∈ Domino 2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons] <;> linarith [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    set f := P.embeddings 0 with hf
    -- inner products are preserved by f (translated to fix 0)
    have hnorm : ∀ p : ℝ², ‖f p - f 0‖ = ‖p‖ := by
      intro p
      rw [← dist_eq_norm, f.dist_eq]
      simp [dist_eq_norm]
    have hinner : ∀ p q : ℝ²,
        @inner ℝ ℝ² _ (f p - f 0) (f q - f 0) = @inner ℝ ℝ² _ p q := by
      intro p q
      have h1 := norm_sub_sq_real (f p - f 0) (f q - f 0)
      have h2 := norm_sub_sq_real p q
      have h3 : (f p - f 0) - (f q - f 0) = f p - f q := by abel
      rw [h3] at h1
      have h4 : ‖f p - f q‖ = ‖p - q‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm, f.dist_eq]
      rw [h4, hnorm p, hnorm q] at h1
      linarith
    set e1 : ℝ² := f !₂[1, 0] - f 0 with he1
    set e2 : ℝ² := f !₂[0, 1] - f 0 with he2
    have hcoord : ∀ p : ℝ², @inner ℝ ℝ² _ p !₂[1, 0] = p 0
        ∧ @inner ℝ ℝ² _ p !₂[0, 1] = p 1 := by
      intro p
      constructor <;> simp only [PiLp.inner_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        RCLike.inner_apply, RCLike.conj_to_real] <;> norm_num
    have hbasis : ∀ p : ℝ², f p = f 0 + p 0 • e1 + p 1 • e2 := by
      intro p
      have hgp : f p - f 0 = p 0 • e1 + p 1 • e2 := by
        have hnorm0 : ‖(f p - f 0) - (p 0 • e1 + p 1 • e2)‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real]
          have hi1 : @inner ℝ ℝ² _ (f p - f 0) e1 = p 0 := by
            rw [he1, hinner p !₂[1, 0]]
            exact (hcoord p).1
          have hi2 : @inner ℝ ℝ² _ (f p - f 0) e2 = p 1 := by
            rw [he2, hinner p !₂[0, 1]]
            exact (hcoord p).2
          have he11 : @inner ℝ ℝ² _ e1 e1 = 1 := by
            rw [he1, hinner !₂[1, 0] !₂[1, 0]]
            simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
            norm_num
          have he22 : @inner ℝ ℝ² _ e2 e2 = 1 := by
            rw [he2, hinner !₂[0, 1] !₂[0, 1]]
            simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
            norm_num
          have he12 : @inner ℝ ℝ² _ e1 e2 = 0 := by
            rw [he1, he2, hinner !₂[1, 0] !₂[0, 1]]
            simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
            norm_num
          have hgg : ‖f p - f 0‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
            rw [hnorm p, EuclideanSpace.norm_eq]
            simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
            rw [Real.sq_sqrt (by positivity)]
          have hcross : @inner ℝ ℝ² _ (f p - f 0) (p 0 • e1 + p 1 • e2)
              = p 0 ^ 2 + p 1 ^ 2 := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hi1, hi2]
            ring
          have hself : ‖p 0 • e1 + p 1 • e2‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
            have he21 : @inner ℝ ℝ² _ e2 e1 = 0 := by
              rw [real_inner_comm]
              exact he12
            rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
              inner_add_right, real_inner_smul_left, real_inner_smul_left,
              real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
              real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
              he11, he22, he12, he21]
            ring
          rw [hgg, hcross, hself]
          ring
        have : ‖(f p - f 0) - (p 0 • e1 + p 1 • e2)‖ = 0 := by
          nlinarith [norm_nonneg ((f p - f 0) - (p 0 • e1 + p 1 • e2))]
        have hsub : (f p - f 0) - (p 0 • e1 + p 1 • e2) = 0 :=
          norm_eq_zero.mp this
        exact sub_eq_zero.mp hsub
      have h1 := congrArg (· + f 0) hgp
      rw [sub_add_cancel] at h1
      rw [h1]
      abel
    -- y-coordinates: (f p) 1 = A + p0 * a + p1 * b with a^2 + b^2 = 1
    set A : ℝ := (f 0) 1 with hA
    set a : ℝ := e1 1 with ha
    set b : ℝ := e2 1 with hb
    have hy : ∀ p : ℝ², (f p) 1 = A + p 0 * a + p 1 * b := by
      intro p
      rw [hbasis p]
      simp only [hA, ha, hb, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hab : a ^ 2 + b ^ 2 = 1 := by
      have he11 : (e1 0) ^ 2 + a ^ 2 = 1 := by
        have h : @inner ℝ ℝ² _ e1 e1 = 1 := by
          rw [he1, hinner !₂[1, 0] !₂[1, 0]]
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          norm_num
        rw [show @inner ℝ ℝ² _ e1 e1 = e1 0 * e1 0 + e1 1 * e1 1 from by
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          ] at h
        nlinarith [h]
      have he22 : (e2 0) ^ 2 + b ^ 2 = 1 := by
        have h : @inner ℝ ℝ² _ e2 e2 = 1 := by
          rw [he2, hinner !₂[0, 1] !₂[0, 1]]
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          norm_num
        rw [show @inner ℝ ℝ² _ e2 e2 = e2 0 * e2 0 + e2 1 * e2 1 from by
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          ] at h
        nlinarith [h]
      have he12 : e1 0 * e2 0 + a * b = 0 := by
        have h : @inner ℝ ℝ² _ e1 e2 = 0 := by
          rw [he1, he2, hinner !₂[1, 0] !₂[0, 1]]
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          norm_num
        rw [show @inner ℝ ℝ² _ e1 e2 = e1 0 * e2 0 + e1 1 * e2 1 from by
          simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, RCLike.inner_apply, RCLike.conj_to_real]
          ring] at h
        exact h
      have hprod : (e1 0 * e2 0) ^ 2 = (a * b) ^ 2 := by
        have h1 : e1 0 * e2 0 = -(a * b) := by linarith [he12]
        rw [h1]
        ring
      nlinarith [hprod, he11, he22]
    have ha1 : |a| ≤ 1 := by
      have h : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
      nlinarith [sq_abs a, abs_nonneg a]
    have hb1 : |b| ≤ 1 := by
      have h : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
      nlinarith [sq_abs b, abs_nonneg b]
    -- five near-corner points of the L, images in the domino strip
    set ε : ℝ := min (1 / 8) ((2 - s) / 4) with hε
    have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
    have hε1 : ε ≤ 1 / 8 := min_le_left _ _
    have hε2 : ε ≤ (2 - s) / 4 := min_le_right _ _
    have hL : s < 2 - 2 * ε := by linarith
    have hmem : ∀ p : ℝ², p ∈ LTromino 1 → 0 < (f p) 1 ∧ (f p) 1 < s := by
      intro p hp
      have h := P.inside 0 ⟨p, hp, rfl⟩
      exact ⟨h.2.2.1, h.2.2.2⟩
    have hP := hmem !₂[ε, ε] (by
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        linarith)
    have hS := hmem !₂[2 - ε, ε] (by
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        linarith)
    have hT := hmem !₂[ε, 2 - ε] (by
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        linarith)
    have hQ := hmem !₂[2 - ε, 1 - ε] (by
      refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        linarith)
    have hR := hmem !₂[1 - ε, 2 - ε] (by
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] <;>
        linarith)
    rw [hy] at hP hS hT hQ hR
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hP hS hT hQ hR
    -- differences of y-coordinates
    set L : ℝ := 2 - 2 * ε with hLdef
    set m : ℝ := 1 - 2 * ε with hmdef
    have hLpos : 0 < L := by linarith
    have hmpos : 0 < m := by linarith
    have hD3 : (A + (2 - ε) * a + (1 - ε) * b) - (A + ε * a + ε * b) = L * a + m * b := by
      rw [hLdef, hmdef]; ring
    have hD4 : (A + (1 - ε) * a + (2 - ε) * b) - (A + ε * a + ε * b) = m * a + L * b := by
      rw [hLdef, hmdef]; ring
    have hD1 : (A + (2 - ε) * a + ε * b) - (A + ε * a + (2 - ε) * b) = L * (a - b) := by
      rw [hLdef]; ring
    -- key estimates
    have hkey : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ≤ x → x ^ 2 + y ^ 2 = 1 →
        L ≤ L * x + m * y := by
      intro x y hx hy hyx hxy
      have hnn : 0 ≤ L * x + m * y :=
        add_nonneg (mul_nonneg hLpos.le hx) (mul_nonneg hmpos.le hy)
      have hsq : L ^ 2 ≤ (L * x + m * y) ^ 2 := by
        have hdiff : (L * x + m * y) ^ 2 - L ^ 2
            = 2 * L * m * x * y - (L ^ 2 - m ^ 2) * y ^ 2 := by
          linear_combination L ^ 2 * hxy
        have hcoeff : 0 ≤ 2 * L * m - (L ^ 2 - m ^ 2) := by
          have heq : 2 * L * m - (L ^ 2 - m ^ 2) = 1 - 8 * ε + 8 * ε ^ 2 := by
            rw [hLdef, hmdef]; ring
          rw [heq]
          nlinarith only [hε0, hε1, sq_nonneg ε]
        have hnonneg : 0 ≤ 2 * L * m * x * y - (L ^ 2 - m ^ 2) * y ^ 2 := by
          have h1 : 0 ≤ (2 * L * m) * (y * (x - y)) :=
            mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hLpos.le) hmpos.le) (mul_nonneg hy (sub_nonneg.mpr hyx))
          have h2 : 0 ≤ y ^ 2 * (2 * L * m - (L ^ 2 - m ^ 2)) :=
            mul_nonneg (sq_nonneg y) hcoeff
          nlinarith only [h1, h2]
        linarith only [hdiff, hnonneg]
      nlinarith only [hsq, hnn, hLpos]
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · by_cases hba : b ≤ a
      · have h := hkey a b ha0 hb0 hba hab
        linarith only [hP.1, hQ.2, hD3, h, hL]
      · have h := hkey b a hb0 ha0 (le_of_not_ge hba) (by rw [add_comm]; exact hab)
        linarith only [hP.1, hR.2, hD4, h, hL]
    · have hb0' : b < 0 := lt_of_not_ge hb0
      have hab1 : 1 ≤ a - b := by
        have hsq : 1 ≤ (a - b) ^ 2 := by
          nlinarith only [hab, mul_nonpos_of_nonneg_of_nonpos ha0 hb0'.le]
        nlinarith only [hsq, ha0, hb0']
      have h : L ≤ L * (a - b) := by nlinarith only [hLpos, hab1]
      linarith only [hS.2, hT.1, hD1, h, hL]
    · have ha0' : a < 0 := lt_of_not_ge ha0
      have hab1 : 1 ≤ b - a := by
        have hsq : 1 ≤ (b - a) ^ 2 := by
          nlinarith only [hab, mul_nonpos_of_nonpos_of_nonneg ha0'.le hb0]
        nlinarith only [hsq, ha0', hb0]
      have h : L ≤ L * (b - a) := by nlinarith only [hLpos, hab1]
      linarith only [hT.2, hS.1, hD1, h, hL]
    · have ha0' : a < 0 := lt_of_not_ge ha0
      have hb0' : b < 0 := lt_of_not_ge hb0
      by_cases hba : b ≤ a
      · have h := hkey (-b) (-a) (by linarith only [hb0']) (by linarith only [ha0'])
          (by linarith only [hba]) (by nlinarith only [hab])
        linarith only [hR.1, hP.2, hD4, h, hL]
      · have h := hkey (-a) (-b) (by linarith only [ha0']) (by linarith only [hb0'])
          (by linarith only [le_of_not_ge hba]) (by nlinarith only [hab])
        linarith only [hQ.1, hP.2, hD3, h, hL]

end SquarePacking
