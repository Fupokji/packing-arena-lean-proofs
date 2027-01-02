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

/-- An X-pentomino, a cross around the origin, the square of side `3 * side` minus a square of side `side`
at each of its corners, without its border: five squares of side `side`. -/
def XPentomino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | |p 0| < 3 * side / 2 ∧ |p 1| < 3 * side / 2 ∧ (|p 0| < side / 2 ∨ |p 1| < side / 2)}

/-- The regular polygon with `k` sides of length `side`, without its border: the points
that are, in the direction of each side, closer to the centre than that side. -/
def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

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

theorem octinx_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (RegularPolygon 8 1) (XPentomino s))} (1+√(2)) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hnorm_alg : ∀ (s u v x a : ℝ), 0 < s → s < 2 * a → 0 < a → a ≤ u + v →
      x = s ^ 2 / 2 - s * (u + v) + (u ^ 2 + v ^ 2) →
      u ^ 2 ≤ s / 2 * u → v ^ 2 ≤ s / 2 * v → x < a ^ 2 := by
    intro s u v x a hs0 hs ha huv e hu2 hv2
    have hkey : (0:ℝ) < (2 * a - s) * (s + a) :=
      mul_pos (sub_pos.mpr hs) (by linarith only [hs0, ha])
    have hmul := mul_nonneg hs0.le (sub_nonneg.mpr huv)
    ring_nf at hkey hmul ⊢
    linarith only [e, hu2, hv2, hkey, hmul]
  have hfinal_alg : ∀ (a x0 x1 x2 y0 y1 y2 : ℝ),
      (2 * a) ^ 2 ≤ (x0 - x1) ^ 2 + (y0 - y1) ^ 2 →
      (2 * a) ^ 2 ≤ (x0 - x2) ^ 2 + (y0 - y2) ^ 2 →
      (2 * a) ^ 2 ≤ (x1 - x2) ^ 2 + (y1 - y2) ^ 2 →
      x0 ^ 2 + y0 ^ 2 < a ^ 2 → x1 ^ 2 + y1 ^ 2 < a ^ 2 →
      x2 ^ 2 + y2 ^ 2 < a ^ 2 → False := by
    intro a x0 x1 x2 y0 y1 y2 hp01 hp02 hp12 hn0 hn1 hn2
    have hid : ((x0 - x1) ^ 2 + (y0 - y1) ^ 2) + ((x0 - x2) ^ 2 + (y0 - y2) ^ 2)
        + ((x1 - x2) ^ 2 + (y1 - y2) ^ 2)
        = 3 * ((x0 ^ 2 + y0 ^ 2) + (x1 ^ 2 + y1 ^ 2) + (x2 ^ 2 + y2 ^ 2))
        - ((x0 + x1 + x2) ^ 2 + (y0 + y1 + y2) ^ 2) := by ring
    have hs1 := sq_nonneg (x0 + x1 + x2)
    have hs2 := sq_nonneg (y0 + y1 + y2)
    ring_nf at hp01 hp02 hp12 hid hn0 hn1 hn2 hs1 hs2
    nlinarith only [hp01, hp02, hp12, hid, hn0, hn1, hn2, hs1, hs2]
  have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
    have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
      exact Real.tan_pi_div_four
    rw [Real.tan_two_mul] at h1
    have htpos : 0 < Real.tan (Real.pi / 8) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have ht1 : Real.tan (Real.pi / 8) < 1 := by
      have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
        (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.tan_pi_div_four] at h
    have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
      rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
      linarith [h1]
    nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
      sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)), hsqrtpos]
  have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
    norm_num only [Nat.cast_ofNat]
    rw [htan]
    have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by nlinarith [hsqrtpos]
    field_simp
    nlinarith [hsqrt]
  have hcoord : ∀ p : ℝ², p ∈ RegularPolygon 8 1 → |p 0| < (1 + Real.sqrt 2) / 2 ∧ |p 1| < (1 + Real.sqrt 2) / 2 := by
    intro p hp
    have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8)
        + p 1 * Real.sin (2 * Real.pi * i / 8) < (1 + Real.sqrt 2) / 2 := by
      intro i
      have h := hp i
      rwa [hap] at h
    have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
      have h := hb 0
      simpa using h
    have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
      have h := hb 4
      rw [show 2 * Real.pi * (((4:Fin 8):ℕ):ℝ) / 8 = Real.pi by norm_num; ring,
        Real.cos_pi, Real.sin_pi] at h
      simpa using h
    have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
      have h := hb 2
      rw [show 2 * Real.pi * (((2:Fin 8):ℕ):ℝ) / 8 = Real.pi / 2 by norm_num; ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simpa using h
    have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
      have h := hb 6
      rw [show 2 * Real.pi * (((6:Fin 8):ℕ):ℝ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simpa using h
    exact ⟨abs_lt.mpr ⟨by linarith, h0⟩, abs_lt.mpr ⟨by linarith, h2⟩⟩
  have hdisc : ∀ x : ℝ², x 0 ^ 2 + x 1 ^ 2 < ((1 + Real.sqrt 2) / 2) ^ 2 → x ∈ RegularPolygon 8 1 := by
    intro x hx i
    rw [hap]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * i / 8)
    nlinarith [sq_nonneg (x 0 * Real.sin (2 * Real.pi * i / 8)
        - x 1 * Real.cos (2 * Real.pi * i / 8)),
      sq_nonneg (x 0 * Real.cos (2 * Real.pi * i / 8)
        + x 1 * Real.sin (2 * Real.pi * i / 8) + (1 + Real.sqrt 2) / 2), hsqrtpos]
  constructor
  · have hdisj_c : ∀ (c d : ℝ²),
        ((1 + Real.sqrt 2) ≤ |c 0 - d 0| ∨ (1 + Real.sqrt 2) ≤ |c 1 - d 1|) →
        Disjoint ((fun p => p + c) '' RegularPolygon 8 1)
          ((fun p => p + d) '' RegularPolygon 8 1) := by
      intro c d hcd
      rw [Set.disjoint_left]
      rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
      obtain ⟨hb0, hb1⟩ := hcoord p hp
      obtain ⟨hb'0, hb'1⟩ := hcoord p' hp'
      rw [abs_lt] at hb0 hb1 hb'0 hb'1
      have hx := congrArg (fun z : ℝ² => z 0) hq
      have hy := congrArg (fun z : ℝ² => z 1) hq
      simp only [PiLp.add_apply] at hx hy
      rcases hcd with h | h <;> rcases le_abs.mp h with h | h <;>
        nlinarith [hb0.1, hb0.2, hb'0.1, hb'0.2, hb1.1, hb1.2, hb'1.1, hb'1.2]
    refine ⟨⟨![⟨Equiv.addRight !₂[-(1 + Real.sqrt 2), 0], ?_⟩,
        ⟨Equiv.addRight !₂[0, 0], ?_⟩,
        ⟨Equiv.addRight !₂[(1 + Real.sqrt 2), 0], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[-(1 + Real.sqrt 2), 0]) (y + !₂[-(1 + Real.sqrt 2), 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 0]) (y + !₂[0, 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[(1 + Real.sqrt 2), 0]) (y + !₂[(1 + Real.sqrt 2), 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · exact absurd rfl hij
    · intro i
      have hinside_c : ∀ (cx : ℝ), |cx| ≤ 1 + Real.sqrt 2 →
          ∀ q ∈ (fun p => p + !₂[cx, 0]) '' RegularPolygon 8 1,
          q ∈ XPentomino (1 + Real.sqrt 2) := by
        intro cx hcx q hq
        obtain ⟨p, hp, rfl⟩ := hq
        obtain ⟨hb0, hb1⟩ := hcoord p hp
        rw [abs_lt] at hb0 hb1
        rw [abs_le] at hcx
        change (p + !₂[cx, 0]) ∈ XPentomino (1 + Real.sqrt 2)
        simp only [XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rw [abs_lt]; constructor <;> nlinarith only [hb0.1, hb0.2, hcx.1, hcx.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith only [hb1.1, hb1.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith only [hb1.1, hb1.2, hsqrtpos]
      fin_cases i
      · simp only [Fin.isValue, Matrix.cons_val_zero]
        exact hinside_c _ (by rw [abs_le]; constructor <;> nlinarith only [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        exact hinside_c _ (by rw [abs_le]; constructor <;> nlinarith only [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        exact hinside_c _ (by rw [abs_le]; constructor <;> nlinarith only [hsqrtpos])
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have ha_pos : (0:ℝ) < (1 + Real.sqrt 2) / 2 := by nlinarith [hsqrtpos]
    have himage : ∀ (i : Fin 3) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 →
        q ∈ P.embeddings i '' RegularPolygon 8 1 := by
      intro i q hq
      refine ⟨(P.embeddings i).symm q, ?_, by simp⟩
      apply hdisc
      have hd : dist ((P.embeddings i).symm q) !₂[0, 0] < (1 + Real.sqrt 2) / 2 := by
        have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm q) !₂[0, 0]
        simp only [IsometryEquiv.apply_symm_apply] at h1
        rw [h1] at hq
        exact hq
      have h2 : ((P.embeddings i).symm q) 0 ^ 2 + ((P.embeddings i).symm q) 1 ^ 2
          = dist ((P.embeddings i).symm q) !₂[0, 0] ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      rw [h2]
      have hdnn : (0:ℝ) ≤ dist ((P.embeddings i).symm q) !₂[0, 0] := dist_nonneg
      nlinarith [mul_pos (sub_pos.mpr hd)
        (show (0:ℝ) < (1 + Real.sqrt 2) / 2 + dist ((P.embeddings i).symm q) !₂[0, 0]
          by linarith)]
    have hmem : ∀ (i : Fin 3) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 →
        q ∈ XPentomino s := fun i q hq => P.inside i (himage i q hq)
    clear hdisc hcoord hap htan
    have hcenter : ∀ i : Fin 3, P.embeddings i !₂[0, 0] ∈ XPentomino s :=
      fun i => hmem i _ (by simp only [dist_self]; exact ha_pos)
    have hs0 : 0 < s := by
      have h := (hcenter 0).2.1
      have h2 := abs_nonneg ((P.embeddings 0 !₂[0, 0]) 1)
      linarith
    have htest : ∀ (i : Fin 3) (u : ℝ²) (t : ℝ), ‖u‖ = 1 → 0 ≤ t →
        t < (1 + Real.sqrt 2) / 2 →
        P.embeddings i !₂[0, 0] + t • u ∈ XPentomino s := by
      intro i u t hu ht0 ht1
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hu, mul_one]
      exact ht1
    have hbound : ∀ i : Fin 3, |(P.embeddings i !₂[0, 0]) 0| < s / 2
        ∧ |(P.embeddings i !₂[0, 0]) 1| < s / 2 := by
      intro i
      constructor
      · by_contra hge
        rw [not_lt] at hge
        set t := (s / 2 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by linarith only [hs, ht]
        have ht0 : 0 ≤ t := by linarith only [hs0, ha_pos, ht]
        have hq1 := htest i !₂[0, 1] t (by simp [EuclideanSpace.norm_eq]) ht0 ht1
        have hq2 := htest i !₂[0, -1] t (by simp [EuclideanSpace.norm_eq]) ht0 ht1
        have hor1 := hq1.2.2
        have hor2 := hq2.2.2
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
        rcases hor1 with h | h
        · exact absurd h (not_lt.mpr hge)
        · rcases hor2 with h2 | h2
          · exact absurd h2 (not_lt.mpr hge)
          · rw [abs_lt] at h h2; linarith
      · by_contra hge
        rw [not_lt] at hge
        set t := (s / 2 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by linarith only [hs, ht]
        have ht0 : 0 ≤ t := by linarith only [hs0, ha_pos, ht]
        have hq1 := htest i !₂[1, 0] t (by simp [EuclideanSpace.norm_eq]) ht0 ht1
        have hq2 := htest i !₂[-1, 0] t (by simp [EuclideanSpace.norm_eq]) ht0 ht1
        have hor1 := hq1.2.2
        have hor2 := hq2.2.2
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
        rcases hor1 with h | h
        · rcases hor2 with h2 | h2
          · rw [abs_lt] at h h2; linarith
          · exact absurd h2 (not_lt.mpr hge)
        · exact absurd h (not_lt.mpr hge)
    have hcorner : ∀ i : Fin 3,
        ((1 + Real.sqrt 2) / 2) ^ 2
          ≤ (s / 2 - |(P.embeddings i !₂[0, 0]) 0|) ^ 2
          + (s / 2 - |(P.embeddings i !₂[0, 0]) 1|) ^ 2 := by
      intro i
      set m := P.embeddings i !₂[0, 0] with hm
      obtain ⟨σ, hσ, hσx⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ σ * m 0 = |m 0| := by
        by_cases h : 0 ≤ m 0
        · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg (lt_of_not_ge h)]; ring⟩
      obtain ⟨τ, hτ, hτy⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ τ * m 1 = |m 1| := by
        by_cases h : 0 ≤ m 1
        · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h]⟩
        · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg (lt_of_not_ge h)]; ring⟩
      have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hτ2 : τ ^ 2 = 1 := by rcases hτ with rfl | rfl <;> norm_num
      set c : ℝ² := !₂[σ * (s / 2), τ * (s / 2)] with hc
      have hdist2 : dist m c ^ 2
          = (s / 2 - |m 0|) ^ 2 + (s / 2 - |m 1|) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, hc,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have e1 : (m 0 - σ * (s / 2)) ^ 2 = (s / 2 - |m 0|) ^ 2 := by
          have h1 : σ * (m 0 - σ * (s / 2)) = |m 0| - s / 2 := by
            rw [mul_sub, hσx]; ring_nf; rw [hσ2]; ring
          have h2 := congrArg (· ^ 2) h1
          simp only [] at h2
          rw [mul_pow, hσ2, one_mul] at h2
          rw [h2]; ring
        have e2 : (m 1 - τ * (s / 2)) ^ 2 = (s / 2 - |m 1|) ^ 2 := by
          have h1 : τ * (m 1 - τ * (s / 2)) = |m 1| - s / 2 := by
            rw [mul_sub, hτy]; ring_nf; rw [hτ2]; ring
          have h2 := congrArg (· ^ 2) h1
          rw [mul_pow, hτ2, one_mul] at h2
          rw [h2]; ring
        rw [e1, e2]
      have hdist : (1 + Real.sqrt 2) / 2 ≤ dist m c := by
        by_contra hlt
        rw [not_le] at hlt
        set ε := min (s / 2) (((1 + Real.sqrt 2) / 2 - dist m c) / 2) with hε
        have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
        have hεs : ε ≤ s / 2 := min_le_left _ _
        have hεd : ε ≤ ((1 + Real.sqrt 2) / 2 - dist m c) / 2 := min_le_right _ _
        set q : ℝ² := !₂[σ * (s / 2 + ε), τ * (s / 2 + ε)] with hq
        have hqc : dist q c = ε * Real.sqrt 2 := by
          have h1 : dist q c ^ 2 = (ε * Real.sqrt 2) ^ 2 := by
            simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
              hq, hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            have e1 : (σ * (s / 2 + ε) - σ * (s / 2)) ^ 2 = ε ^ 2 := by
              have : σ * (s / 2 + ε) - σ * (s / 2) = σ * ε := by ring
              rw [this, mul_pow, hσ2, one_mul]
            have e2 : (τ * (s / 2 + ε) - τ * (s / 2)) ^ 2 = ε ^ 2 := by
              have : τ * (s / 2 + ε) - τ * (s / 2) = τ * ε := by ring
              rw [this, mul_pow, hτ2, one_mul]
            rw [e1, e2, mul_pow, hsqrt]; ring
          have h2 : (0:ℝ) ≤ ε * Real.sqrt 2 := by positivity
          nlinarith only [dist_nonneg (x := q) (y := c), h1, h2,
            sq_nonneg (dist q c - ε * Real.sqrt 2),
            mul_pos (show (0:ℝ) < dist q c + ε * Real.sqrt 2 by
              have : 0 < ε * Real.sqrt 2 := by positivity
              linarith [dist_nonneg (x := q) (y := c)]) hε0]
        have hqm : dist q m < (1 + Real.sqrt 2) / 2 := by
          have h1 : dist q m ≤ dist q c + dist c m := dist_triangle q c m
          rw [hqc, dist_comm c m] at h1
          have h2 : ε * Real.sqrt 2 < (1 + Real.sqrt 2) / 2 - dist m c := by
            nlinarith only [hεd, hε0, hsqrtpos, hsqrt,
              mul_pos hε0 (show (0:ℝ) < 2 - Real.sqrt 2 by nlinarith [hsqrt, hsqrtpos])]
          linarith
        have hqmem := hmem i q hqm
        have hor := hqmem.2.2
        simp only [hq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hor
        have habs0 : |σ * (s / 2 + ε)| = s / 2 + ε := by
          rw [abs_mul]
          rcases hσ with rfl | rfl <;> simp [abs_of_pos (by linarith : (0:ℝ) < s / 2 + ε)]
        have habs1 : |τ * (s / 2 + ε)| = s / 2 + ε := by
          rw [abs_mul]
          rcases hτ with rfl | rfl <;> simp [abs_of_pos (by linarith : (0:ℝ) < s / 2 + ε)]
        rw [habs0, habs1] at hor
        rcases hor with h | h <;> linarith
      have h1 := pow_le_pow_left₀ ha_pos.le hdist 2
      rw [hdist2] at h1
      exact h1
    clear htest hcenter
    have hpair : ∀ i j : Fin 3, i ≠ j →
        (1 + Real.sqrt 2) ^ 2
          ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have hdist2 : 1 + Real.sqrt 2
          ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
        by_contra hlt
        rw [not_le] at hlt
        set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
        have hdm0 : dist m (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings i !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm, dist_comm]
          linarith
        have hdm1 : dist m (P.embeddings j !₂[0, 0]) < (1 + Real.sqrt 2) / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings j !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm]
          linarith
        have hdij : Disjoint (P.embeddings i '' RegularPolygon 8 1)
            (P.embeddings j '' RegularPolygon 8 1) := P.disjoint hij
        have hmi : m ∈ P.embeddings i '' RegularPolygon 8 1 := himage i m hdm0
        have hmj : m ∈ P.embeddings j '' RegularPolygon 8 1 := himage j m hdm1
        exact Set.disjoint_left.mp hdij hmi hmj
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      have h2 := pow_le_pow_left₀ (by nlinarith [hsqrtpos] : (0:ℝ) ≤ 1 + Real.sqrt 2)
        hdist2 2
      rw [h1] at h2
      exact h2
    have hnorm : ∀ i : Fin 3,
        (P.embeddings i !₂[0, 0]) 0 ^ 2 + (P.embeddings i !₂[0, 0]) 1 ^ 2
          < ((1 + Real.sqrt 2) / 2) ^ 2 := by
      intro i
      obtain ⟨hx, hy⟩ := hbound i
      have hc := hcorner i
      set u := s / 2 - |(P.embeddings i !₂[0, 0]) 0| with hu
      set v := s / 2 - |(P.embeddings i !₂[0, 0]) 1| with hv
      have hu0 : 0 < u := by rw [hu]; linarith
      have hv0 : 0 < v := by rw [hv]; linarith
      have hus : u ≤ s / 2 := by rw [hu]; have := abs_nonneg ((P.embeddings i !₂[0, 0]) 0); linarith
      have hvs : v ≤ s / 2 := by rw [hv]; have := abs_nonneg ((P.embeddings i !₂[0, 0]) 1); linarith
      have huv : (1 + Real.sqrt 2) / 2 ≤ u + v := by
        by_contra hlt
        rw [not_le] at hlt
        nlinarith only [hc, mul_pos (sub_pos.mpr hlt)
          (show (0:ℝ) < (1 + Real.sqrt 2) / 2 + (u + v) by linarith [ha_pos]),
          mul_pos hu0 hv0, sq_nonneg (u - v)]
      have e : (P.embeddings i !₂[0, 0]) 0 ^ 2 + (P.embeddings i !₂[0, 0]) 1 ^ 2
          = s ^ 2 / 2 - s * (u + v) + (u ^ 2 + v ^ 2) := by
        rw [hu, hv]
        rw [← sq_abs ((P.embeddings i !₂[0, 0]) 0), ← sq_abs ((P.embeddings i !₂[0, 0]) 1)]
        ring
      have hu2 : u ^ 2 ≤ s / 2 * u := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hus) hu0.le]
      have hv2 : v ^ 2 ≤ s / 2 * v := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hvs) hv0.le]
      exact hnorm_alg s u v _ _ hs0 (by linarith only [hs]) ha_pos huv e hu2 hv2
    have hp01 := hpair 0 1 (by decide)
    have hp02 := hpair 0 2 (by decide)
    have hp12 := hpair 1 2 (by decide)
    have hp01' : (2 * ((1 + Real.sqrt 2) / 2)) ^ 2
        ≤ ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
        + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2 := by
      ring_nf at hp01 ⊢; linarith only [hp01]
    have hp02' : (2 * ((1 + Real.sqrt 2) / 2)) ^ 2
        ≤ ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
        + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2 := by
      ring_nf at hp02 ⊢; linarith only [hp02]
    have hp12' : (2 * ((1 + Real.sqrt 2) / 2)) ^ 2
        ≤ ((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
        + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2 := by
      ring_nf at hp12 ⊢; linarith only [hp12]
    exact hfinal_alg _ _ _ _ _ _ _ hp01' hp02' hp12' (hnorm 0) (hnorm 1) (hnorm 2)

end SquarePacking
