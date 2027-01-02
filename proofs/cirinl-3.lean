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

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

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

theorem cirinl_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (Circle 1) (LTromino s))} 2 := by
  constructor
  · have hdisj_c : ∀ (c d : ℝ²), 4 ≤ (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 →
        Disjoint ((fun p => p + c) '' Circle 1) ((fun p => p + d) '' Circle 1) := by
      intro c d hcd
      rw [Set.disjoint_left]
      rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
      have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
      have hp'0 : p' 0 ^ 2 + p' 1 ^ 2 < 1 := by simpa [Circle] using hp'
      have hx := congrArg (fun z : ℝ² => z 0) hq
      have hy := congrArg (fun z : ℝ² => z 1) hq
      simp only [PiLp.add_apply] at hx hy
      have hdx : (p 0 - p' 0) ^ 2 = (d 0 - c 0) ^ 2 := by
        have h1 : p 0 - p' 0 = d 0 - c 0 := by linarith [hx]
        rw [h1]
      have hdy : (p 1 - p' 1) ^ 2 = (d 1 - c 1) ^ 2 := by
        have h1 : p 1 - p' 1 = d 1 - c 1 := by linarith [hy]
        rw [h1]
      nlinarith [sq_nonneg (p 0 + p' 0), sq_nonneg (p 1 + p' 1)]
    refine ⟨⟨![⟨Equiv.addRight !₂[1, 1], ?_⟩, ⟨Equiv.addRight !₂[3, 1], ?_⟩,
        ⟨Equiv.addRight !₂[1, 3], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[1, 1]) (y + !₂[1, 1]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[3, 1]) (y + !₂[3, 1]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[1, 3]) (y + !₂[1, 3]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, 1]) '' Circle 1)
          ((fun p => p + !₂[3, 1]) '' Circle 1)
        apply hdisj_c !₂[1, 1] !₂[3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, 1]) '' Circle 1)
          ((fun p => p + !₂[1, 3]) '' Circle 1)
        apply hdisj_c !₂[1, 1] !₂[1, 3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[3, 1]) '' Circle 1)
          ((fun p => p + !₂[1, 1]) '' Circle 1)
        apply hdisj_c !₂[3, 1] !₂[1, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[3, 1]) '' Circle 1)
          ((fun p => p + !₂[1, 3]) '' Circle 1)
        apply hdisj_c !₂[3, 1] !₂[1, 3]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, 3]) '' Circle 1)
          ((fun p => p + !₂[1, 1]) '' Circle 1)
        apply hdisj_c !₂[1, 3] !₂[1, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, 3]) '' Circle 1)
          ((fun p => p + !₂[3, 1]) '' Circle 1)
        apply hdisj_c !₂[1, 3] !₂[3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        norm_num
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        have hb0 : |p 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
        have hb1 : |p 1| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) (by norm_num)
        rw [abs_lt] at hb0 hb1
        change (p + !₂[1, 1]) ∈ LTromino 2
        refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        have hb0 : |p 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
        have hb1 : |p 1| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) (by norm_num)
        rw [abs_lt] at hb0 hb1
        change (p + !₂[3, 1]) ∈ LTromino 2
        refine ⟨?_, ?_, ?_, ?_, Or.inr ?_⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        have hb0 : |p 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
        have hb1 : |p 1| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) (by norm_num)
        rw [abs_lt] at hb0 hb1
        change (p + !₂[1, 3]) ∈ LTromino 2
        refine ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have himg : ∀ (i : Fin 3) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < 1 →
        q ∈ P.embeddings i '' Circle 1 := by
      intro i q hq
      refine ⟨(P.embeddings i).symm q, ?_, by simp⟩
      have hd : dist ((P.embeddings i).symm q) !₂[0, 0] < 1 := by
        have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm q) !₂[0, 0]
        simp only [IsometryEquiv.apply_symm_apply] at h1
        rw [h1] at hq
        exact hq
      have h2 : ((P.embeddings i).symm q) 0 ^ 2 + ((P.embeddings i).symm q) 1 ^ 2
          = dist ((P.embeddings i).symm q) !₂[0, 0] ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      simpa [Circle] using (show ((P.embeddings i).symm q) 0 ^ 2
        + ((P.embeddings i).symm q) 1 ^ 2 < 1 by
        rw [h2]
        have hdnn : (0:ℝ) ≤ dist ((P.embeddings i).symm q) !₂[0, 0] := dist_nonneg
        nlinarith [mul_pos (sub_pos.mpr hd)
          (show (0:ℝ) < 1 + dist ((P.embeddings i).symm q) !₂[0, 0] by linarith)])
    have hmem : ∀ (i : Fin 3) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < 1 →
        q ∈ LTromino s :=
      fun i q hq => P.inside i (himg i q hq)
    -- limit lemma: a + t < b for all t in [0,1) gives a + 1 ≤ b
    have hlim : ∀ a b : ℝ, (∀ t : ℝ, 0 ≤ t → t < 1 → a + t < b) → a + 1 ≤ b := by
      intro a b h
      by_contra hlt
      rw [not_le] at hlt
      set t := (max (b - a) 0 + 1) / 2 with ht
      have ht1 : t < 1 := by
        have h1 : max (b - a) 0 < 1 := max_lt (by linarith) (by norm_num)
        linarith
      have ht0 : 0 ≤ t := by
        have h1 : (0:ℝ) ≤ max (b - a) 0 := le_max_right _ _
        linarith
      have hgt : b - a < t := by
        have h1 : b - a ≤ max (b - a) 0 := le_max_left _ _
        have h2 : max (b - a) 0 < 1 := max_lt (by linarith) (by norm_num)
        linarith
      have := h t ht0 ht1
      linarith
    -- points at distance t from a center, in the four axis directions
    have hpt : ∀ (i : Fin 3) (t : ℝ) (v : ℝ²), 0 ≤ t → t < 1 → ‖v‖ = 1 →
        P.embeddings i !₂[0, 0] + t • v ∈ LTromino s := by
      intro i t v ht0 ht1 hv
      apply hmem i
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hv, mul_one]
      exact ht1
    have hnorm1 : ‖(!₂[1, 0] : ℝ²)‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    have hnorm2 : ‖(!₂[0, 1] : ℝ²)‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    -- center coordinates are at least 1
    have hge1 : ∀ i : Fin 3, 1 ≤ (P.embeddings i !₂[0, 0]) 0
        ∧ 1 ≤ (P.embeddings i !₂[0, 0]) 1 := by
      intro i
      constructor
      · have h := hlim (-((P.embeddings i !₂[0, 0]) 0)) 0 (fun t ht0 ht1 => by
          have hq := hpt i t (-(!₂[1, 0] : ℝ²)) ht0 ht1 (by rw [norm_neg]; exact hnorm1)
          have hx : 0 < (P.embeddings i !₂[0, 0] + t • (-(!₂[1, 0] : ℝ²))) 0 := hq.1
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            smul_eq_mul, mul_one] at hx
          linarith)
        linarith
      · have h := hlim (-((P.embeddings i !₂[0, 0]) 1)) 0 (fun t ht0 ht1 => by
          have hq := hpt i t (-(!₂[0, 1] : ℝ²)) ht0 ht1 (by rw [norm_neg]; exact hnorm2)
          have hy : 0 < (P.embeddings i !₂[0, 0] + t • (-(!₂[0, 1] : ℝ²))) 1 := hq.2.2.1
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            smul_eq_mul, mul_one] at hy
          linarith)
        linarith
    -- if a center coordinate is at least s, the other is at most s - 1
    have hor : ∀ i : Fin 3, s ≤ (P.embeddings i !₂[0, 0]) 0 →
        (P.embeddings i !₂[0, 0]) 1 + 1 ≤ s := by
      intro i hi
      apply hlim
      intro t ht0 ht1
      have hq := hpt i t !₂[0, 1] ht0 ht1 hnorm2
      rcases hq.2.2.2.2 with h | h
      · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_zero, add_zero] at h
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_one] at h
        linarith
    have hor' : ∀ i : Fin 3, s ≤ (P.embeddings i !₂[0, 0]) 1 →
        (P.embeddings i !₂[0, 0]) 0 + 1 ≤ s := by
      intro i hi
      apply hlim
      intro t ht0 ht1
      have hq := hpt i t !₂[1, 0] ht0 ht1 hnorm1
      rcases hq.2.2.2.2 with h | h
      · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_one] at h
        linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul, mul_zero, add_zero] at h
        linarith
    -- so for s < 2 every center lies in [1, s) × [1, s)
    have hbox : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 0 < s
        ∧ (P.embeddings i !₂[0, 0]) 1 < s := by
      intro i
      constructor
      · by_contra hlt
        rw [not_lt] at hlt
        have h1 := hor i hlt
        have h2 := (hge1 i).2
        linarith
      · by_contra hlt
        rw [not_lt] at hlt
        have h1 := hor' i hlt
        have h2 := (hge1 i).1
        linarith
    -- pairwise center distance at least 2, by the midpoint argument
    have hdist : ∀ i j : Fin 3, i ≠ j →
        4 ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have hdist2 : 2 ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
        by_contra hlt
        rw [not_le] at hlt
        set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
        have hdmi : dist m (P.embeddings i !₂[0, 0]) < 1 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings i !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm, dist_comm]
          linarith
        have hdmj : dist m (P.embeddings j !₂[0, 0]) < 1 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings j !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm]
          linarith
        exact Set.disjoint_left.mp (P.disjoint hij) (himg i m hdmi) (himg j m hdmj)
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      rw [← h1]
      have hdnn : (0:ℝ) ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) :=
        dist_nonneg
      nlinarith [hdist2, hdnn]
    have hd01 := hdist 0 1 (by decide)
    have hx0 := (hge1 0).1
    have hx1 := (hge1 1).1
    have hy0 := (hge1 0).2
    have hy1 := (hge1 1).2
    have hx0' := (hbox 0).1
    have hx1' := (hbox 1).1
    have hy0' := (hbox 0).2
    have hy1' := (hbox 1).2
    have hs1 : 1 < s := by linarith
    have hdx : ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
        < (s - 1) ^ 2 := by
      nlinarith [mul_pos (show (0:ℝ) < s - 1
          - ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) by linarith)
        (show (0:ℝ) < s - 1
          + ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) by linarith)]
    have hdy : ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2
        < (s - 1) ^ 2 := by
      nlinarith [mul_pos (show (0:ℝ) < s - 1
          - ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) by linarith)
        (show (0:ℝ) < s - 1
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) by linarith)]
    nlinarith [mul_pos (show (0:ℝ) < 2 - s by linarith)
      (show (0:ℝ) < s by linarith)]

end SquarePacking
