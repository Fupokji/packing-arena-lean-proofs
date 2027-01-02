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

/-- An L-tromino, the square of side `2 * side` minus one of its four quarters,
without its border: three squares of side `side`. -/
def LTromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < 2 * side ∧ (p 0 < side ∨ p 1 < side)}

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

theorem octinl_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (RegularPolygon 8 1) (LTromino s))} (1+√(2)) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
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
  · refine ⟨⟨![⟨Equiv.addRight !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2], ?_⟩,
        ⟨Equiv.addRight !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2], ?_⟩,
        ⟨Equiv.addRight !₂[(1 + Real.sqrt 2) / 2, 3 * (1 + Real.sqrt 2) / 2], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) (y + !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) (y + !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[(1 + Real.sqrt 2) / 2, 3 * (1 + Real.sqrt 2) / 2]) (y + !₂[(1 + Real.sqrt 2) / 2, 3 * (1 + Real.sqrt 2) / 2]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).1
        have h2 := (hcoord p' hp').1
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + 3 * (1 + Real.sqrt 2) / 2 = p 0 + (1 + Real.sqrt 2) / 2 := hx
        linarith
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).2
        have h2 := (hcoord p' hp').2
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 1) hq
        have hx2 : p' 1 + 3 * (1 + Real.sqrt 2) / 2 = p 1 + (1 + Real.sqrt 2) / 2 := hx
        linarith
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).1
        have h2 := (hcoord p' hp').1
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + (1 + Real.sqrt 2) / 2 = p 0 + 3 * (1 + Real.sqrt 2) / 2 := hx
        linarith
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).1
        have h2 := (hcoord p' hp').1
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + (1 + Real.sqrt 2) / 2 = p 0 + 3 * (1 + Real.sqrt 2) / 2 := hx
        linarith
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).2
        have h2 := (hcoord p' hp').2
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 1) hq
        have hx2 : p' 1 + (1 + Real.sqrt 2) / 2 = p 1 + 3 * (1 + Real.sqrt 2) / 2 := hx
        linarith
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have h1 := (hcoord p hp).1
        have h2 := (hcoord p' hp').1
        rw [abs_lt] at h1 h2
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + 3 * (1 + Real.sqrt 2) / 2 = p 0 + (1 + Real.sqrt 2) / 2 := hx
        linarith
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        have h1 : |p 0| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).1
        have h2 : |p 1| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).2
        rw [abs_lt] at h1 h2
        change (p + !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) ∈ LTromino (1 + Real.sqrt 2)
        refine ⟨?_, ?_, ?_, ?_, Or.inl (by simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; linarith [h1.2, hsqrtpos])⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith [hsqrtpos]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        have h1 : |p 0| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).1
        have h2 : |p 1| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).2
        rw [abs_lt] at h1 h2
        change (p + !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) ∈ LTromino (1 + Real.sqrt 2)
        refine ⟨?_, ?_, ?_, ?_, Or.inr (by simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; linarith [h2.2, hsqrtpos])⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith [hsqrtpos]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        have h1 : |p 0| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).1
        have h2 : |p 1| < (1 + Real.sqrt 2) / 2 := (hcoord p hp).2
        rw [abs_lt] at h1 h2
        change (p + !₂[(1 + Real.sqrt 2) / 2, 3 * (1 + Real.sqrt 2) / 2]) ∈ LTromino (1 + Real.sqrt 2)
        refine ⟨?_, ?_, ?_, ?_, Or.inl (by simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; linarith [h1.2, hsqrtpos])⟩ <;>
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons] <;> linarith [hsqrtpos]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have hmem : ∀ (i : Fin 3) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 → q ∈ LTromino s := by
      intro i q hq
      apply P.inside i
      refine ⟨(P.embeddings i).symm q, ?_, by simp⟩
      apply hdisc
      have hd : dist ((P.embeddings i).symm q) !₂[0, 0] < (1 + Real.sqrt 2) / 2 := by
        have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm q) !₂[0, 0]
        simp only [IsometryEquiv.apply_symm_apply] at h1
        rw [← h1]
        exact hq
      have h2 : ((P.embeddings i).symm q) 0 ^ 2 + ((P.embeddings i).symm q) 1 ^ 2
          = dist ((P.embeddings i).symm q) !₂[0, 0] ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      rw [h2]
      have hdnn : (0:ℝ) ≤ dist ((P.embeddings i).symm q) !₂[0, 0] := dist_nonneg
      nlinarith [mul_pos (sub_pos.mpr hd)
        (show (0:ℝ) < (1 + Real.sqrt 2) / 2 + dist ((P.embeddings i).symm q) !₂[0, 0] by linarith [hsqrtpos])]
    have hpoint : ∀ (m : ℝ²) (t : ℝ) (u : ℝ²), ‖u‖ = 1 → 0 ≤ t →
        dist (m + t • u) m = t := by
      intro m t u hu ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht, hu, mul_one]
    have hnorm_e : ∀ u : ℝ², u = !₂[1, 0] ∨ u = !₂[-1, 0] ∨ u = !₂[0, 1]
        ∨ u = !₂[0, -1] → ‖u‖ = 1 := by
      intro u hu
      rcases hu with rfl | rfl | rfl | rfl <;>
        simp [EuclideanSpace.norm_eq]
    have hcenter : ∀ i : Fin 3, (1 + Real.sqrt 2) / 2 ≤ (P.embeddings i !₂[0, 0]) 0
        ∧ (P.embeddings i !₂[0, 0]) 0 < s
        ∧ (1 + Real.sqrt 2) / 2 ≤ (P.embeddings i !₂[0, 0]) 1
        ∧ (P.embeddings i !₂[0, 0]) 1 < s := by
      intro i
      set m := P.embeddings i !₂[0, 0] with hm
      have hm1 : (1 + Real.sqrt 2) / 2 ≤ m 1 := by
        by_contra hlt
        rw [not_le] at hlt
        set t := (max (m 1) 0 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by
          have h1 : max (m 1) 0 < (1 + Real.sqrt 2) / 2 := max_lt hlt (by linarith [hsqrtpos])
          linarith
        have ht0 : 0 ≤ t := by
          have h1 : (0:ℝ) ≤ max (m 1) 0 := le_max_right _ _
          linarith [hsqrtpos]
        have hgt : m 1 < t := by
          have h1 : m 1 ≤ max (m 1) 0 := le_max_left _ _
          linarith
        have hq := hmem i (m + t • !₂[0, -1]) (by
          rw [hpoint m t !₂[0, -1] (hnorm_e _ (Or.inr (Or.inr (Or.inr rfl)))) ht0]
          exact ht1)
        have hq1 : ((m + t • !₂[0, -1] : ℝ²)) 1 = m 1 - t := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq' : (0:ℝ) < ((m + t • !₂[0, -1] : ℝ²)) 1 := hq.2.2.1
        rw [hq1] at hq'
        linarith
      have hm0 : (1 + Real.sqrt 2) / 2 ≤ m 0 := by
        by_contra hlt
        rw [not_le] at hlt
        set t := (max (m 0) 0 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by
          have h1 : max (m 0) 0 < (1 + Real.sqrt 2) / 2 := max_lt hlt (by linarith [hsqrtpos])
          linarith
        have ht0 : 0 ≤ t := by
          have h1 : (0:ℝ) ≤ max (m 0) 0 := le_max_right _ _
          linarith [hsqrtpos]
        have hgt : m 0 < t := by
          have h1 : m 0 ≤ max (m 0) 0 := le_max_left _ _
          linarith
        have hq := hmem i (m + t • !₂[-1, 0]) (by
          rw [hpoint m t !₂[-1, 0] (hnorm_e _ (Or.inr (Or.inl rfl))) ht0]
          exact ht1)
        have hq0 : ((m + t • !₂[-1, 0] : ℝ²)) 0 = m 0 - t := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq' : (0:ℝ) < ((m + t • !₂[-1, 0] : ℝ²)) 0 := hq.1
        rw [hq0] at hq'
        linarith
      have hm0s : m 0 < s := by
        by_contra hge
        rw [not_lt] at hge
        set t := (max (s - m 1) 0 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have hlt : s - m 1 < (1 + Real.sqrt 2) / 2 := by linarith
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by
          have h1 : max (s - m 1) 0 < (1 + Real.sqrt 2) / 2 := max_lt hlt (by linarith [hsqrtpos])
          linarith
        have ht0 : 0 ≤ t := by
          have h1 : (0:ℝ) ≤ max (s - m 1) 0 := le_max_right _ _
          linarith [hsqrtpos]
        have hgt : s - m 1 < t := by
          have h1 : s - m 1 ≤ max (s - m 1) 0 := le_max_left _ _
          linarith
        have hq := hmem i (m + t • !₂[0, 1]) (by
          rw [hpoint m t !₂[0, 1] (hnorm_e _ (Or.inr (Or.inr (Or.inl rfl)))) ht0]
          exact ht1)
        have hq0 : ((m + t • !₂[0, 1] : ℝ²)) 0 = m 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq1 : ((m + t • !₂[0, 1] : ℝ²)) 1 = m 1 + t := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq' : ((m + t • !₂[0, 1] : ℝ²)) 0 < s
            ∨ ((m + t • !₂[0, 1] : ℝ²)) 1 < s := hq.2.2.2.2
        rw [hq0, hq1] at hq'
        rcases hq' with h | h <;> linarith
      have hm1s : m 1 < s := by
        by_contra hge
        rw [not_lt] at hge
        set t := (max (s - m 0) 0 + (1 + Real.sqrt 2) / 2) / 2 with ht
        have hlt : s - m 0 < (1 + Real.sqrt 2) / 2 := by linarith
        have ht1 : t < (1 + Real.sqrt 2) / 2 := by
          have h1 : max (s - m 0) 0 < (1 + Real.sqrt 2) / 2 := max_lt hlt (by linarith [hsqrtpos])
          linarith
        have ht0 : 0 ≤ t := by
          have h1 : (0:ℝ) ≤ max (s - m 0) 0 := le_max_right _ _
          linarith [hsqrtpos]
        have hgt : s - m 0 < t := by
          have h1 : s - m 0 ≤ max (s - m 0) 0 := le_max_left _ _
          linarith
        have hq := hmem i (m + t • !₂[1, 0]) (by
          rw [hpoint m t !₂[1, 0] (hnorm_e _ (Or.inl rfl)) ht0]
          exact ht1)
        have hq0 : ((m + t • !₂[1, 0] : ℝ²)) 0 = m 0 + t := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq1 : ((m + t • !₂[1, 0] : ℝ²)) 1 = m 1 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
          ring
        have hq' : ((m + t • !₂[1, 0] : ℝ²)) 0 < s
            ∨ ((m + t • !₂[1, 0] : ℝ²)) 1 < s := hq.2.2.2.2
        rw [hq0, hq1] at hq'
        rcases hq' with h | h <;> linarith
      exact ⟨hm0, hm0s, hm1, hm1s⟩
    have hdist : 2 * ((1 + Real.sqrt 2) / 2) ≤ dist (P.embeddings 0 !₂[0, 0]) (P.embeddings 1 !₂[0, 0]) := by
      by_contra hlt
      rw [not_le] at hlt
      set m := (2:ℝ)⁻¹ • (P.embeddings 0 !₂[0, 0] + P.embeddings 1 !₂[0, 0]) with hm
      have hdm : ∀ e : Fin 3, e = 0 ∨ e = 1 →
          dist m (P.embeddings e !₂[0, 0]) < (1 + Real.sqrt 2) / 2 := by
        intro e he
        rw [hm, dist_eq_norm]
        have h1 : (2:ℝ)⁻¹ • (P.embeddings 0 !₂[0, 0] + P.embeddings 1 !₂[0, 0])
            - P.embeddings e !₂[0, 0]
            = (2:ℝ)⁻¹ • (P.embeddings 0 !₂[0, 0] - P.embeddings 1 !₂[0, 0])
              ∨ (2:ℝ)⁻¹ • (P.embeddings 0 !₂[0, 0] + P.embeddings 1 !₂[0, 0])
            - P.embeddings e !₂[0, 0]
            = (2:ℝ)⁻¹ • (P.embeddings 1 !₂[0, 0] - P.embeddings 0 !₂[0, 0]) := by
          rcases he with rfl | rfl
          · right; module
          · left; module
        rcases h1 with h1 | h1 <;>
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm] <;>
          linarith [dist_comm (P.embeddings 0 !₂[0, 0]) (P.embeddings 1 !₂[0, 0])]
      have hmem_img : ∀ e : Fin 3, e = 0 ∨ e = 1 →
          m ∈ P.embeddings e '' RegularPolygon 8 1 := by
        intro e he
        refine ⟨(P.embeddings e).symm m, ?_, by simp⟩
        apply hdisc
        have hd : dist ((P.embeddings e).symm m) !₂[0, 0] < (1 + Real.sqrt 2) / 2 := by
          have h1 := (P.embeddings e).dist_eq ((P.embeddings e).symm m) !₂[0, 0]
          simp only [IsometryEquiv.apply_symm_apply] at h1
          have h2 := hdm e he
          rw [h1] at h2
          exact h2
        have h2 : ((P.embeddings e).symm m) 0 ^ 2 + ((P.embeddings e).symm m) 1 ^ 2
            = dist ((P.embeddings e).symm m) !₂[0, 0] ^ 2 := by
          simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          ring
        rw [h2]
        have hdnn : (0:ℝ) ≤ dist ((P.embeddings e).symm m) !₂[0, 0] := dist_nonneg
        nlinarith [mul_pos (sub_pos.mpr hd)
          (show (0:ℝ) < (1 + Real.sqrt 2) / 2 + dist ((P.embeddings e).symm m) !₂[0, 0]
            by linarith [hsqrtpos])]
      exact Set.disjoint_left.mp (P.disjoint (by decide : (0:Fin 3) ≠ 1))
        (hmem_img 0 (Or.inl rfl)) (hmem_img 1 (Or.inr rfl))
    have hc0 := hcenter 0
    have hc1 := hcenter 1
    have hpair : (2 * ((1 + Real.sqrt 2) / 2)) ^ 2
        ≤ ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2 := by
      have h1 : dist (P.embeddings 0 !₂[0, 0]) (P.embeddings 1 !₂[0, 0]) ^ 2
          = ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      rw [← h1]
      have h3 : (0:ℝ) ≤ dist (P.embeddings 0 !₂[0, 0]) (P.embeddings 1 !₂[0, 0]) :=
        dist_nonneg
      nlinarith [hsqrtpos]
    have hdx : ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
        < ((1 + Real.sqrt 2) / 2) ^ 2 := by
      apply sq_lt_sq.mpr
      rw [abs_of_pos (by linarith [hsqrtpos] : (0:ℝ) < (1 + Real.sqrt 2) / 2)]
      rw [abs_lt]
      constructor <;> linarith
    have hdy : ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2
        < ((1 + Real.sqrt 2) / 2) ^ 2 := by
      apply sq_lt_sq.mpr
      rw [abs_of_pos (by linarith [hsqrtpos] : (0:ℝ) < (1 + Real.sqrt 2) / 2)]
      rw [abs_lt]
      constructor <;> linarith
    nlinarith [hsqrtpos]

end SquarePacking
