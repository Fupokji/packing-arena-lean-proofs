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

/-- A semicircle, the half of a circle around the origin that is above it, without its border. -/
def Semicircle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p ∈ Circle r ∧ 0 < p 1}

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

theorem cirinsemcir_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (Circle 1) (Semicircle (Real.toNNReal s)))} 3 := by
  constructor
  · have hinside_c : ∀ (c : ℝ²), c 0 ^ 2 + c 1 ^ 2 = 4 → 1 ≤ c 1 →
        ∀ p : ℝ², p ∈ Circle 1 → p + c ∈ Semicircle (Real.toNNReal 3) := by
      intro c hc hcy p hp
      have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
      have hb1 : |p 1| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 0)]) (by norm_num)
      rw [abs_lt] at hb1
      have hdot : p 0 * c 0 + p 1 * c 1 < 2 := by
        have h1 : (p 0 * c 0 + p 1 * c 1) ^ 2 < 2 ^ 2 := by
          nlinarith [sq_nonneg (p 0 * c 1 - p 1 * c 0), hp0, hc,
            mul_pos (sub_pos.mpr hp0) (show (0:ℝ) < 4 by norm_num)]
        have h2 : |p 0 * c 0 + p 1 * c 1| < 2 :=
          abs_lt_of_sq_lt_sq h1 (by norm_num)
        rw [abs_lt] at h2
        exact h2.2
      refine ⟨?_, ?_⟩
      · have hcoe : ((Real.toNNReal (3:ℝ) : ℝ≥0) : ℝ) = 3 :=
          Real.coe_toNNReal _ (by norm_num)
        simp only [Circle, Set.mem_setOf_eq, PiLp.add_apply, hcoe]
        nlinarith [hp0, hc, hdot]
      · simp only [PiLp.add_apply]
        linarith
    have hdisj_c : ∀ (c d : ℝ²), 4 ≤ (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 →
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
    refine ⟨⟨![⟨Equiv.addRight !₂[-Real.sqrt 3, 1], ?_⟩,
        ⟨Equiv.addRight !₂[0, 2], ?_⟩,
        ⟨Equiv.addRight !₂[Real.sqrt 3, 1], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[-Real.sqrt 3, 1]) (y + !₂[-Real.sqrt 3, 1]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 2]) (y + !₂[0, 2]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[Real.sqrt 3, 1]) (y + !₂[Real.sqrt 3, 1]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-Real.sqrt 3, 1]) '' Circle 1)
          ((fun p => p + !₂[0, 2]) '' Circle 1)
        apply hdisj_c !₂[-Real.sqrt 3, 1] !₂[0, 2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-Real.sqrt 3, 1]) '' Circle 1)
          ((fun p => p + !₂[Real.sqrt 3, 1]) '' Circle 1)
        apply hdisj_c !₂[-Real.sqrt 3, 1] !₂[Real.sqrt 3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 2]) '' Circle 1)
          ((fun p => p + !₂[-Real.sqrt 3, 1]) '' Circle 1)
        apply hdisj_c !₂[0, 2] !₂[-Real.sqrt 3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 2]) '' Circle 1)
          ((fun p => p + !₂[Real.sqrt 3, 1]) '' Circle 1)
        apply hdisj_c !₂[0, 2] !₂[Real.sqrt 3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[Real.sqrt 3, 1]) '' Circle 1)
          ((fun p => p + !₂[-Real.sqrt 3, 1]) '' Circle 1)
        apply hdisj_c !₂[Real.sqrt 3, 1] !₂[-Real.sqrt 3, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[Real.sqrt 3, 1]) '' Circle 1)
          ((fun p => p + !₂[0, 2]) '' Circle 1)
        apply hdisj_c !₂[Real.sqrt 3, 1] !₂[0, 2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith [hsqrt]
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        apply hinside_c !₂[-Real.sqrt 3, 1] _ _ p hp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [hsqrt]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          norm_num
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        apply hinside_c !₂[0, 2] _ _ p hp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [hsqrt]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          norm_num
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        apply hinside_c !₂[Real.sqrt 3, 1] _ _ p hp
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith [hsqrt]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          norm_num
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have hmem : ∀ (i : Fin 3) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < 1 →
        q ∈ Semicircle (Real.toNNReal s) := by
      intro i q hq
      apply P.inside i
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
        nlinarith [mul_pos (sub_pos.mpr hd) (show (0:ℝ) < 1 + dist ((P.embeddings i).symm q) !₂[0, 0] by linarith)])
    have hcenter : ∀ i : Fin 3, P.embeddings i !₂[0, 0] ∈ Semicircle (Real.toNNReal s) :=
      fun i => hmem i _ (by simp)
    have hs0 : 0 < s := by
      by_contra hle
      rw [not_lt] at hle
      have h := (hcenter 0).1
      simp only [Circle, Real.coe_toNNReal', max_eq_right hle, Set.mem_setOf_eq] at h
      have hy0 := (hcenter 0).2
      nlinarith [sq_nonneg ((P.embeddings 0 !₂[0, 0]) 0),
        mul_pos hy0 hy0]
    have hnorm_lt : ∀ q : ℝ², q ∈ Semicircle (Real.toNNReal s) → ‖q‖ < s := by
      intro q hq
      have h1 := hq.1
      simp only [Circle, Real.coe_toNNReal _ hs0.le] at h1
      have h2 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have h3 : |‖q‖| < s := abs_lt_of_sq_lt_sq (by rw [h2]; exact h1) hs0.le
      rwa [abs_of_nonneg (norm_nonneg q)] at h3
    have hy : ∀ i : Fin 3, 1 ≤ (P.embeddings i !₂[0, 0]) 1 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      set t := (max ((P.embeddings i !₂[0, 0]) 1) 0 + 1) / 2 with ht
      have ht1 : t < 1 := by
        have : max ((P.embeddings i !₂[0, 0]) 1) 0 < 1 := max_lt hlt (by norm_num)
        linarith
      have ht0 : 0 ≤ t := by
        have : (0:ℝ) ≤ max ((P.embeddings i !₂[0, 0]) 1) 0 := le_max_right _ _
        linarith
      have hgt : (P.embeddings i !₂[0, 0]) 1 < t := by
        have : (P.embeddings i !₂[0, 0]) 1 ≤ max ((P.embeddings i !₂[0, 0]) 1) 0 :=
          le_max_left _ _
        have : max ((P.embeddings i !₂[0, 0]) 1) 0 < 1 := max_lt hlt (by norm_num)
        linarith
      set q := P.embeddings i !₂[0, 0] - t • !₂[0, 1] with hq
      have hd : dist q (P.embeddings i !₂[0, 0]) = t := by
        rw [hq, dist_eq_norm]
        have : P.embeddings i !₂[0, 0] - t • !₂[0, 1] - P.embeddings i !₂[0, 0]
            = -(t • !₂[0, 1]) := by abel
        rw [this, norm_neg, norm_smul]
        simp [EuclideanSpace.norm_eq, abs_of_nonneg ht0]
      have hqmem := hmem i q (by rw [hd]; exact ht1)
      have hyq : 0 < q 1 := hqmem.2
      simp only [hq, PiLp.sub_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero, smul_eq_mul, mul_one] at hyq
      linarith
    have hnorm : ∀ i : Fin 3, ‖P.embeddings i !₂[0, 0]‖ ≤ s - 1 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      have hc_lt : ‖P.embeddings i !₂[0, 0]‖ < s := hnorm_lt _ (hcenter i)
      set t := (s - ‖P.embeddings i !₂[0, 0]‖ + 1) / 2 with ht
      have ht1 : t < 1 := by linarith
      have ht0 : 0 < t := by linarith
      have hc0 : (0:ℝ) < ‖P.embeddings i !₂[0, 0]‖ := by
        have h1 := hy i
        have h2 : |(P.embeddings i !₂[0, 0]) 1| ≤ ‖P.embeddings i !₂[0, 0]‖ := by
          apply abs_le_of_sq_le_sq _ (norm_nonneg _)
          have hnorm_eq : ‖P.embeddings i !₂[0, 0]‖ ^ 2
              = (P.embeddings i !₂[0, 0]) 0 ^ 2 + (P.embeddings i !₂[0, 0]) 1 ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hnorm_eq]
          nlinarith [sq_nonneg ((P.embeddings i !₂[0, 0]) 0)]
        rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (P.embeddings i !₂[0, 0]) 1)] at h2
        linarith
      set q := P.embeddings i !₂[0, 0]
        + (t / ‖P.embeddings i !₂[0, 0]‖) • P.embeddings i !₂[0, 0] with hq
      have hqnorm : ‖q‖ = ‖P.embeddings i !₂[0, 0]‖ + t := by
        have h1 : q = (1 + t / ‖P.embeddings i !₂[0, 0]‖) • P.embeddings i !₂[0, 0] := by
          rw [hq, add_smul, one_smul]
        rw [h1, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by have := div_pos ht0 hc0; linarith : (0:ℝ) < 1 + t / ‖P.embeddings i !₂[0, 0]‖)]
        rw [add_mul, one_mul, div_mul_cancel₀ _ hc0.ne']
      have hd : dist q (P.embeddings i !₂[0, 0]) = t := by
        rw [hq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos ht0 hc0)]
        exact div_mul_cancel₀ t hc0.ne'
      have hqmem := hmem i q (by rw [hd]; exact ht1)
      have := hnorm_lt q hqmem
      rw [hqnorm] at this
      linarith
    have hcoord : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 0 ^ 2
        + (P.embeddings i !₂[0, 0]) 1 ^ 2 < 4 := by
      intro i
      have h1 : ‖P.embeddings i !₂[0, 0]‖ ^ 2
          = (P.embeddings i !₂[0, 0]) 0 ^ 2 + (P.embeddings i !₂[0, 0]) 1 ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have h2 := hnorm i
      have h3 : (0:ℝ) ≤ s - 1 := by
        have := hy i
        have hc_lt : ‖P.embeddings i !₂[0, 0]‖ < s := hnorm_lt _ (hcenter i)
        have h4 : |(P.embeddings i !₂[0, 0]) 1| ≤ ‖P.embeddings i !₂[0, 0]‖ := by
          apply abs_le_of_sq_le_sq _ (norm_nonneg _)
          have hnorm_eq : ‖P.embeddings i !₂[0, 0]‖ ^ 2
              = (P.embeddings i !₂[0, 0]) 0 ^ 2 + (P.embeddings i !₂[0, 0]) 1 ^ 2 := by
            rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hnorm_eq]
          nlinarith [sq_nonneg ((P.embeddings i !₂[0, 0]) 0)]
        rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ (P.embeddings i !₂[0, 0]) 1)] at h4
        linarith
      nlinarith [norm_nonneg (P.embeddings i !₂[0, 0]),
        mul_pos (sub_pos.mpr hs) (show (0:ℝ) < s + 1 by linarith)]
    have hdist_sq : ∀ i j : Fin 3, i ≠ j →
        4 ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have hdist2 : 2 ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
        by_contra hlt
        rw [not_le] at hlt
        set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
        have hdm0 : dist m (P.embeddings i !₂[0, 0]) < 1 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings i !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm, dist_comm]
          linarith
        have hdm1 : dist m (P.embeddings j !₂[0, 0]) < 1 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings j !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm]
          linarith
        have hmem0 : m ∈ P.embeddings i '' Circle 1 := by
          refine ⟨(P.embeddings i).symm m, ?_, by simp⟩
          have hd : dist ((P.embeddings i).symm m) !₂[0, 0] < 1 := by
            have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm m) !₂[0, 0]
            simp only [IsometryEquiv.apply_symm_apply] at h1
            rw [h1] at hdm0
            exact hdm0
          have h2 : ((P.embeddings i).symm m) 0 ^ 2 + ((P.embeddings i).symm m) 1 ^ 2
              = dist ((P.embeddings i).symm m) !₂[0, 0] ^ 2 := by
            simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            ring
          simpa [Circle] using (show ((P.embeddings i).symm m) 0 ^ 2
            + ((P.embeddings i).symm m) 1 ^ 2 < 1 by
            rw [h2]
            have hdnn : (0:ℝ) ≤ dist ((P.embeddings i).symm m) !₂[0, 0] := dist_nonneg
            nlinarith [mul_pos (sub_pos.mpr hd) (show (0:ℝ) < 1 + dist ((P.embeddings i).symm m) !₂[0, 0] by linarith)])
        have hmem1 : m ∈ P.embeddings j '' Circle 1 := by
          refine ⟨(P.embeddings j).symm m, ?_, by simp⟩
          have hd : dist ((P.embeddings j).symm m) !₂[0, 0] < 1 := by
            have h1 := (P.embeddings j).dist_eq ((P.embeddings j).symm m) !₂[0, 0]
            simp only [IsometryEquiv.apply_symm_apply] at h1
            rw [h1] at hdm1
            exact hdm1
          have h2 : ((P.embeddings j).symm m) 0 ^ 2 + ((P.embeddings j).symm m) 1 ^ 2
              = dist ((P.embeddings j).symm m) !₂[0, 0] ^ 2 := by
            simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
            ring
          simpa [Circle] using (show ((P.embeddings j).symm m) 0 ^ 2
            + ((P.embeddings j).symm m) 1 ^ 2 < 1 by
            rw [h2]
            have hdnn : (0:ℝ) ≤ dist ((P.embeddings j).symm m) !₂[0, 0] := dist_nonneg
            nlinarith [mul_pos (sub_pos.mpr hd) (show (0:ℝ) < 1 + dist ((P.embeddings j).symm m) !₂[0, 0] by linarith)])
        exact Set.disjoint_left.mp (P.disjoint hij) hmem0 hmem1
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      rw [← h1]
      nlinarith [hdist2, sq_nonneg (dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]))]
    have hpair_lt : ∀ (x1 y1 x2 y2 : ℝ), 1 ≤ y1 → 1 ≤ y2 →
        x1 ^ 2 + y1 ^ 2 < 4 → x2 ^ 2 + y2 ^ 2 < 4 →
        (x1 ≤ 0 ∧ x2 ≤ 0) ∨ (0 ≤ x1 ∧ 0 ≤ x2) →
        (x1 - x2) ^ 2 + (y1 - y2) ^ 2 < 4 := by
      intro x1 y1 x2 y2 hy1 hy2 hc1 hc2 hsign
      have hprod : 0 ≤ x1 * x2 := by
        rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        · exact mul_nonneg h1 h2
      have hy1' : y1 < 2 := by nlinarith [sq_nonneg x1]
      have hy2' : y2 < 2 := by nlinarith [sq_nonneg x2]
      have habs : x1 * x2 = |x1| * |x2| := by rw [← abs_mul, abs_of_nonneg hprod]
      have hkey : x1 ^ 2 ≤ 2 * (x1 * x2) ∨ x2 ^ 2 ≤ 2 * (x1 * x2) := by
        rcases le_total |x1| |x2| with h | h
        · left
          have h1 : |x1| * |x1| ≤ |x1| * |x2| :=
            mul_le_mul_of_nonneg_left h (abs_nonneg x1)
          nlinarith [sq_abs x1, hprod]
        · right
          have h1 : |x2| * |x2| ≤ |x2| * |x1| :=
            mul_le_mul_of_nonneg_left h (abs_nonneg x2)
          nlinarith [sq_abs x2, hprod]
      rcases le_total y1 y2 with hyy | hyy
      · have hmax : (x1 - x2) ^ 2 < 4 - y1 ^ 2 := by
          rcases hkey with hk | hk <;> nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (show (0:ℝ) ≤ 2 - y2 by linarith),
          sq_nonneg (y1 - 1)]
      · have hmax : (x1 - x2) ^ 2 < 4 - y2 ^ 2 := by
          rcases hkey with hk | hk <;> nlinarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hy2) (show (0:ℝ) ≤ 2 - y1 by linarith),
          sq_nonneg (y2 - 1)]
    have hcontra : ∀ i j : Fin 3, i ≠ j →
        ((P.embeddings i !₂[0, 0]) 0 ≤ 0 ∧ (P.embeddings j !₂[0, 0]) 0 ≤ 0)
          ∨ (0 ≤ (P.embeddings i !₂[0, 0]) 0 ∧ 0 ≤ (P.embeddings j !₂[0, 0]) 0) →
        False := by
      intro i j hij hsign
      have h1 := hdist_sq i j hij
      have h2 := hpair_lt _ _ _ _ (hy i) (hy j) (hcoord i) (hcoord j) hsign
      linarith
    by_cases hx0 : (P.embeddings 0 !₂[0, 0]) 0 ≤ 0
    · by_cases hx1 : (P.embeddings 1 !₂[0, 0]) 0 ≤ 0
      · exact hcontra 0 1 (by decide) (Or.inl ⟨hx0, hx1⟩)
      · by_cases hx2 : (P.embeddings 2 !₂[0, 0]) 0 ≤ 0
        · exact hcontra 0 2 (by decide) (Or.inl ⟨hx0, hx2⟩)
        · exact hcontra 1 2 (by decide)
            (Or.inr ⟨le_of_not_ge hx1, le_of_not_ge hx2⟩)
    · by_cases hx1 : (P.embeddings 1 !₂[0, 0]) 0 ≤ 0
      · by_cases hx2 : (P.embeddings 2 !₂[0, 0]) 0 ≤ 0
        · exact hcontra 1 2 (by decide) (Or.inl ⟨hx1, hx2⟩)
        · exact hcontra 0 2 (by decide)
            (Or.inr ⟨le_of_not_ge hx0, le_of_not_ge hx2⟩)
      · exact hcontra 0 1 (by decide)
          (Or.inr ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩)

end SquarePacking
