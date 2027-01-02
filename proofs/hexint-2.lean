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

/-- A T-tetromino, the X-pentomino minus its upper square, without its border: four squares of
side `side`. -/
def TTetromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | p ∈ XPentomino side ∧ p 1 < side / 2}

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

theorem hexint_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (RegularPolygon 6 1) (TTetromino s))} (√(3)) := by
  constructor
  · have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt32 : 3 / 2 < Real.sqrt 3 := by nlinarith [hsqrt, hsqrtpos]
    have hsqrt74 : Real.sqrt 3 < 7 / 4 := by nlinarith [hsqrt, hsqrtpos]
    have hap1 : (1:ℝ) / (2 * Real.tan (Real.pi / 6)) = Real.sqrt 3 / 2 := by
      rw [Real.tan_pi_div_six]
      field_simp
    -- the six side constraints of a unit hexagon, in coordinates
    have hcon : ∀ p : ℝ², p ∈ RegularPolygon 6 1 →
        p 0 < Real.sqrt 3 / 2 ∧ -p 0 < Real.sqrt 3 / 2 ∧
        (p 0 + Real.sqrt 3 * p 1) / 2 < Real.sqrt 3 / 2 ∧
        -(p 0 + Real.sqrt 3 * p 1) / 2 < Real.sqrt 3 / 2 ∧
        (p 0 - Real.sqrt 3 * p 1) / 2 < Real.sqrt 3 / 2 ∧
        -(p 0 - Real.sqrt 3 * p 1) / 2 < Real.sqrt 3 / 2 := by
      intro p hp
      have h0 := hp 0
      rw [show 2 * Real.pi * (((0:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = 0 by norm_num,
        Real.cos_zero, Real.sin_zero] at h0
      norm_num only [Nat.cast_ofNat] at h0
      rw [hap1] at h0
      have h3 := hp 3
      rw [show 2 * Real.pi * (((3:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = Real.pi by norm_num; ring,
        Real.cos_pi, Real.sin_pi] at h3
      norm_num only [Nat.cast_ofNat] at h3
      rw [hap1] at h3
      have h1 := hp 1
      rw [show 2 * Real.pi * (((1:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = Real.pi / 3 by norm_num; ring,
        Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
      norm_num only [Nat.cast_ofNat] at h1
      rw [hap1] at h1
      have h4 := hp 4
      rw [show 2 * Real.pi * (((4:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = Real.pi / 3 + Real.pi
          by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
        Real.sin_pi_div_three] at h4
      norm_num only [Nat.cast_ofNat] at h4
      rw [hap1] at h4
      have h5 := hp 5
      rw [show 2 * Real.pi * (((5:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = 2 * Real.pi - Real.pi / 3
          by norm_num; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub,
        Real.cos_pi_div_three, Real.sin_pi_div_three] at h5
      norm_num only [Nat.cast_ofNat] at h5
      rw [hap1] at h5
      have h2 := hp 2
      rw [show 2 * Real.pi * (((2:Fin 6):ℕ):ℝ) / ((6:ℕ):ℝ) = Real.pi - Real.pi / 3
          by norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
        Real.sin_pi_div_three] at h2
      norm_num only [Nat.cast_ofNat] at h2
      rw [hap1] at h2
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
    -- coordinate and vertex-direction bounds
    have hb : ∀ p : ℝ², p ∈ RegularPolygon 6 1 →
        |p 0| < Real.sqrt 3 / 2 ∧ |p 1| < 1 ∧
        p 0 * (Real.sqrt 3 / 2) + p 1 / 2 < 1 ∧
        -p 0 * (Real.sqrt 3 / 2) + p 1 / 2 < 1 ∧
        |(Real.sqrt 3 * p 0 - p 1) / 2| < 1 ∧
        |(p 0 + Real.sqrt 3 * p 1) / 2| < Real.sqrt 3 / 2 := by
      intro p hp
      obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
      refine ⟨by rw [abs_lt]; constructor <;> linarith, ?_, ?_, ?_, ?_,
        by rw [abs_lt]; constructor <;> linarith⟩
      · rw [abs_lt]
        constructor
        · have h : Real.sqrt 3 * (-1) < Real.sqrt 3 * p 1 := by linarith [h4, h5]
          exact lt_of_mul_lt_mul_left (by simpa [sub_eq_add_neg, abs_neg] using h) hsqrtpos.le
        · have h : Real.sqrt 3 * p 1 < Real.sqrt 3 * 1 := by linarith [h1, h2]
          exact lt_of_mul_lt_mul_left (by simpa [sub_eq_add_neg, abs_neg] using h) hsqrtpos.le
      · have heq : Real.sqrt 3 * (p 0 * (Real.sqrt 3 / 2) + p 1 / 2)
            = p 0 + (p 0 + Real.sqrt 3 * p 1) / 2 := by
          linear_combination (p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (p 0 * (Real.sqrt 3 / 2) + p 1 / 2)
            < Real.sqrt 3 * 1 := by rw [heq]; linarith
        exact lt_of_mul_lt_mul_left h hsqrtpos.le
      · have heq : Real.sqrt 3 * (-p 0 * (Real.sqrt 3 / 2) + p 1 / 2)
            = -p 0 + (-p 0 + Real.sqrt 3 * p 1) / 2 := by
          linear_combination (-p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (-p 0 * (Real.sqrt 3 / 2) + p 1 / 2)
            < Real.sqrt 3 * 1 := by rw [heq]; linarith
        exact lt_of_mul_lt_mul_left h hsqrtpos.le
      · rw [abs_lt]
        constructor
        · have heq : Real.sqrt 3 * (-((Real.sqrt 3 * p 0 - p 1) / 2))
              = -p 0 + (-p 0 + Real.sqrt 3 * p 1) / 2 := by
            linear_combination (-p 0 / 2) * hsqrt
          have h : Real.sqrt 3 * (-((Real.sqrt 3 * p 0 - p 1) / 2))
              < Real.sqrt 3 * 1 := by rw [heq]; linarith
          have := lt_of_mul_lt_mul_left h hsqrtpos.le
          linarith
        · have heq : Real.sqrt 3 * ((Real.sqrt 3 * p 0 - p 1) / 2)
              = p 0 + (p 0 - Real.sqrt 3 * p 1) / 2 := by
            linear_combination (p 0 / 2) * hsqrt
          have h : Real.sqrt 3 * ((Real.sqrt 3 * p 0 - p 1) / 2)
              < Real.sqrt 3 * 1 := by rw [heq]; linarith
          exact lt_of_mul_lt_mul_left h hsqrtpos.le
    -- separating-axis disjointness
    have hdisj_gen : ∀ (F G : ℝ² → ℝ²) (α β t : ℝ),
        (∀ p : ℝ², p ∈ RegularPolygon 6 1 → F p 0 * α + F p 1 * β < t) →
        (∀ p : ℝ², p ∈ RegularPolygon 6 1 → t < G p 0 * α + G p 1 * β) →
        Disjoint (F '' RegularPolygon 6 1) (G '' RegularPolygon 6 1) := by
      intro F G α β t hF hG
      rw [Set.disjoint_left]
      rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
      have hx := congrArg (fun z : ℝ² => z 0) hq
      have hy := congrArg (fun z : ℝ² => z 1) hq
      have h1 := hF p hp
      have h2 := hG p' hp'
      have hxα := congrArg (· * α) hx
      have hyβ := congrArg (· * β) hy
      linarith
    refine ⟨⟨![⟨⟨fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
            (p 0 + Real.sqrt 3 * p 1) / 2],
          fun q => !₂[(Real.sqrt 3 * (q 0 + (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2,
            (-(q 0 + (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2],
          fun p => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * (((Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1))
                  + (3 * Real.sqrt 3 / 2 - 1)) + (p 0 + Real.sqrt 3 * p 1) / 2) / 2 = p 0
              linear_combination (p 0 / 4) * hsqrt
            · show (-(((Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1))
                  + (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * ((p 0 + Real.sqrt 3 * p 1) / 2)) / 2 = p 1
              linear_combination (p 1 / 4) * hsqrt,
          fun q => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * ((Real.sqrt 3 * (q 0 + (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2)
                  - (-(q 0 + (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2) / 2
                  - (3 * Real.sqrt 3 / 2 - 1) = q 0
              linear_combination ((q 0 + (3 * Real.sqrt 3 / 2 - 1)) / 4) * hsqrt
            · show ((Real.sqrt 3 * (q 0 + (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2
                  + Real.sqrt 3 * ((-(q 0 + (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2)) / 2 = q 1
              linear_combination (q 1 / 4) * hsqrt⟩, ?_⟩,
        ⟨⟨fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
            (p 0 + Real.sqrt 3 * p 1) / 2],
          fun q => !₂[(Real.sqrt 3 * (q 0 - (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2,
            (-(q 0 - (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2],
          fun p => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * (((Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1))
                  - (3 * Real.sqrt 3 / 2 - 1)) + (p 0 + Real.sqrt 3 * p 1) / 2) / 2 = p 0
              linear_combination (p 0 / 4) * hsqrt
            · show (-(((Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1))
                  - (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * ((p 0 + Real.sqrt 3 * p 1) / 2)) / 2 = p 1
              linear_combination (p 1 / 4) * hsqrt,
          fun q => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * ((Real.sqrt 3 * (q 0 - (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2)
                  - (-(q 0 - (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2) / 2
                  + (3 * Real.sqrt 3 / 2 - 1) = q 0
              linear_combination ((q 0 - (3 * Real.sqrt 3 / 2 - 1)) / 4) * hsqrt
            · show ((Real.sqrt 3 * (q 0 - (3 * Real.sqrt 3 / 2 - 1)) + q 1) / 2
                  + Real.sqrt 3 * ((-(q 0 - (3 * Real.sqrt 3 / 2 - 1)) + Real.sqrt 3 * q 1) / 2)) / 2 = q 1
              linear_combination (q 1 / 4) * hsqrt⟩, ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist !₂[(Real.sqrt 3 * x 0 - x 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
          (x 0 + Real.sqrt 3 * x 1) / 2]
        !₂[(Real.sqrt 3 * y 0 - y 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
          (y 0 + Real.sqrt 3 * y 1) / 2] = dist x y
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      congr 1
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 4 * hsqrt
    · apply Isometry.of_dist_eq
      intro x y
      show dist !₂[(Real.sqrt 3 * x 0 - x 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
          (x 0 + Real.sqrt 3 * x 1) / 2]
        !₂[(Real.sqrt 3 * y 0 - y 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
          (y 0 + Real.sqrt 3 * y 1) / 2] = dist x y
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      congr 1
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 4 * hsqrt
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
          ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ 1 0 0
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.2, hsqrt32]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.1, hsqrt32]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
          ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ (-1) 0 0
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.1, hsqrt32]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.2, hsqrt32]
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
        rw [abs_lt] at hrot hroty
        show !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
            (p 0 + Real.sqrt 3 * p 1) / 2] ∈ TTetromino (Real.sqrt 3)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, Or.inr ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · linarith
      · rintro q ⟨p, hp, rfl⟩
        obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
        rw [abs_lt] at hrot hroty
        show !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
            (p 0 + Real.sqrt 3 * p 1) / 2] ∈ TTetromino (Real.sqrt 3)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, Or.inr ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · linarith
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hap1 : (1:ℝ) / (2 * Real.tan (Real.pi / 6)) = Real.sqrt 3 / 2 := by
      rw [Real.tan_pi_div_six]
      field_simp
    -- each piece contains the open disc of radius √3/2 around its centre
    have himage : ∀ (i : Fin 2) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < Real.sqrt 3 / 2 →
        q ∈ P.embeddings i '' RegularPolygon 6 1 := by
      intro i q hq
      refine ⟨(P.embeddings i).symm q, ?_, by simp⟩
      have hd : dist ((P.embeddings i).symm q) !₂[0, 0] < Real.sqrt 3 / 2 := by
        have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm q) !₂[0, 0]
        simp only [IsometryEquiv.apply_symm_apply] at h1
        rw [h1] at hq
        exact hq
      have hnorm : ‖(P.embeddings i).symm q‖ < Real.sqrt 3 / 2 := by
        have h1 : ‖(P.embeddings i).symm q‖
            = dist ((P.embeddings i).symm q) !₂[0, 0] := by
          rw [dist_eq_norm, show (!₂[0, 0] : ℝ²) = 0 by
            ext i
            fin_cases i <;> simp, sub_zero]
        rw [h1]
        exact hd
      intro k
      norm_num only [Nat.cast_ofNat]
      rw [hap1]
      set u : ℝ² := !₂[Real.cos (2 * Real.pi * k / 6), Real.sin (2 * Real.pi * k / 6)] with hu
      have hunorm : ‖u‖ = 1 := by
        rw [hu, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Real.norm_eq_abs, sq_abs]
        rw [Real.cos_sq_add_sin_sq]
        norm_num
      have hdotp : |((P.embeddings i).symm q) 0 * Real.cos (2 * Real.pi * k / 6)
          + ((P.embeddings i).symm q) 1 * Real.sin (2 * Real.pi * k / 6)|
          < Real.sqrt 3 / 2 := by
        have h1 := abs_real_inner_le_norm ((P.embeddings i).symm q) u
        rw [hunorm, mul_one] at h1
        have h2 : @inner ℝ ℝ² _ ((P.embeddings i).symm q) u
            = ((P.embeddings i).symm q) 0 * Real.cos (2 * Real.pi * k / 6)
              + ((P.embeddings i).symm q) 1 * Real.sin (2 * Real.pi * k / 6) := by
          simp [hu, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
        rw [h2] at h1
        linarith
      rw [abs_lt] at hdotp
      linarith [hdotp.2]
    have hmem : ∀ (i : Fin 2) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < Real.sqrt 3 / 2 →
        q ∈ TTetromino s := fun i q hq => P.inside i (himage i q hq)
    have hcenter : ∀ i : Fin 2, P.embeddings i !₂[0, 0] ∈ TTetromino s :=
      fun i => hmem i _ (by simp)
    have hs0 : 0 < s := by
      have h := (hcenter 0).1.2
      have h2 := abs_nonneg ((P.embeddings 0 !₂[0, 0]) 1)
      linarith
    -- test point at distance t in a coordinate direction
    have htest : ∀ (i : Fin 2) (u : ℝ²) (t : ℝ), ‖u‖ = 1 → 0 ≤ t → t < Real.sqrt 3 / 2 →
        P.embeddings i !₂[0, 0] + t • u ∈ TTetromino s := by
      intro i u t hu ht0 ht1
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hu, mul_one]
      exact ht1
    have htop : ∀ i : Fin 2, (P.embeddings i !₂[0, 0]) 1 ≤ s / 2 - Real.sqrt 3 / 2 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      set t := (max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 + Real.sqrt 3 / 2) / 2 with ht
      have ht1 : t < Real.sqrt 3 / 2 := by
        have h1 : max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 < Real.sqrt 3 / 2 :=
          max_lt (by linarith) (by linarith [hsqrtpos])
        linarith
      have ht0 : 0 ≤ t := by
        have h1 : (0:ℝ) ≤ max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 := le_max_right _ _
        linarith
      have hgt : s / 2 - (P.embeddings i !₂[0, 0]) 1 < t := by
        have h1 : s / 2 - (P.embeddings i !₂[0, 0]) 1
            ≤ max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 := le_max_left _ _
        have h2 : max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 < Real.sqrt 3 / 2 :=
          max_lt (by linarith) (by norm_num)
        linarith
      have hq := htest i !₂[0, 1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hyq := hq.2
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero, smul_eq_mul, mul_one] at hyq
      linarith
    have hbot : ∀ i : Fin 2, -s / 2 ≤ (P.embeddings i !₂[0, 0]) 1 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      set t := (s / 2 + Real.sqrt 3 / 2) / 2 with ht
      have ht1 : t < Real.sqrt 3 / 2 := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hq1 := htest i !₂[1, 0] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hq2 := htest i !₂[-1, 0] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hor1 := hq1.1.2.2
      have hor2 := hq2.1.2.2
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
      have hyabs : ¬ |(P.embeddings i !₂[0, 0]) 1| < s / 2 := by
        rw [abs_lt]
        push_neg
        intro _
        linarith
      rcases hor1 with h | h
      · rcases hor2 with h2 | h2
        · rw [abs_lt] at h h2
          linarith
        · exact hyabs h2
      · exact hyabs h
    have hxbound : ∀ i : Fin 2, |(P.embeddings i !₂[0, 0]) 0| < s / 2 := by
      intro i
      by_contra hge
      rw [not_lt] at hge
      set t := (s / 2 + Real.sqrt 3 / 2) / 2 with ht
      have ht1 : t < Real.sqrt 3 / 2 := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hq1 := htest i !₂[0, 1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hq2 := htest i !₂[0, -1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hor1 := hq1.1.2.2
      have hor2 := hq2.1.2.2
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
      have hxabs : ¬ |(P.embeddings i !₂[0, 0]) 0| < s / 2 := not_lt.mpr hge
      rcases hor1 with h | h
      · exact hxabs h
      · rcases hor2 with h2 | h2
        · exact hxabs h2
        · rw [abs_lt] at h h2
          linarith
    have hpair : ∀ i j : Fin 2, i ≠ j →
        3 ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have hdist2 : Real.sqrt 3 ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
        by_contra hlt
        rw [not_le] at hlt
        set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
        have hdm0 : dist m (P.embeddings i !₂[0, 0]) < Real.sqrt 3 / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings i !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm, dist_comm]
          linarith
        have hdm1 : dist m (P.embeddings j !₂[0, 0]) < Real.sqrt 3 / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings j !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm]
          linarith
        exact Set.disjoint_left.mp (P.disjoint hij) (himage i m hdm0) (himage j m hdm1)
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      rw [← h1]
      nlinarith [hdist2, dist_nonneg (α := ℝ²)
        (x := P.embeddings i !₂[0, 0]) (y := P.embeddings j !₂[0, 0])]

    -- notch bound: centre is at distance ≥ √3/2 from the nearer bottom corner
    have hnotch : ∀ i : Fin 2, 3 / 4 ≤ (s / 2 - |(P.embeddings i !₂[0, 0]) 0|) ^ 2
        + ((P.embeddings i !₂[0, 0]) 1 + s / 2) ^ 2 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      have hx := hxbound i
      have hybot := hbot i
      obtain ⟨m, hm⟩ : ∃ m : ℝ², m = P.embeddings i !₂[0, 0] := ⟨_, rfl⟩
      rw [← hm] at hlt hx hybot
      rcases le_total 0 (m 0) with hxsign | hxsign
      · obtain ⟨c, hc⟩ : ∃ c : ℝ², c = !₂[s / 2, -s / 2] := ⟨_, rfl⟩
        have hc0 : c 0 = s / 2 := by rw [hc]; simp
        have hc1 : c 1 = -s / 2 := by rw [hc]; simp
        have hd : dist m c < Real.sqrt 3 / 2 := by
          have h1 : dist m c ^ 2 = (s / 2 - |m 0|) ^ 2 + (m 1 + s / 2) ^ 2 := by
            simp only [hc, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
              sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              abs_of_nonneg hxsign]
            ring
          have h2 := abs_lt_of_sq_lt_sq (a := dist m c) (b := Real.sqrt 3 / 2)
            (by rw [h1]; nlinarith [hlt, hsqrt]) (by linarith [hsqrtpos])
          rwa [abs_of_nonneg dist_nonneg] at h2
        have hdpos : 0 < dist m c := by
          rw [dist_pos]
          intro h
          have h0 := congrArg (fun z : ℝ² => z 0) h
          simp only [hc, Matrix.cons_val_zero] at h0
          rw [abs_lt] at hx
          linarith
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (dist m c + Real.sqrt 3 / 2) / 2 := ⟨_, rfl⟩
        have hnormc : ‖c - m‖ = dist m c := by
          simp only [EuclideanSpace.norm_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two,
            PiLp.sub_apply, Real.norm_eq_abs, Real.dist_eq, sq_abs]
          congr 1
          ring
        have hnormu : ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ = 1 := by
          have hd2 : (dist m c) ^ 2 = (c 0 - m 0) ^ 2 + (c 1 - m 1) ^ 2 := by
            simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
            ring
          have hsq : ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ ^ 2 = 1 := by
            simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.smul_apply,
              PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
            rw [Real.sq_sqrt (by positivity)]
            have heq : ((dist m c)⁻¹ * (c 0 - m 0)) ^ 2
                  + ((dist m c)⁻¹ * (c 1 - m 1)) ^ 2
                = (dist m c)⁻¹ ^ 2 * ((c 0 - m 0) ^ 2 + (c 1 - m 1) ^ 2) := by ring
            rw [heq, ← hd2]
            field_simp
          obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ := ⟨_, rfl⟩
          rw [← hr] at hsq ⊢
          have hnn : 0 ≤ r := by
            rw [hr]
            simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.smul_apply,
              PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
            exact Real.sqrt_nonneg _
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact h
          · have hle : (0 : ℝ) ≤ -1 := h ▸ hnn
            norm_num at hle
        have hq := htest i ((dist m c)⁻¹ • (c - m)) t hnormu
          (by linarith only [hdpos, hsqrtpos, ht]) (by linarith only [hd, ht])
        rw [← hm] at hq
        have hfac : 1 < t / dist m c := by
          rw [ht, lt_div_iff₀ hdpos]
          linarith
        have hq0 : s / 2 < (m + t • ((dist m c)⁻¹ • (c - m))) 0 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, smul_eq_mul]
          have hpos : 0 < s / 2 - m 0 := by
            rw [abs_lt] at hx
            linarith
          have hprod := mul_pos (sub_pos.mpr hfac) hpos
          ring_nf at hprod ⊢
          linarith only [hprod]
        have hq1 : (m + t • ((dist m c)⁻¹ • (c - m))) 1 ≤ -s / 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc1, smul_eq_mul]
          have hneg : -s / 2 - m 1 ≤ 0 := by linarith
          have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfac.le) hneg
          ring_nf at hprod ⊢
          linarith only [hprod]
        rcases hq.1.2.2 with h | h <;> rw [abs_lt] at h <;> linarith only [h.1, h.2, hq0, hq1]
      · obtain ⟨c, hc⟩ : ∃ c : ℝ², c = !₂[-s / 2, -s / 2] := ⟨_, rfl⟩
        have hc0 : c 0 = -s / 2 := by rw [hc]; simp
        have hc1 : c 1 = -s / 2 := by rw [hc]; simp
        have hd : dist m c < Real.sqrt 3 / 2 := by
          have h1 : dist m c ^ 2 = (s / 2 - |m 0|) ^ 2 + (m 1 + s / 2) ^ 2 := by
            simp only [hc, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq,
              sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
              abs_of_nonpos hxsign]
            ring
          have h2 := abs_lt_of_sq_lt_sq (a := dist m c) (b := Real.sqrt 3 / 2)
            (by rw [h1]; nlinarith [hlt, hsqrt]) (by linarith [hsqrtpos])
          rwa [abs_of_nonneg dist_nonneg] at h2
        have hdpos : 0 < dist m c := by
          rw [dist_pos]
          intro h
          have h0 := congrArg (fun z : ℝ² => z 0) h
          simp only [hc, Matrix.cons_val_zero] at h0
          rw [abs_lt] at hx
          linarith
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (dist m c + Real.sqrt 3 / 2) / 2 := ⟨_, rfl⟩
        have hnormc : ‖c - m‖ = dist m c := by
          simp only [EuclideanSpace.norm_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two,
            PiLp.sub_apply, Real.norm_eq_abs, Real.dist_eq, sq_abs]
          congr 1
          ring
        have hnormu : ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ = 1 := by
          have hd2 : (dist m c) ^ 2 = (c 0 - m 0) ^ 2 + (c 1 - m 1) ^ 2 := by
            simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
            ring
          have hsq : ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ ^ 2 = 1 := by
            simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.smul_apply,
              PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
            rw [Real.sq_sqrt (by positivity)]
            have heq : ((dist m c)⁻¹ * (c 0 - m 0)) ^ 2
                  + ((dist m c)⁻¹ * (c 1 - m 1)) ^ 2
                = (dist m c)⁻¹ ^ 2 * ((c 0 - m 0) ^ 2 + (c 1 - m 1) ^ 2) := by ring
            rw [heq, ← hd2]
            field_simp
          obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖((dist m c)⁻¹ • (c - m) : ℝ²)‖ := ⟨_, rfl⟩
          rw [← hr] at hsq ⊢
          have hnn : 0 ≤ r := by
            rw [hr]
            simp only [EuclideanSpace.norm_eq, Fin.sum_univ_two, PiLp.smul_apply,
              PiLp.sub_apply, Real.norm_eq_abs, sq_abs, smul_eq_mul]
            exact Real.sqrt_nonneg _
          rcases sq_eq_one_iff.mp hsq with h | h
          · exact h
          · have hle : (0 : ℝ) ≤ -1 := h ▸ hnn
            norm_num at hle
        have hq := htest i ((dist m c)⁻¹ • (c - m)) t hnormu
          (by linarith only [hdpos, hsqrtpos, ht]) (by linarith only [hd, ht])
        rw [← hm] at hq
        have hfac : 1 < t / dist m c := by
          rw [ht, lt_div_iff₀ hdpos]
          linarith
        have hq0 : (m + t • ((dist m c)⁻¹ • (c - m))) 0 < -s / 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc0, smul_eq_mul]
          have hneg : -s / 2 - m 0 < 0 := by
            rw [abs_lt] at hx
            linarith
          have hprod := mul_neg_of_pos_of_neg (sub_pos.mpr hfac) hneg
          ring_nf at hprod ⊢
          linarith only [hprod]
        have hq1 : (m + t • ((dist m c)⁻¹ • (c - m))) 1 ≤ -s / 2 := by
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hc1, smul_eq_mul]
          have hneg : -s / 2 - m 1 ≤ 0 := by linarith
          have hprod := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hfac.le) hneg
          ring_nf at hprod ⊢
          linarith only [hprod]
        rcases hq.1.2.2 with h | h <;> rw [abs_lt] at h <;> linarith only [h.1, h.2, hq0, hq1]
    -- pure estimate: lower centre (x1,y1), upper centre (x2,y2)
    have hfinal : ∀ x1 y1 x2 y2 : ℝ, |x1| < s / 2 → |x2| < s / 2 →
        -s / 2 ≤ y1 → y1 ≤ y2 → y2 ≤ s / 2 - Real.sqrt 3 / 2 →
        3 / 4 ≤ (s / 2 - |x1|) ^ 2 + (y1 + s / 2) ^ 2 →
        (x1 - x2) ^ 2 + (y1 - y2) ^ 2 < 3 := by
      intro x1 y1 x2 y2 hx1 hx2 hy1 hy12 hy2 hnotch1
      obtain ⟨a, ha⟩ : ∃ a : ℝ, a = y1 + s / 2 := ⟨_, rfl⟩
      rw [← ha] at hnotch1
      obtain ⟨u, hu⟩ : ∃ u : ℝ, u = Real.sqrt (3 / 4 - a ^ 2) := ⟨_, rfl⟩
      have ha0 : 0 ≤ a := by linarith only [hy1, ha]
      have ha_le : a ≤ s - Real.sqrt 3 / 2 := by linarith only [hy12, hy2, ha]
      have ha_lt : a < Real.sqrt 3 / 2 := by linarith only [ha_le, hs]
      have hu2 : u ^ 2 = 3 / 4 - a ^ 2 := by
        rw [hu]
        exact Real.sq_sqrt (by nlinarith only [ha0, ha_lt, hsqrt])
      have hu0 : 0 ≤ u := by
        rw [hu]
        exact Real.sqrt_nonneg _
      have hule : u ≤ s / 2 - |x1| := by
        rw [hu, Real.sqrt_le_left (by linarith only [hx1, abs_nonneg x1])]
        linarith only [hnotch1, ha]
      have hdx : |x1 - x2| < s - u := by
        have htri : |x1 - x2| ≤ |x1| + |x2| := by
          have h := abs_add_le x1 (-x2)
          rw [abs_neg] at h
          rw [sub_eq_add_neg]
          exact h
        linarith only [htri, hx2, hule]
      have hdy : |y1 - y2| ≤ s - Real.sqrt 3 / 2 - a := by
        rw [abs_le]
        constructor <;> linarith only [hy12, hy2, ha]
      have hsu : 0 ≤ s - u := by linarith only [hule, abs_nonneg x1, hs0]
      have hdx2 : (x1 - x2) ^ 2 < (s - u) ^ 2 := by
        have h := pow_lt_pow_left₀ hdx (abs_nonneg (x1 - x2)) (by norm_num : (2:ℕ) ≠ 0)
        rwa [sq_abs] at h
      have hdy2 : (y1 - y2) ^ 2 ≤ (s - Real.sqrt 3 / 2 - a) ^ 2 := by
        have h := pow_le_pow_left₀ (abs_nonneg (y1 - y2)) hdy 2
        rwa [sq_abs] at h
      have hstep1 : (s - u) ^ 2 < (Real.sqrt 3 - u) ^ 2 :=
        pow_lt_pow_left₀ (by linarith only [hs]) hsu (by norm_num)
      have hstep2 : (s - Real.sqrt 3 / 2 - a) ^ 2 ≤ (Real.sqrt 3 / 2 - a) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [ha_le]) (by linarith only [hs]) 2
      have hkey : (Real.sqrt 3 - u) ^ 2 + (Real.sqrt 3 / 2 - a) ^ 2 ≤ 3 := by
        have h2ua : Real.sqrt 3 / 2 ≤ 2 * u + a := by
          have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (2 * u + a) ^ 2 := by
            nlinarith only [hu2, hsqrt, mul_nonneg hu0 ha0, sq_nonneg u]
          have h := abs_le_of_sq_le_sq hsq (by linarith only [hu0, ha0])
          rwa [abs_of_nonneg (by linarith only [hsqrtpos])] at h
        have hprod : 3 / 2 ≤ Real.sqrt 3 * (2 * u + a) := by
          have h := mul_le_mul_of_nonneg_left h2ua hsqrtpos.le
          have heq2 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
            linear_combination hsqrt / 2
          linarith only [h, heq2]
        have hexp : (Real.sqrt 3 - u) ^ 2 + (Real.sqrt 3 / 2 - a) ^ 2
            = 9 / 2 - Real.sqrt 3 * (2 * u + a) := by
          linear_combination hu2 + (5 / 4) * hsqrt
        linarith only [hexp, hprod]
      linarith only [hdx2, hdy2, hstep1, hstep2, hkey]
    have hp := hpair 0 1 (by norm_num)
    rcases le_total ((P.embeddings 0 !₂[0, 0]) 1) ((P.embeddings 1 !₂[0, 0]) 1) with hle | hle
    · have hlt := hfinal _ _ _ _ (hxbound 0) (hxbound 1) (hbot 0) hle (htop 1) (hnotch 0)
      linarith
    · have hlt := hfinal _ _ _ _ (hxbound 1) (hxbound 0) (hbot 1) hle (htop 0) (hnotch 1)
      have hswap : ((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 0 !₂[0, 0]) 0) ^ 2
            + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 0 !₂[0, 0]) 1) ^ 2
          = ((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
            + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2 := by ring
      linarith [hp, hlt, hswap]

end SquarePacking
