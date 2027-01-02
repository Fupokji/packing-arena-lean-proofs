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

theorem hexint_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (RegularPolygon 6 1) (TTetromino s))} (√(3)) := by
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
          exact lt_of_mul_lt_mul_left (by simpa using h) hsqrtpos.le
        · have h : Real.sqrt 3 * p 1 < Real.sqrt 3 * 1 := by linarith [h1, h2]
          exact lt_of_mul_lt_mul_left (by simpa using h) hsqrtpos.le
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
        ⟨Equiv.addRight !₂[0, -1], ?_⟩,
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
      show dist (x + !₂[0, -1]) (y + !₂[0, -1]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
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
          ((fun p => p + !₂[0, -1]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ (Real.sqrt 3 / 2) (-1 / 2) (-1 / 2)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1))
                * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (-1 / 2)
              = (p 0 - Real.sqrt 3 * p 1) / 2 - 9 / 4 + Real.sqrt 3 / 2 := by
            linear_combination ((p 0 - 3) / 4) * hsqrt
          linarith [heq, h5, hsqrt74]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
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
        show Disjoint ((fun p => p + !₂[0, -1]) '' RegularPolygon 6 1)
          ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ (-(Real.sqrt 3 / 2)) (1 / 2) (1 / 2)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 - (3 * Real.sqrt 3 / 2 - 1))
                * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (-1 / 2)
              = (p 0 - Real.sqrt 3 * p 1) / 2 - 9 / 4 + Real.sqrt 3 / 2 := by
            linear_combination ((p 0 - 3) / 4) * hsqrt
          linarith [heq, h5, hsqrt74]
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, -1]) '' RegularPolygon 6 1)
          ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ (Real.sqrt 3 / 2) (1 / 2) (1 / 2)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1))
                * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (1 / 2)
              = -(-p 0) + 9 / 4 - Real.sqrt 3 / 2 := by
            linear_combination ((p 0 + 3) / 4) * hsqrt
          linarith [heq, h3, hsqrt74]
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
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
          ((fun p => p + !₂[0, -1]) '' RegularPolygon 6 1)
        apply hdisj_gen _ _ (-(Real.sqrt 3 / 2)) (-1 / 2) (-1 / 2)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 + (3 * Real.sqrt 3 / 2 - 1))
                * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (1 / 2)
              = -(-p 0) + 9 / 4 - Real.sqrt 3 / 2 := by
            linear_combination ((p 0 + 3) / 4) * hsqrt
          linarith [heq, h3, hsqrt74]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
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
        rw [abs_lt] at hb0 hb1
        show (p + !₂[0, -1]) ∈ TTetromino (Real.sqrt 3)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, Or.inl ?_⟩, ?_⟩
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
    have himage : ∀ (i : Fin 3) (q : ℝ²),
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
    have hmem : ∀ (i : Fin 3) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < Real.sqrt 3 / 2 →
        q ∈ TTetromino s := fun i q hq => P.inside i (himage i q hq)
    have hcenter : ∀ i : Fin 3, P.embeddings i !₂[0, 0] ∈ TTetromino s :=
      fun i => hmem i _ (by simp)
    have hs0 : 0 < s := by
      have h := (hcenter 0).1.2
      have h2 := abs_nonneg ((P.embeddings 0 !₂[0, 0]) 1)
      linarith
    -- test point at distance t in a coordinate direction
    have htest : ∀ (i : Fin 3) (u : ℝ²) (t : ℝ), ‖u‖ = 1 → 0 ≤ t → t < Real.sqrt 3 / 2 →
        P.embeddings i !₂[0, 0] + t • u ∈ TTetromino s := by
      intro i u t hu ht0 ht1
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hu, mul_one]
      exact ht1
    have htop : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 1 ≤ s / 2 - Real.sqrt 3 / 2 := by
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
    have hbot : ∀ i : Fin 3, -s / 2 ≤ (P.embeddings i !₂[0, 0]) 1 := by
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
    have hxbound : ∀ i : Fin 3, |(P.embeddings i !₂[0, 0]) 0| < s / 2 := by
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
    have hpair : ∀ i j : Fin 3, i ≠ j →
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
    have hxsq : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 0 ^ 2 ≤ s ^ 2 / 4 := by
      intro i
      have h1 : |(P.embeddings i !₂[0, 0]) 0| ^ 2 ≤ (s / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hxbound i).le 2
      rw [sq_abs] at h1
      linarith
    have hysq : ∀ i : Fin 3, ((P.embeddings i !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2
        ≤ (s - Real.sqrt 3 / 2) ^ 2 / 4 := by
      intro i
      have htopi := htop i
      have hboti := hbot i
      have habs : |(P.embeddings i !₂[0, 0]) 1 + Real.sqrt 3 / 4| ≤ (s - Real.sqrt 3 / 2) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have h1 : |(P.embeddings i !₂[0, 0]) 1 + Real.sqrt 3 / 4| ^ 2 ≤ ((s - Real.sqrt 3 / 2) / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at h1
      linarith
    have hs_sq : s ^ 2 < 3 := by
      nlinarith [mul_pos (sub_pos.mpr hs) (show (0:ℝ) < Real.sqrt 3 + s by linarith), hsqrt]
    have hs1_sq : (s - Real.sqrt 3 / 2) ^ 2 < 3 / 4 := by
      have h1 : Real.sqrt 3 / 2 ≤ s := by
        have htop0 := htop 0
        have hbot0 := hbot 0
        linarith
      nlinarith [mul_pos (sub_pos.mpr hs) (show (0:ℝ) < s by linarith), hsqrt]
    have hp01 := hpair 0 1 (by norm_num)
    have hp02 := hpair 0 2 (by norm_num)
    have hp12 := hpair 1 2 (by norm_num)
    have hid : (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        = 3 * (((P.embeddings 0 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 0 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2)
          + ((P.embeddings 1 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 1 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2)
          + ((P.embeddings 2 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 2 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2))
          - (((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
            + (P.embeddings 2 !₂[0, 0]) 0) ^ 2
            + (((P.embeddings 0 !₂[0, 0]) 1 + Real.sqrt 3 / 4) + ((P.embeddings 1 !₂[0, 0]) 1 + Real.sqrt 3 / 4)
            + ((P.embeddings 2 !₂[0, 0]) 1 + Real.sqrt 3 / 4)) ^ 2) := by ring
    have hsum : ((P.embeddings 0 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 0 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2)
        + ((P.embeddings 1 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 1 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2)
        + ((P.embeddings 2 !₂[0, 0]) 0 ^ 2 + ((P.embeddings 2 !₂[0, 0]) 1 + Real.sqrt 3 / 4) ^ 2)
        ≤ 3 * (s ^ 2 + (s - Real.sqrt 3 / 2) ^ 2) / 4 := by
      have hx0 := hxsq 0
      have hx1 := hxsq 1
      have hx2 := hxsq 2
      have hy0 := hysq 0
      have hy1 := hysq 1
      have hy2 := hysq 2
      linarith
    have hge : (9:ℝ) ≤ (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2) := by
      linarith [hp01, hp02, hp12]
    have hlt : (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2) < 9 := by
      have hnn1 := sq_nonneg ((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
        + (P.embeddings 2 !₂[0, 0]) 0)
      have hnn2 := sq_nonneg (((P.embeddings 0 !₂[0, 0]) 1 + Real.sqrt 3 / 4)
        + ((P.embeddings 1 !₂[0, 0]) 1 + Real.sqrt 3 / 4)
        + ((P.embeddings 2 !₂[0, 0]) 1 + Real.sqrt 3 / 4))
      linarith [hid, hsum, hs_sq, hs1_sq, hnn1, hnn2]
    linarith

end SquarePacking
