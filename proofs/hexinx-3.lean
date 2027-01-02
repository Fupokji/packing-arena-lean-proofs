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

theorem hexinx_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (RegularPolygon 6 1) (XPentomino s))} (√(3)) := by
  have hsum_alg : ∀ (s x y : ℝ), 0 < s → s ^ 2 / 4 < x ^ 2 + y ^ 2 →
      s / 2 < |x| + |y| := by
    intro s x y hs0 hgt
    by_contra hle
    rw [not_lt] at hle
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
  have hcorner_alg : ∀ (s x y cx cy : ℝ), 0 < s → cx ^ 2 = s ^ 2 / 4 →
      cy ^ 2 = s ^ 2 / 4 → x * cx = |x| * (s / 2) → y * cy = |y| * (s / 2) →
      |x| ^ 2 ≤ s * |x| / 2 → |y| ^ 2 ≤ s * |y| / 2 → s / 2 < |x| + |y| →
      (cx - x) ^ 2 + (cy - y) ^ 2 ≤ s ^ 2 / 4 := by
    intro s x y cx cy hs0 hcx2 hcy2 hcx1 hcy1 hax hay hsum
    nlinarith [mul_pos hs0 (sub_pos.mpr hsum), sq_abs x, sq_abs y]
  have hfinal_alg : ∀ (s x0 x1 y0 y1 : ℝ), s ^ 2 < 3 →
      3 ≤ (x0 - x1) ^ 2 + (y0 - y1) ^ 2 → x0 ^ 2 + y0 ^ 2 ≤ s ^ 2 / 4 →
      x1 ^ 2 + y1 ^ 2 ≤ s ^ 2 / 4 → False := by
    intro s x0 x1 y0 y1 hs2 hp hn0 hn1
    nlinarith [sq_nonneg (x0 + x1), sq_nonneg (y0 + y1)]
  have hcoord_alg : ∀ (s x cx lam : ℝ), 0 < s → 0 < lam → |cx| = s / 2 →
      |x| < s / 2 → s / 2 < |-lam * x + (1 + lam) * cx| := by
    intro s x cx lam hs0 hlampos hcx0 hxb
    rw [abs_lt] at hxb
    rcases le_or_gt 0 cx with hc | hc
    · have hcxeq : cx = s / 2 := by
        have := hcx0; rw [abs_of_nonneg hc] at this; exact this
      rw [abs_of_pos (by nlinarith : (0:ℝ) < -lam * x + (1 + lam) * cx)]
      nlinarith
    · have hcxeq : cx = -s / 2 := by
        have := hcx0; rw [abs_of_neg (show cx < 0 from hc)] at this; linarith
      rw [abs_of_neg (by nlinarith : -lam * x + (1 + lam) * cx < 0)]
      nlinarith
  have hlam_alg : ∀ (d r : ℝ), 0 ≤ d → d < r →
      (1 + (r - d) / (2 * (d + 1))) * d < r := by
    intro d r hd0 hdlt
    have h1 : (r - d) / (2 * (d + 1)) * d < (r - d) / 2 := by
      have heq : (r - d) / (2 * (d + 1)) * d = ((r - d) / 2) * (d / (d + 1)) := by
        field_simp
      rw [heq]
      have h2 : d / (d + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      nlinarith [sub_pos.mpr hdlt, h2, div_nonneg hd0 (by linarith : (0:ℝ) ≤ d + 1)]
    linarith
  constructor
  · have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hsqrt32 : 3 / 2 < Real.sqrt 3 := by nlinarith [hsqrt, hsqrtpos]
    have hsqrt53 : 5 / 3 < Real.sqrt 3 := by nlinarith [hsqrt, hsqrtpos]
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
        -(p 0 * (Real.sqrt 3 / 2) + p 1 / 2) < 1 ∧
        -(-p 0 * (Real.sqrt 3 / 2) + p 1 / 2) < 1 ∧
        p 0 * (Real.sqrt 3 / 2) - p 1 / 2 < 1 ∧
        -p 0 * (Real.sqrt 3 / 2) - p 1 / 2 < 1 ∧
        |(Real.sqrt 3 * p 0 - p 1) / 2| < 1 ∧
        |(p 0 + Real.sqrt 3 * p 1) / 2| < Real.sqrt 3 / 2 := by
      intro p hp
      obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
      refine ⟨by rw [abs_lt]; constructor <;> linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
      · have heq : Real.sqrt 3 * (-(p 0 * (Real.sqrt 3 / 2) + p 1 / 2))
            = -p 0 - (p 0 + Real.sqrt 3 * p 1) / 2 := by
          linear_combination (-p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (-(p 0 * (Real.sqrt 3 / 2) + p 1 / 2))
            < Real.sqrt 3 * 1 := by rw [heq]; linarith
        exact lt_of_mul_lt_mul_left h hsqrtpos.le
      · have heq : Real.sqrt 3 * (-(-p 0 * (Real.sqrt 3 / 2) + p 1 / 2))
            = p 0 + (p 0 - Real.sqrt 3 * p 1) / 2 := by
          linear_combination (p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (-(-p 0 * (Real.sqrt 3 / 2) + p 1 / 2))
            < Real.sqrt 3 * 1 := by rw [heq]; linarith
        exact lt_of_mul_lt_mul_left h hsqrtpos.le
      · have heq : Real.sqrt 3 * (p 0 * (Real.sqrt 3 / 2) - p 1 / 2)
            = p 0 + (p 0 - Real.sqrt 3 * p 1) / 2 := by
          linear_combination (p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (p 0 * (Real.sqrt 3 / 2) - p 1 / 2)
            < Real.sqrt 3 * 1 := by rw [heq]; linarith
        exact lt_of_mul_lt_mul_left h hsqrtpos.le
      · have heq : Real.sqrt 3 * (-p 0 * (Real.sqrt 3 / 2) - p 1 / 2)
            = -p 0 - (p 0 + Real.sqrt 3 * p 1) / 2 := by
          linear_combination (-p 0 / 2) * hsqrt
        have h : Real.sqrt 3 * (-p 0 * (Real.sqrt 3 / 2) - p 1 / 2)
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
    refine ⟨⟨![⟨⟨fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2],
          fun q => !₂[(Real.sqrt 3 * (q 0 + (3 / 2)) + q 1) / 2,
            (-(q 0 + (3 / 2)) + Real.sqrt 3 * q 1) / 2],
          fun p => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * (((Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2))
                  + (3 / 2)) + (p 0 + Real.sqrt 3 * p 1) / 2) / 2 = p 0
              linear_combination (p 0 / 4) * hsqrt
            · show (-(((Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2))
                  + (3 / 2)) + Real.sqrt 3 * ((p 0 + Real.sqrt 3 * p 1) / 2)) / 2 = p 1
              linear_combination (p 1 / 4) * hsqrt,
          fun q => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * ((Real.sqrt 3 * (q 0 + (3 / 2)) + q 1) / 2)
                  - (-(q 0 + (3 / 2)) + Real.sqrt 3 * q 1) / 2) / 2
                  - (3 / 2) = q 0
              linear_combination ((q 0 + (3 / 2)) / 4) * hsqrt
            · show ((Real.sqrt 3 * (q 0 + (3 / 2)) + q 1) / 2
                  + Real.sqrt 3 * ((-(q 0 + (3 / 2)) + Real.sqrt 3 * q 1) / 2)) / 2 = q 1
              linear_combination (q 1 / 4) * hsqrt⟩, ?_⟩,
        ⟨Equiv.addRight !₂[0, 3 / 2], ?_⟩,
        ⟨⟨fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2],
          fun q => !₂[(Real.sqrt 3 * (q 0 - (3 / 2)) + q 1) / 2,
            (-(q 0 - (3 / 2)) + Real.sqrt 3 * q 1) / 2],
          fun p => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * (((Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2))
                  - (3 / 2)) + (p 0 + Real.sqrt 3 * p 1) / 2) / 2 = p 0
              linear_combination (p 0 / 4) * hsqrt
            · show (-(((Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2))
                  - (3 / 2)) + Real.sqrt 3 * ((p 0 + Real.sqrt 3 * p 1) / 2)) / 2 = p 1
              linear_combination (p 1 / 4) * hsqrt,
          fun q => by
            ext i
            fin_cases i
            · show (Real.sqrt 3 * ((Real.sqrt 3 * (q 0 - (3 / 2)) + q 1) / 2)
                  - (-(q 0 - (3 / 2)) + Real.sqrt 3 * q 1) / 2) / 2
                  + (3 / 2) = q 0
              linear_combination ((q 0 - (3 / 2)) / 4) * hsqrt
            · show ((Real.sqrt 3 * (q 0 - (3 / 2)) + q 1) / 2
                  + Real.sqrt 3 * ((-(q 0 - (3 / 2)) + Real.sqrt 3 * q 1) / 2)) / 2 = q 1
              linear_combination (q 1 / 4) * hsqrt⟩, ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist !₂[(Real.sqrt 3 * x 0 - x 1) / 2 - (3 / 2),
          (x 0 + Real.sqrt 3 * x 1) / 2]
        !₂[(Real.sqrt 3 * y 0 - y 1) / 2 - (3 / 2),
          (y 0 + Real.sqrt 3 * y 1) / 2] = dist x y
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      congr 1
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 4 * hsqrt
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 3 / 2]) (y + !₂[0, 3 / 2]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist !₂[(Real.sqrt 3 * x 0 - x 1) / 2 + (3 / 2),
          (x 0 + Real.sqrt 3 * x 1) / 2]
        !₂[(Real.sqrt 3 * y 0 - y 1) / 2 + (3 / 2),
          (y 0 + Real.sqrt 3 * y 1) / 2] = dist x y
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      congr 1
      linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) / 4 * hsqrt
    ·
      have hd01 : Disjoint ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2),
              (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
          ((fun p => p + !₂[0, 3 / 2]) '' RegularPolygon 6 1) := by
        apply hdisj_gen _ _ (Real.sqrt 3 / 2) (1 / 2) (-7 / 20)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2)) * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (1 / 2)
              = p 0 - 3 * Real.sqrt 3 / 4 := by
            linear_combination (p 0 / 4) * hsqrt
          rw [abs_lt] at hb0
          linarith [heq, hb0.2, hsqrt32]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
      have hd02 : Disjoint ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1)
        ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1) := by
        apply hdisj_gen _ _ 1 0 0
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.2]
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          rw [abs_lt] at hrot
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          linarith [hrot.1]
      have hd12 : Disjoint ((fun p => p + !₂[0, 3 / 2]) '' RegularPolygon 6 1)
        ((fun p => !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2]) '' RegularPolygon 6 1) := by
        apply hdisj_gen _ _ (Real.sqrt 3 / 2) (-1 / 2) (7 / 20)
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          simp only [PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons]
          linarith
        · intro p hp
          obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
          obtain ⟨h0, h3, h1, h4, h5, h2⟩ := hcon p hp
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have heq : ((Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2)) * (Real.sqrt 3 / 2)
              + (p 0 + Real.sqrt 3 * p 1) / 2 * (-1 / 2)
              = (p 0 - Real.sqrt 3 * p 1) / 2 + 3 * Real.sqrt 3 / 4 := by
            linear_combination (p 0 / 4) * hsqrt
          linarith [heq, h2, hsqrt32]
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hd01
      · exact hd02
      · exact hd01.symm
      · exact absurd rfl hij
      · exact hd12
      · exact hd02.symm
      · exact hd12.symm
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
        rw [abs_lt] at hrot hroty
        show !₂[(Real.sqrt 3 * p 0 - p 1) / 2 - (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2] ∈ XPentomino (Real.sqrt 3)
        simp only [XPentomino, Set.mem_setOf_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
      · rintro q ⟨p, hp, rfl⟩
        obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
        rw [abs_lt] at hb0 hb1
        show (p + !₂[0, 3 / 2]) ∈ XPentomino (Real.sqrt 3)
        simp only [XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨?_, ?_, Or.inl ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
      · rintro q ⟨p, hp, rfl⟩
        obtain ⟨hb0, hb1, hv1, hv2, hv3, hv4, hv5, hv6, hrot, hroty⟩ := hb p hp
        rw [abs_lt] at hrot hroty
        show !₂[(Real.sqrt 3 * p 0 - p 1) / 2 + (3 / 2),
            (p 0 + Real.sqrt 3 * p 1) / 2] ∈ XPentomino (Real.sqrt 3)
        simp only [XPentomino, Set.mem_setOf_eq, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨?_, ?_, Or.inr ?_⟩
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
        · rw [abs_lt]; constructor <;> linarith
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
        q ∈ XPentomino s := fun i q hq => P.inside i (himage i q hq)
    have hcenter : ∀ i : Fin 3, P.embeddings i !₂[0, 0] ∈ XPentomino s :=
      fun i => hmem i _ (by simp)
    have hs0 : 0 < s := by
      have h := (hcenter 0).2.1
      have h2 := abs_nonneg ((P.embeddings 0 !₂[0, 0]) 1)
      linarith
    -- test point at distance t in a coordinate direction
    have htest : ∀ (i : Fin 3) (u : ℝ²) (t : ℝ), ‖u‖ = 1 → 0 ≤ t → t < Real.sqrt 3 / 2 →
        P.embeddings i !₂[0, 0] + t • u ∈ XPentomino s := by
      intro i u t hu ht0 ht1
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hu, mul_one]
      exact ht1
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
      have h3 : (Real.sqrt 3) ^ 2 ≤ dist (P.embeddings i !₂[0, 0])
          (P.embeddings j !₂[0, 0]) ^ 2 :=
        pow_le_pow_left₀ hsqrtpos.le hdist2 2
      linarith only [h3, hsqrt]
    have hbound : ∀ i : Fin 3, |(P.embeddings i !₂[0, 0]) 0| < s / 2 ∧
        |(P.embeddings i !₂[0, 0]) 1| < s / 2 := by
      intro i
      have ht : s / 2 < (s / 2 + Real.sqrt 3 / 2) / 2 ∧
          (s / 2 + Real.sqrt 3 / 2) / 2 < Real.sqrt 3 / 2 := by constructor <;> linarith
      constructor
      · by_contra hge
        rw [not_lt] at hge
        have hq1 := htest i !₂[0, 1] ((s / 2 + Real.sqrt 3 / 2) / 2) (by
          simp [EuclideanSpace.norm_eq]) (by linarith) ht.2
        have hq2 := htest i !₂[0, -1] ((s / 2 + Real.sqrt 3 / 2) / 2) (by
          simp [EuclideanSpace.norm_eq]) (by linarith) ht.2
        have hor1 := hq1.2.2
        have hor2 := hq2.2.2
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
        rcases hor1 with h | h
        · linarith
        · rcases hor2 with h2 | h2
          · linarith
          · rw [abs_lt] at h h2; linarith [ht.1]
      · by_contra hge
        rw [not_lt] at hge
        have hq1 := htest i !₂[1, 0] ((s / 2 + Real.sqrt 3 / 2) / 2) (by
          simp [EuclideanSpace.norm_eq]) (by linarith) ht.2
        have hq2 := htest i !₂[-1, 0] ((s / 2 + Real.sqrt 3 / 2) / 2) (by
          simp [EuclideanSpace.norm_eq]) (by linarith) ht.2
        have hor1 := hq1.2.2
        have hor2 := hq2.2.2
        simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
        rcases hor1 with h | h
        · rcases hor2 with h2 | h2
          · rw [abs_lt] at h h2; linarith [ht.1]
          · linarith
        · linarith
    -- centre norm ≤ s/2 via notch corner
    have hnorm : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 0 ^ 2
        + (P.embeddings i !₂[0, 0]) 1 ^ 2 ≤ s ^ 2 / 4 := by
      intro i
      by_contra hgt
      rw [not_le] at hgt
      set x := (P.embeddings i !₂[0, 0]) 0 with hx
      set y := (P.embeddings i !₂[0, 0]) 1 with hy
      obtain ⟨hxb, hyb⟩ := hbound i
      rw [abs_lt] at hxb hyb
      -- corner in sign direction of centre
      obtain ⟨cx, hcx0, hcx1⟩ : ∃ cx : ℝ, |cx| = s / 2 ∧ x * cx = |x| * (s / 2) := by
        rcases le_or_gt 0 x with h | h
        · exact ⟨s / 2, abs_of_nonneg (by linarith), by rw [abs_of_nonneg h]⟩
        · exact ⟨-s / 2, by rw [abs_of_nonpos (by linarith : -s / 2 ≤ 0)]; ring,
            by show x * (-s / 2) = |x| * (s / 2); rw [abs_of_neg (show x < 0 from h)]; ring⟩
      obtain ⟨cy, hcy0, hcy1⟩ : ∃ cy : ℝ, |cy| = s / 2 ∧ y * cy = |y| * (s / 2) := by
        rcases le_or_gt 0 y with h | h
        · exact ⟨s / 2, abs_of_nonneg (by linarith), by rw [abs_of_nonneg h]⟩
        · exact ⟨-s / 2, by rw [abs_of_nonpos (by linarith : -s / 2 ≤ 0)]; ring,
            by show y * (-s / 2) = |y| * (s / 2); rw [abs_of_neg (show y < 0 from h)]; ring⟩
      have hcorner2 : (cx - x) ^ 2 + (cy - y) ^ 2 ≤ s ^ 2 / 4 := by
        have hax : |x| ^ 2 ≤ s * |x| / 2 := by
          have h1 : |x| < s / 2 := abs_lt.mpr hxb
          nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h1.le)]
        have hay : |y| ^ 2 ≤ s * |y| / 2 := by
          have h1 : |y| < s / 2 := abs_lt.mpr hyb
          nlinarith only [mul_nonneg (abs_nonneg y) (sub_nonneg.mpr h1.le)]
        have hsum : s / 2 < |x| + |y| := hsum_alg s x y hs0 hgt
        have hcx2 : cx ^ 2 = s ^ 2 / 4 := by rw [← sq_abs, hcx0]; ring
        have hcy2 : cy ^ 2 = s ^ 2 / 4 := by rw [← sq_abs, hcy0]; ring
        exact hcorner_alg s x y cx cy hs0 hcx2 hcy2 hcx1 hcy1 hax hay hsum
      -- test point past corner, inside disc, in notch
      set d : ℝ := Real.sqrt ((cx - x) ^ 2 + (cy - y) ^ 2) with hd
      have hdlt : d < Real.sqrt 3 / 2 := by
        rw [hd, Real.sqrt_lt' (by linarith only [hsqrtpos])]
        have hs2 : s ^ 2 < 3 := by nlinarith only [hs, hs0, hsqrtpos, hsqrt]
        linarith only [hcorner2, hs2, hsqrt]
      set lam : ℝ := (Real.sqrt 3 / 2 - d) / (2 * (d + 1)) with hlam
      have hlampos : 0 < lam := by
        rw [hlam]; positivity
      have hq := hmem i (P.embeddings i !₂[0, 0] + (1 + lam) • (!₂[cx, cy] - P.embeddings i !₂[0, 0])) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith only [hlampos] : (0:ℝ) < 1 + lam)]
        have hnormv : ‖!₂[cx, cy] - P.embeddings i !₂[0, 0]‖ = d := by
          rw [hd, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
          congr 1
        rw [hnormv, hlam]
        exact hlam_alg d (Real.sqrt 3 / 2) (Real.sqrt_nonneg _) hdlt)
      have hqx : s / 2 < |(P.embeddings i !₂[0, 0]
          + (1 + lam) • (!₂[cx, cy] - P.embeddings i !₂[0, 0])) 0| := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_zero,
          Matrix.head_cons, smul_eq_mul]
        show s / 2 < |x + (1 + lam) * (cx - x)|
        have h1 : x + (1 + lam) * (cx - x) = -lam * x + (1 + lam) * cx := by ring
        rw [h1]
        exact hcoord_alg s x cx lam hs0 hlampos hcx0 (abs_lt.mpr hxb)
      have hqy : s / 2 < |(P.embeddings i !₂[0, 0]
          + (1 + lam) • (!₂[cx, cy] - P.embeddings i !₂[0, 0])) 1| := by
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, Matrix.cons_val_one,
          Matrix.head_cons, smul_eq_mul]
        show s / 2 < |y + (1 + lam) * (cy - y)|
        have h1 : y + (1 + lam) * (cy - y) = -lam * y + (1 + lam) * cy := by ring
        rw [h1]
        exact hcoord_alg s y cy lam hs0 hlampos hcy0 (abs_lt.mpr hyb)
      rcases hq.2.2 with h | h
      · linarith only [hqx, h]
      · linarith only [hqy, h]
    have hp01 := hpair 0 1 (by norm_num)
    have hn0 := hnorm 0
    have hn1 := hnorm 1
    have hs2 : s ^ 2 < 3 := by nlinarith only [hs, hs0, hsqrtpos, hsqrt]
    exact hfinal_alg s _ _ _ _ hs2 hp01 hn0 hn1

end SquarePacking
