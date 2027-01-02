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

theorem cirinhex_3_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 3 (Circle 1) (RegularPolygon 6 s))} (4/√(3)) := by
  constructor
  · have hinside_c : ∀ (c : ℝ²),
        (∀ k : Fin 6, c 0 * Real.cos (2 * Real.pi * k / 6)
          + c 1 * Real.sin (2 * Real.pi * k / 6) ≤ 1) →
        ∀ p : ℝ², p ∈ Circle 1 → p + c ∈ RegularPolygon 6 (4 / Real.sqrt 3) := by
      intro c hc p hp
      have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
      have hpnorm : ‖p‖ < 1 := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        have h1 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) < Real.sqrt 1 :=
          Real.sqrt_lt_sqrt (by positivity) hp0
        simpa using h1
      intro k
      have hap : (4 / Real.sqrt 3) / (2 * Real.tan (Real.pi / 6)) = 2 := by
        rw [Real.tan_pi_div_six]
        field_simp
        norm_num
      norm_num only [Nat.cast_ofNat]
      rw [hap]
      set u : ℝ² := !₂[Real.cos (2 * Real.pi * k / 6), Real.sin (2 * Real.pi * k / 6)] with hu
      have hunorm : ‖u‖ = 1 := by
        rw [hu, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Real.norm_eq_abs, sq_abs]
        rw [Real.cos_sq_add_sin_sq]
        norm_num
      have hdotp : |p 0 * Real.cos (2 * Real.pi * k / 6)
          + p 1 * Real.sin (2 * Real.pi * k / 6)| < 1 := by
        have h1 := abs_real_inner_le_norm p u
        rw [hunorm, mul_one] at h1
        have h2 : @inner ℝ ℝ² _ p u
            = p 0 * Real.cos (2 * Real.pi * k / 6)
              + p 1 * Real.sin (2 * Real.pi * k / 6) := by
          simp [hu, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
        rw [h2] at h1
        linarith
      rw [abs_lt] at hdotp
      have hck := hc k
      simp only [PiLp.add_apply]
      linarith
    have hdisj_c : ∀ (c d : ℝ²), (c 0 - d 0) ^ 2 + (c 1 - d 1) ^ 2 = 4 →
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
    refine ⟨⟨![⟨Equiv.addRight !₂[0, 2/Real.sqrt 3], ?_⟩,
        ⟨Equiv.addRight !₂[-1, -1/Real.sqrt 3], ?_⟩,
        ⟨Equiv.addRight !₂[1, -1/Real.sqrt 3], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 2/Real.sqrt 3]) (y + !₂[0, 2/Real.sqrt 3]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[-1, -1/Real.sqrt 3]) (y + !₂[-1, -1/Real.sqrt 3]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[1, -1/Real.sqrt 3]) (y + !₂[1, -1/Real.sqrt 3]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 2/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[-1, -1/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[0, 2/Real.sqrt 3] !₂[-1, -1/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 2/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[1, -1/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[0, 2/Real.sqrt 3] !₂[1, -1/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-1, -1/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[0, 2/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[-1, -1/Real.sqrt 3] !₂[0, 2/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-1, -1/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[1, -1/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[-1, -1/Real.sqrt 3] !₂[1, -1/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, -1/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[0, 2/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[1, -1/Real.sqrt 3] !₂[0, 2/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[1, -1/Real.sqrt 3]) '' Circle 1)
          ((fun p => p + !₂[-1, -1/Real.sqrt 3]) '' Circle 1)
        apply hdisj_c !₂[1, -1/Real.sqrt 3] !₂[-1, -1/Real.sqrt 3]
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          nlinarith [hsqrt]
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        apply hinside_c !₂[0, 2/Real.sqrt 3] _ p hp
        intro k
        fin_cases k
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 0 / 6 = 0 by norm_num, Real.cos_zero, Real.sin_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        apply hinside_c !₂[-1, -1/Real.sqrt 3] _ p hp
        intro k
        fin_cases k
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 0 / 6 = 0 by norm_num, Real.cos_zero, Real.sin_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        apply hinside_c !₂[1, -1/Real.sqrt 3] _ p hp
        intro k
        fin_cases k
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 0 / 6 = 0 by norm_num, Real.cos_zero, Real.sin_zero]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 1 / 6 = Real.pi / 3 by ring, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 2 / 6 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 3 / 6 = Real.pi by ring, Real.cos_pi, Real.sin_pi]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 4 / 6 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
        · norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat]
          rw [show 2 * Real.pi * 5 / 6 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
          field_simp
          norm_num
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrtpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hmem : ∀ (i : Fin 3) (q : ℝ²), dist q (P.embeddings i !₂[0, 0]) < 1 →
        q ∈ RegularPolygon 6 s := by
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
        nlinarith [mul_pos (sub_pos.mpr hd)
          (show (0:ℝ) < 1 + dist ((P.embeddings i).symm q) !₂[0, 0] by linarith)])
    have hap : s / (2 * Real.tan (Real.pi / 6)) = s * Real.sqrt 3 / 2 := by
      rw [Real.tan_pi_div_six]
      field_simp
    -- center dot bounds: |dot(c_i, u)| ≤ a for u in three directions, a = s√3/2 - 1
    set a := s * Real.sqrt 3 / 2 - 1 with ha
    have hdot : ∀ (i : Fin 3) (k : Fin 6),
        (P.embeddings i !₂[0, 0]) 0 * Real.cos (2 * Real.pi * k / 6)
          + (P.embeddings i !₂[0, 0]) 1 * Real.sin (2 * Real.pi * k / 6) ≤ a := by
      intro i k
      by_contra hlt
      rw [not_le] at hlt
      set d := (P.embeddings i !₂[0, 0]) 0 * Real.cos (2 * Real.pi * k / 6)
        + (P.embeddings i !₂[0, 0]) 1 * Real.sin (2 * Real.pi * k / 6) with hd_def
      set t := (max (s * Real.sqrt 3 / 2 - d) 0 + 1) / 2 with ht
      have ht1 : t < 1 := by
        have h1 : max (s * Real.sqrt 3 / 2 - d) 0 < 1 := by
          apply max_lt _ (by norm_num)
          rw [ha] at hlt
          linarith
        linarith
      have ht0 : 0 ≤ t := by
        have h1 : (0:ℝ) ≤ max (s * Real.sqrt 3 / 2 - d) 0 := le_max_right _ _
        linarith
      have hgt : s * Real.sqrt 3 / 2 - d < t := by
        have h1 : s * Real.sqrt 3 / 2 - d ≤ max (s * Real.sqrt 3 / 2 - d) 0 :=
          le_max_left _ _
        have h2 : max (s * Real.sqrt 3 / 2 - d) 0 < 1 := by
          apply max_lt _ (by norm_num)
          rw [ha] at hlt
          linarith
        linarith
      set u : ℝ² := !₂[Real.cos (2 * Real.pi * k / 6), Real.sin (2 * Real.pi * k / 6)] with hu
      set q := P.embeddings i !₂[0, 0] + t • u with hq
      have hd : dist q (P.embeddings i !₂[0, 0]) = t := by
        rw [hq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0]
        have hnormu : ‖u‖ = 1 := by
          rw [hu, EuclideanSpace.norm_eq]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.head_cons, Real.norm_eq_abs, sq_abs]
          rw [Real.cos_sq_add_sin_sq]
          norm_num
        rw [hnormu, mul_one]
      have hqmem := hmem i q (by rw [hd]; exact ht1)
      have hcon := hqmem k
      norm_num only [Nat.cast_ofNat] at hcon
      rw [hap] at hcon
      have hdotq : q 0 * Real.cos (2 * Real.pi * k / 6)
          + q 1 * Real.sin (2 * Real.pi * k / 6) = d + t := by
        simp only [hq, hu, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons, smul_eq_mul]
        have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * k / 6)
        nlinarith [hcs, hd_def]
      rw [hdotq] at hcon
      linarith
    have ha0 : 0 ≤ a := by
      have h0 := hdot 0 0
      have h3 := hdot 0 3
      rw [show 2 * Real.pi * (((0:Fin 6):ℕ):ℝ) / 6 = 0 by norm_num, Real.cos_zero,
        Real.sin_zero] at h0
      rw [show 2 * Real.pi * (((3:Fin 6):ℕ):ℝ) / 6 = Real.pi by norm_num; ring, Real.cos_pi,
        Real.sin_pi] at h3
      simp only [mul_one, mul_zero, add_zero] at h0 h3
      linarith
    have ha1 : a < 1 := by
      rw [ha]
      have h1 : s * Real.sqrt 3 / 2 < 2 := by
        have h2 : (4 / Real.sqrt 3) * Real.sqrt 3 / 2 = 2 := by
          rw [div_mul_cancel₀ _ hsqrtpos.ne']; norm_num
        nlinarith [mul_lt_mul_of_pos_right hs (show (0:ℝ) < Real.sqrt 3 / 2 by positivity)]
      linarith
    -- per-center norm bound
    have hnorm : ∀ i : Fin 3, (P.embeddings i !₂[0, 0]) 0 ^ 2
        + (P.embeddings i !₂[0, 0]) 1 ^ 2 ≤ 4 * a ^ 2 / 3 := by
      intro i
      have hx : |(P.embeddings i !₂[0, 0]) 0| ≤ a := by
        have h0 := hdot i 0
        have h3 := hdot i 3
        rw [show 2 * Real.pi * (((0:Fin 6):ℕ):ℝ) / 6 = 0 by norm_num, Real.cos_zero,
          Real.sin_zero] at h0
        rw [show 2 * Real.pi * (((3:Fin 6):ℕ):ℝ) / 6 = Real.pi by norm_num; ring, Real.cos_pi,
          Real.sin_pi] at h3
        simp only [mul_one, mul_zero, add_zero, mul_neg, neg_mul] at h0 h3
        rw [abs_le]
        constructor <;> linarith
      have hxy : |(P.embeddings i !₂[0, 0]) 0|
          + Real.sqrt 3 * |(P.embeddings i !₂[0, 0]) 1| ≤ 2 * a := by
        have h1 := hdot i 1
        have h2 := hdot i 2
        have h4 := hdot i 4
        have h5 := hdot i 5
        rw [show 2 * Real.pi * (((1:Fin 6):ℕ):ℝ) / 6 = Real.pi / 3 by norm_num; ring,
          Real.cos_pi_div_three, Real.sin_pi_div_three] at h1
        rw [show 2 * Real.pi * (((2:Fin 6):ℕ):ℝ) / 6 = Real.pi - Real.pi / 3 by norm_num; ring,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three,
          Real.sin_pi_div_three] at h2
        rw [show 2 * Real.pi * (((4:Fin 6):ℕ):ℝ) / 6 = Real.pi / 3 + Real.pi by norm_num; ring,
          Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three,
          Real.sin_pi_div_three] at h4
        rw [show 2 * Real.pi * (((5:Fin 6):ℕ):ℝ) / 6 = 2 * Real.pi - Real.pi / 3 by norm_num; ring,
          Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three,
          Real.sin_pi_div_three] at h5
        rcases lt_or_ge ((P.embeddings i !₂[0, 0]) 0) 0 with hx0 | hx0 <;>
          rcases lt_or_ge ((P.embeddings i !₂[0, 0]) 1) 0 with hy0 | hy0
        · rw [abs_of_neg hx0, abs_of_neg hy0]; nlinarith
        · rw [abs_of_neg hx0, abs_of_nonneg hy0]; nlinarith
        · rw [abs_of_nonneg hx0, abs_of_neg hy0]; nlinarith
        · rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; nlinarith
      have hx2 : (P.embeddings i !₂[0, 0]) 0 ^ 2 = |(P.embeddings i !₂[0, 0]) 0| ^ 2 := by
        rw [sq_abs]
      have hy2 : (P.embeddings i !₂[0, 0]) 1 ^ 2 = |(P.embeddings i !₂[0, 0]) 1| ^ 2 := by
        rw [sq_abs]
      rw [hx2, hy2]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx) (abs_nonneg ((P.embeddings i !₂[0, 0]) 0)),
        mul_nonneg (show (0:ℝ) ≤ 2 * a - |(P.embeddings i !₂[0, 0]) 0|
          - Real.sqrt 3 * |(P.embeddings i !₂[0, 0]) 1| by linarith)
          (show (0:ℝ) ≤ 2 * a - |(P.embeddings i !₂[0, 0]) 0|
            + Real.sqrt 3 * |(P.embeddings i !₂[0, 0]) 1| by
            nlinarith [abs_nonneg ((P.embeddings i !₂[0, 0]) 0),
              abs_nonneg ((P.embeddings i !₂[0, 0]) 1)]),
        abs_nonneg ((P.embeddings i !₂[0, 0]) 0), abs_nonneg ((P.embeddings i !₂[0, 0]) 1)]
    -- pair distances
    have hdist : ∀ i j : Fin 3, i ≠ j →
        2 ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
      intro i j hij
      by_contra hlt
      rw [not_le] at hlt
      set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
      have hdm : ∀ e : Fin 3, e = i ∨ e = j → dist m (P.embeddings e !₂[0, 0]) < 1 := by
        intro e he
        rw [hm, dist_eq_norm]
        have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
            - P.embeddings e !₂[0, 0]
            = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0])
              ∨ (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
            - P.embeddings e !₂[0, 0]
            = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
          rcases he with rfl | rfl
          · right; module
          · left; module
        rcases h1 with h1 | h1 <;>
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm] <;>
          linarith [dist_comm (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0])]
      have hmem_img : ∀ e : Fin 3, e = i ∨ e = j → m ∈ P.embeddings e '' Circle 1 := by
        intro e he
        refine ⟨(P.embeddings e).symm m, ?_, by simp⟩
        have hd : dist ((P.embeddings e).symm m) !₂[0, 0] < 1 := by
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
        simpa [Circle] using (show ((P.embeddings e).symm m) 0 ^ 2
          + ((P.embeddings e).symm m) 1 ^ 2 < 1 by
          rw [h2]
          have hdnn : (0:ℝ) ≤ dist ((P.embeddings e).symm m) !₂[0, 0] := dist_nonneg
          nlinarith [mul_pos (sub_pos.mpr hd)
            (show (0:ℝ) < 1 + dist ((P.embeddings e).symm m) !₂[0, 0] by linarith)])
      exact Set.disjoint_left.mp (P.disjoint hij) (hmem_img i (Or.inl rfl))
        (hmem_img j (Or.inr rfl))
    have hpair : ∀ i j : Fin 3, i ≠ j →
        4 ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      rw [← h1]
      have h2 := hdist i j hij
      have h3 : (0:ℝ) ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) :=
        dist_nonneg
      nlinarith
    have hp01 := hpair 0 1 (by decide)
    have hp02 := hpair 0 2 (by decide)
    have hp12 := hpair 1 2 (by decide)
    have hn0 := hnorm 0
    have hn1 := hnorm 1
    have hn2 := hnorm 2
    have hid : (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        = 3 * (((P.embeddings 0 !₂[0, 0]) 0 ^ 2 + (P.embeddings 0 !₂[0, 0]) 1 ^ 2)
          + ((P.embeddings 1 !₂[0, 0]) 0 ^ 2 + (P.embeddings 1 !₂[0, 0]) 1 ^ 2)
          + ((P.embeddings 2 !₂[0, 0]) 0 ^ 2 + (P.embeddings 2 !₂[0, 0]) 1 ^ 2))
          - (((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
            + (P.embeddings 2 !₂[0, 0]) 0) ^ 2
            + ((P.embeddings 0 !₂[0, 0]) 1 + (P.embeddings 1 !₂[0, 0]) 1
            + (P.embeddings 2 !₂[0, 0]) 1) ^ 2) := by ring
    nlinarith [sq_nonneg ((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
        + (P.embeddings 2 !₂[0, 0]) 0),
      sq_nonneg ((P.embeddings 0 !₂[0, 0]) 1 + (P.embeddings 1 !₂[0, 0]) 1
        + (P.embeddings 2 !₂[0, 0]) 1),
      mul_pos (sub_pos.mpr ha1) (show (0:ℝ) < 1 + a by linarith)]

end SquarePacking
