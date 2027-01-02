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

theorem octindom_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (RegularPolygon 8 1) (Domino s))} (1+√(2)) := by
  constructor
  · refine ⟨⟨![⟨Equiv.addRight !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2], ?_⟩,
        ⟨Equiv.addRight !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2], ?_⟩], ?_, ?_⟩⟩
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
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
          have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
            exact Real.tan_pi_div_four
          rw [Real.tan_two_mul] at h1
          have htpos : 0 < Real.tan (Real.pi / 8) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have ht1 : Real.tan (Real.pi / 8) < 1 := by
            have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
              (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            rwa [Real.tan_pi_div_four] at h
          have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
            rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
            linarith [h1]
          nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
            sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)),
            Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
        have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
          norm_num only [Nat.cast_ofNat]
          rw [htan]
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by
            nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
          field_simp
          nlinarith [hsqrt]
        have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8) + p 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 0
          simpa using h
        have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have gb : ∀ i : Fin 8, p' 0 * Real.cos (2 * Real.pi * i / 8) + p' 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp' i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have g0 : p' 0 < (1 + Real.sqrt 2) / 2 := by
          have h := gb 0
          simpa using h
        have g4 : -(p' 0) < (1 + Real.sqrt 2) / 2 := by
          have h := gb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have g2 : p' 1 < (1 + Real.sqrt 2) / 2 := by
          have h := gb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have g6 : -(p' 1) < (1 + Real.sqrt 2) / 2 := by
          have h := gb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + 3 * (1 + Real.sqrt 2) / 2 = p 0 + (1 + Real.sqrt 2) / 2 := hx
        nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
          have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
            exact Real.tan_pi_div_four
          rw [Real.tan_two_mul] at h1
          have htpos : 0 < Real.tan (Real.pi / 8) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have ht1 : Real.tan (Real.pi / 8) < 1 := by
            have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
              (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            rwa [Real.tan_pi_div_four] at h
          have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
            rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
            linarith [h1]
          nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
            sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)),
            Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
        have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
          norm_num only [Nat.cast_ofNat]
          rw [htan]
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by
            nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
          field_simp
          nlinarith [hsqrt]
        have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8) + p 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 0
          simpa using h
        have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have gb : ∀ i : Fin 8, p' 0 * Real.cos (2 * Real.pi * i / 8) + p' 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp' i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have g0 : p' 0 < (1 + Real.sqrt 2) / 2 := by
          have h := gb 0
          simpa using h
        have g4 : -(p' 0) < (1 + Real.sqrt 2) / 2 := by
          have h := gb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have g2 : p' 1 < (1 + Real.sqrt 2) / 2 := by
          have h := gb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have g6 : -(p' 1) < (1 + Real.sqrt 2) / 2 := by
          have h := gb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx2 : p' 0 + (1 + Real.sqrt 2) / 2 = p 0 + 3 * (1 + Real.sqrt 2) / 2 := hx
        nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
          have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
            exact Real.tan_pi_div_four
          rw [Real.tan_two_mul] at h1
          have htpos : 0 < Real.tan (Real.pi / 8) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have ht1 : Real.tan (Real.pi / 8) < 1 := by
            have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
              (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            rwa [Real.tan_pi_div_four] at h
          have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
            rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
            linarith [h1]
          nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
            sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)),
            Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
        have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
          norm_num only [Nat.cast_ofNat]
          rw [htan]
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by
            nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
          field_simp
          nlinarith [hsqrt]
        have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8) + p 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 0
          simpa using h
        have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        change (p + !₂[(1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) ∈ Domino (1 + Real.sqrt 2)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;>
          nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
          have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
            rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
            exact Real.tan_pi_div_four
          rw [Real.tan_two_mul] at h1
          have htpos : 0 < Real.tan (Real.pi / 8) :=
            Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have ht1 : Real.tan (Real.pi / 8) < 1 := by
            have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
              (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
            rwa [Real.tan_pi_div_four] at h
          have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
            rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
            linarith [h1]
          nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
            sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)),
            Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
        have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
          norm_num only [Nat.cast_ofNat]
          rw [htan]
          have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by
            nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
          field_simp
          nlinarith [hsqrt]
        have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8) + p 1 * Real.sin (2 * Real.pi * i / 8)
            < (1 + Real.sqrt 2) / 2 := by
          intro i
          have h := hp i
          rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap] at h
        have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 0
          simpa using h
        have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 4
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((4 : Fin 8) : ℕ) / 8 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
          simpa using h
        have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
          have h := hb 2
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((2 : Fin 8) : ℕ) / 8 = Real.pi / 2 by norm_num; ring, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
          have h := hb 6
          norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
          rw [show 2 * Real.pi * ((6 : Fin 8) : ℕ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
          simpa using h
        change (p + !₂[3 * (1 + Real.sqrt 2) / 2, (1 + Real.sqrt 2) / 2]) ∈ Domino (1 + Real.sqrt 2)
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;>
          nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
      have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
        rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
        exact Real.tan_pi_div_four
      rw [Real.tan_two_mul] at h1
      have htpos : 0 < Real.tan (Real.pi / 8) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
      have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have ht1 : Real.tan (Real.pi / 8) < 1 := by
        have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
          (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        rwa [Real.tan_pi_div_four] at h
      have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
        rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
        linarith [h1]
      nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
        sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)),
        Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
    have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
      norm_num only [Nat.cast_ofNat]
      rw [htan]
      have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by
        nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
      field_simp
      nlinarith [hsqrt]
    set f := P.embeddings 0
    set m : ℝ² := !₂[0, 0] with hm
    have hfm : f m ∈ Domino (s) := by
      apply P.inside 0
      refine ⟨m, ?_, rfl⟩
      intro i
      simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hap]
      simp only [zero_mul, add_zero]
      positivity
    have hs0 : 0 < s := lt_trans hfm.2.2.1 hfm.2.2.2
    set t := (s + (1 + Real.sqrt 2)) / 4 with ht
    have ht0 : 0 < t := by
      have : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      linarith
    have ht1 : t < (1 + Real.sqrt 2) / 2 := by linarith
    set p := f.symm (f m + t • !₂[0, 1]) with hp
    set q := f.symm (f m - t • !₂[0, 1]) with hq
    have hfp : f p = f m + t • !₂[0, 1] := by simp [hp]
    have hfq : f q = f m - t • !₂[0, 1] := by simp [hq]
    have hdp : dist p m = t := by
      have h1 : dist (f p) (f m) = t := by
        rw [hfp, dist_eq_norm, add_sub_cancel_left, norm_smul]
        simp [EuclideanSpace.norm_eq, abs_of_pos ht0]
      rwa [f.dist_eq] at h1
    have hdq : dist q m = t := by
      have h1 : dist (f q) (f m) = t := by
        rw [hfq, dist_eq_norm]
        have : f m - t • !₂[0, 1] - f m = -(t • !₂[0, 1]) := by abel
        rw [this, norm_neg, norm_smul]
        simp [EuclideanSpace.norm_eq, abs_of_pos ht0]
      rwa [f.dist_eq] at h1
    have hdist : ∀ x : ℝ², dist x m = t → x ∈ RegularPolygon 8 1 := by
      intro x hx i
      have h2 : (x 0) ^ 2 + (x 1) ^ 2 = t ^ 2 := by
        have h3 := congrArg (· ^ 2) hx
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h3
        simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
        nlinarith [h3]
      rw [show (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 from hap]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * i / 8)
      nlinarith [sq_nonneg (x 0 * Real.sin (2 * Real.pi * i / 8) - x 1 * Real.cos (2 * Real.pi * i / 8)),
        sq_nonneg (x 0 * Real.cos (2 * Real.pi * i / 8) + x 1 * Real.sin (2 * Real.pi * i / 8) + (1 + Real.sqrt 2) / 2),
        Real.sqrt_pos.2 (show (0:ℝ) < 2 by norm_num)]
    have hp_dom := P.inside 0 ⟨p, hdist p hdp, rfl⟩
    have hq_dom := P.inside 0 ⟨q, hdist q hdq, rfl⟩
    rw [hfp] at hp_dom
    rw [hfq] at hq_dom
    have hy1 : (f m) 1 + t < s := by simpa using hp_dom.2.2.2
    have hy0 : 0 < (f m) 1 - t := by simpa using hq_dom.2.2.1
    linarith

end SquarePacking
