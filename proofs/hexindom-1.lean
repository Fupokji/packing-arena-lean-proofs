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

theorem hexindom_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (RegularPolygon 6 1) (Domino s))} (√(3)) := by
  constructor
  · refine ⟨⟨fun _ => ⟨⟨fun p => !₂[-p 1 + 1, p 0 + Real.sqrt 3 / 2],
        fun q => !₂[q 1 - Real.sqrt 3 / 2, 1 - q 0], ?_, ?_⟩, ?_⟩, ?_, ?_⟩⟩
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
    · intro i j h; exact absurd (Subsingleton.elim i j) h
    · rintro i q ⟨p, hp, rfl⟩
      have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((6:ℕ):ℝ))) = Real.sqrt 3 / 2 := by
        norm_num only [Nat.cast_ofNat]
        rw [Real.tan_pi_div_six]
        have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
        field_simp
      have hb : ∀ i : Fin 6, p 0 * Real.cos (2 * Real.pi * i / 6) + p 1 * Real.sin (2 * Real.pi * i / 6)
          < Real.sqrt 3 / 2 := by
        intro i
        have h := hp i
        rwa [show (1:ℝ) / (2 * Real.tan (Real.pi / ((6:ℕ):ℝ))) = Real.sqrt 3 / 2 from hap] at h
      have hb0 : p 0 < Real.sqrt 3 / 2 := by
        have h := hb 0
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((0 : Fin 6) : ℕ) / 6 = 0 by norm_num, Real.cos_zero, Real.sin_zero] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      have hb3 : -(p 0) < Real.sqrt 3 / 2 := by
        have h := hb 3
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((3 : Fin 6) : ℕ) / 6 = Real.pi by norm_num; ring, Real.cos_pi, Real.sin_pi] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      have hb1 : p 0 / 2 + Real.sqrt 3 * p 1 / 2 < Real.sqrt 3 / 2 := by
        have h := hb 1
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((1 : Fin 6) : ℕ) / 6 = Real.pi / 3 by norm_num; ring, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      have hb2 : -(p 0) / 2 + Real.sqrt 3 * p 1 / 2 < Real.sqrt 3 / 2 := by
        have h := hb 2
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((2 : Fin 6) : ℕ) / 6 = Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      have hb4 : -(p 0) / 2 - Real.sqrt 3 * p 1 / 2 < Real.sqrt 3 / 2 := by
        have h := hb 4
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((4 : Fin 6) : ℕ) / 6 = Real.pi / 3 + Real.pi by norm_num; ring, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      have hb5 : p 0 / 2 - Real.sqrt 3 * p 1 / 2 < Real.sqrt 3 / 2 := by
        have h := hb 5
        norm_num only [Fin.isValue, Fin.val_ofNat, Nat.cast_ofNat] at h
        rw [show 2 * Real.pi * ((5 : Fin 6) : ℕ) / 6 = 2 * Real.pi - Real.pi / 3 by norm_num; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three] at h
        nlinarith [h, Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      change !₂[-p 1 + 1, p 0 + Real.sqrt 3 / 2] ∈ Domino (Real.sqrt 3)
      have hsqrt1 : (1:ℝ) < Real.sqrt 3 := by
        nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
          Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] <;> nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((6:ℕ):ℝ))) = Real.sqrt 3 / 2 := by
      norm_num only [Nat.cast_ofNat]
      rw [Real.tan_pi_div_six]
      have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      field_simp
    set f := P.embeddings 0
    set m : ℝ² := !₂[0, 0] with hm
    have hfm : f m ∈ Domino s := by
      apply P.inside 0
      refine ⟨m, ?_, rfl⟩
      intro i
      simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hap]
      simp only [zero_mul, add_zero]
      positivity
    have hs0 : 0 < s := lt_trans hfm.2.2.1 hfm.2.2.2
    set t := (s + Real.sqrt 3) / 4 with ht
    have ht0 : 0 < t := by
      have : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      linarith
    have ht1 : t < Real.sqrt 3 / 2 := by linarith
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
    have hdist : ∀ x : ℝ², dist x m = t → x ∈ RegularPolygon 6 1 := by
      intro x hx i
      have h2 : (x 0) ^ 2 + (x 1) ^ 2 = t ^ 2 := by
        have h3 := congrArg (· ^ 2) hx
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h3
        simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
        nlinarith [h3]
      rw [show (1:ℝ) / (2 * Real.tan (Real.pi / ((6:ℕ):ℝ))) = Real.sqrt 3 / 2 from hap]
      have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * i / 6)
      nlinarith [sq_nonneg (x 0 * Real.sin (2 * Real.pi * i / 6) - x 1 * Real.cos (2 * Real.pi * i / 6)),
        sq_nonneg (x 0 * Real.cos (2 * Real.pi * i / 6) + x 1 * Real.sin (2 * Real.pi * i / 6) + Real.sqrt 3 / 2),
        Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
    have hp_dom := P.inside 0 ⟨p, hdist p hdp, rfl⟩
    have hq_dom := P.inside 0 ⟨q, hdist q hdq, rfl⟩
    rw [hfp] at hp_dom
    rw [hfq] at hq_dom
    have hy1 : (f m) 1 + t < s := by simpa using hp_dom.2.2.2
    have hy0 : 0 < (f m) 1 - t := by simpa using hq_dom.2.2.1
    linarith

end SquarePacking
