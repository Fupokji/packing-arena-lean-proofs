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

/-- A domino, the rectangle of sides `2 * side` and `side`, without its border. -/
def Domino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < side}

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

theorem cirindom_2_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 2 (Circle 1) (Domino s))} 2 := by
  constructor
  · refine ⟨⟨![⟨Equiv.addRight !₂[1, 1], ?_⟩, ⟨Equiv.addRight !₂[3, 1], ?_⟩], ?_, ?_⟩⟩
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
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        have hp'0 : p' 0 ^ 2 + p' 1 ^ 2 < 1 := by simpa [Circle] using hp'
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx : p' 0 + 3 = p 0 + 1 := hx
        have hb1 : |p 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
        have hb2 : |p' 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p' 1)]) (by norm_num)
        rw [abs_lt] at hb1 hb2
        linarith
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        rw [Set.disjoint_left]
        rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
        have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        have hp'0 : p' 0 ^ 2 + p' 1 ^ 2 < 1 := by simpa [Circle] using hp'
        have hx := congrArg (fun z : ℝ² => z 0) hq
        have hx : p' 0 + 1 = p 0 + 3 := hx
        have hb1 : |p 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p 1)]) (by norm_num)
        have hb2 : |p' 0| < 1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p' 1)]) (by norm_num)
        rw [abs_lt] at hb1 hb2
        linarith
      · exact absurd rfl hij
    · intro i
      fin_cases i <;> rintro q ⟨p, hp, rfl⟩
      · have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        simp only [Fin.isValue, Matrix.cons_val_zero]
        change (p + !₂[1, 1]) ∈ Domino 2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;>
          nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      · have hp0 : p 0 ^ 2 + p 1 ^ 2 < 1 := by simpa [Circle] using hp
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        change (p + !₂[3, 1]) ∈ Domino 2
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.head_cons] <;>
          nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    set f := P.embeddings 0
    set m : ℝ² := !₂[0, 0] with hm
    have hfm : f m ∈ Domino s := by
      apply P.inside 0
      refine ⟨m, ?_, rfl⟩
      simpa [Circle, hm] using (show (0:ℝ) ^ 2 + (0:ℝ) ^ 2 < 1 by norm_num)
    have hs0 : 0 < s := lt_trans hfm.2.2.1 hfm.2.2.2
    set t := (s + 2) / 4 with ht
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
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
    have hdist : ∀ x : ℝ², dist x m = t → x ∈ Circle 1 := by
      intro x hx
      have h2 : (x 0) ^ 2 + (x 1) ^ 2 = t ^ 2 := by
        have h3 := congrArg (· ^ 2) hx
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h3
        simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
        nlinarith [h3]
      simpa [Circle] using (show x 0 ^ 2 + x 1 ^ 2 < 1 by nlinarith)
    have hp_dom := P.inside 0 ⟨p, hdist p hdp, rfl⟩
    have hq_dom := P.inside 0 ⟨q, hdist q hdq, rfl⟩
    rw [hfp] at hp_dom
    rw [hfq] at hq_dom
    have hy1 : (f m) 1 + t < s := by simpa using hp_dom.2.2.2
    have hy0 : 0 < (f m) 1 - t := by simpa using hq_dom.2.2.1
    linarith

end SquarePacking
