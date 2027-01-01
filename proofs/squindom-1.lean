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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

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

theorem squindom_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (Square 1) (Domino s))} 1 := by
  constructor
  · refine ⟨⟨fun _ => IsometryEquiv.refl _, ?_, ?_⟩⟩
    · intro i j h; exact absurd (Subsingleton.elim i j) h
    · rintro i q ⟨p, ⟨h0, h1, h2, h3⟩, rfl⟩
      change p ∈ Domino 1
      refine ⟨by simpa using h0, by simpa using (show p 0 < 2 by linarith),
        by simpa using h2, by simpa using h3⟩
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    set f := P.embeddings 0
    set m : ℝ² := !₂[1 / 2, 1 / 2] with hm
    have hfm : f m ∈ Domino s :=
      P.inside 0 ⟨m, ⟨by norm_num [hm], by norm_num [hm], by norm_num [hm], by norm_num [hm]⟩, rfl⟩
    have hs0 : 0 < s := lt_trans hfm.2.2.1 hfm.2.2.2
    set t := (1 + s) / 4 with ht
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 / 2 := by linarith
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
    have hdist : ∀ x : ℝ², dist x m = t → x ∈ Square 1 := by
      intro x hx
      have h2 : (x 0 - 1 / 2) ^ 2 + (x 1 - 1 / 2) ^ 2 = t ^ 2 := by
        have h3 := congrArg (· ^ 2) hx
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h3
        simp only [hm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h3
        nlinarith [h3]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 0 - 1 / 2), sq_nonneg (x 1 - 1 / 2)]
    have hp_dom := P.inside 0 ⟨p, hdist p hdp, rfl⟩
    have hq_dom := P.inside 0 ⟨q, hdist q hdq, rfl⟩
    rw [hfp] at hp_dom
    rw [hfq] at hq_dom
    have hy1 : (f m) 1 + t < s := by simpa using hp_dom.2.2.2
    have hy0 : 0 < (f m) 1 - t := by simpa using hq_dom.2.2.1
    linarith

end SquarePacking
