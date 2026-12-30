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
public import Mathlib.Tactic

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

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- A quarter circle, the part of a circle around the origin where both coordinates are positive,
without its border. -/
def QuarterCircle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p ∈ Circle r ∧ 0 < p 0 ∧ 0 < p 1}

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

theorem quacirinsqu_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (QuarterCircle 1) (Square s))} 1 := by
  constructor
  · refine ⟨⟨fun _ => IsometryEquiv.refl _, ?_, ?_⟩⟩
    · intro i j h; exact absurd (Subsingleton.elim i j) h
    · rintro i q ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      have h0 : p 0 ^ 2 + p 1 ^ 2 < 1 := h0
      refine ⟨h1, by nlinarith [sq_nonneg (p 1)], h2, by nlinarith [sq_nonneg (p 0)]⟩
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    set f := P.embeddings 0
    have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → 0 < x → 0 < y →
        f !₂[x, y] ∈ Square s := by
      intro x y hxy hx hy
      apply P.inside 0
      refine ⟨!₂[x, y], ⟨?_, hx, hy⟩, rfl⟩
      show (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 + (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 < 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NNReal.coe_one, one_pow]
      exact hxy
    have hs0 : 0 < s := by
      have h := key (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num)
      exact lt_trans h.1 h.2.1
    set e := (1 - s) / 4 with he
    obtain ⟨a1, a2, a3, a4⟩ := key (1 - e) e (by nlinarith) (by linarith) (by linarith)
    obtain ⟨b1, b2, b3, b4⟩ := key e (1 - e) (by nlinarith) (by linarith) (by linarith)
    have hd := f.dist_eq !₂[1 - e, e] !₂[e, 1 - e]
    have h2 := congrArg (· ^ 2) hd
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h2
    simp at h2
    have hx := sq_lt_sq' (a := f !₂[1 - e, e] 0 - f !₂[e, 1 - e] 0) (b := s) (by linarith) (by linarith)
    have hy := sq_lt_sq' (a := f !₂[1 - e, e] 1 - f !₂[e, 1 - e] 1) (b := s) (by linarith) (by linarith)
    nlinarith

end SquarePacking
