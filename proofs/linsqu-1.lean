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

/-- An L-tromino, the square of side `2 * side` minus one of its four quarters,
without its border: three squares of side `side`. -/
def LTromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < 2 * side ∧ (p 0 < side ∨ p 1 < side)}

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

theorem linsqu_1_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 1 (LTromino 1) (Square s))} 2 := by
  constructor
  · refine ⟨⟨fun _ => IsometryEquiv.refl _, ?_, ?_⟩⟩
    · intro i j h; exact absurd (Subsingleton.elim i j) h
    · rintro i q ⟨p, ⟨h0, h1, h2, h3, -⟩, rfl⟩
      show 0 < p 0 ∧ p 0 < 2 ∧ 0 < p 1 ∧ p 1 < 2
      exact ⟨h0, by linarith, h2, by linarith⟩
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    set f := P.embeddings 0
    have key : ∀ x y : ℝ, 0 < x → x < 2 → 0 < y → y < 2 → (x < 1 ∨ y < 1) →
        f !₂[x, y] ∈ Square s := by
      intro x y hx hx2 hy hy2 hxy
      apply P.inside 0
      refine ⟨!₂[x, y], ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;> first | linarith | exact hxy
    have hs0 : 0 < s := by
      have h := key (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact lt_trans h.1 h.2.1
    set e := (2 - s) / 4 with he
    obtain ⟨a1, a2, a3, a4⟩ := key e (2 - e) (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
    obtain ⟨b1, b2, b3, b4⟩ := key (2 - e) e (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith))
    have hd := f.dist_eq !₂[e, 2 - e] !₂[2 - e, e]
    have h2 := congrArg (· ^ 2) hd
    simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] at h2
    simp at h2
    have hx := sq_lt_sq' (a := f !₂[e, 2 - e] 0 - f !₂[2 - e, e] 0) (b := s) (by linarith) (by linarith)
    have hy := sq_lt_sq' (a := f !₂[e, 2 - e] 1 - f !₂[2 - e, e] 1) (b := s) (by linarith) (by linarith)
    nlinarith

end SquarePacking
