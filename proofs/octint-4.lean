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

theorem octint_4_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 4 (RegularPolygon 8 1) (TTetromino s))} (1+√(2)) := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtpos : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have htan : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
    have h1 : Real.tan (2 * (Real.pi / 8)) = 1 := by
      rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring]
      exact Real.tan_pi_div_four
    rw [Real.tan_two_mul] at h1
    have htpos : 0 < Real.tan (Real.pi / 8) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
    have ht1 : Real.tan (Real.pi / 8) < 1 := by
      have h := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (x := Real.pi / 8) (y := Real.pi / 4)
        (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      rwa [Real.tan_pi_div_four] at h
    have h2 : 2 * Real.tan (Real.pi / 8) = 1 - Real.tan (Real.pi / 8) ^ 2 := by
      rw [div_eq_iff (by nlinarith : (1:ℝ) - Real.tan (Real.pi / 8) ^ 2 ≠ 0)] at h1
      linarith [h1]
    nlinarith [sq_nonneg (Real.tan (Real.pi / 8) - (Real.sqrt 2 - 1)),
      sq_nonneg (Real.tan (Real.pi / 8) + (Real.sqrt 2 + 1)), hsqrtpos]
  have hap : (1:ℝ) / (2 * Real.tan (Real.pi / ((8:ℕ):ℝ))) = (1 + Real.sqrt 2) / 2 := by
    norm_num only [Nat.cast_ofNat]
    rw [htan]
    have hpos : (0:ℝ) < Real.sqrt 2 - 1 := by nlinarith [hsqrtpos]
    field_simp
    nlinarith [hsqrt]
  have hcoord : ∀ p : ℝ², p ∈ RegularPolygon 8 1 → |p 0| < (1 + Real.sqrt 2) / 2 ∧ |p 1| < (1 + Real.sqrt 2) / 2 := by
    intro p hp
    have hb : ∀ i : Fin 8, p 0 * Real.cos (2 * Real.pi * i / 8)
        + p 1 * Real.sin (2 * Real.pi * i / 8) < (1 + Real.sqrt 2) / 2 := by
      intro i
      have h := hp i
      rwa [hap] at h
    have h0 : p 0 < (1 + Real.sqrt 2) / 2 := by
      have h := hb 0
      simpa using h
    have h4 : -(p 0) < (1 + Real.sqrt 2) / 2 := by
      have h := hb 4
      rw [show 2 * Real.pi * (((4:Fin 8):ℕ):ℝ) / 8 = Real.pi by norm_num; ring,
        Real.cos_pi, Real.sin_pi] at h
      simpa using h
    have h2 : p 1 < (1 + Real.sqrt 2) / 2 := by
      have h := hb 2
      rw [show 2 * Real.pi * (((2:Fin 8):ℕ):ℝ) / 8 = Real.pi / 2 by norm_num; ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simpa using h
    have h6 : -(p 1) < (1 + Real.sqrt 2) / 2 := by
      have h := hb 6
      rw [show 2 * Real.pi * (((6:Fin 8):ℕ):ℝ) / 8 = Real.pi / 2 + Real.pi by norm_num; ring,
        Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two] at h
      simpa using h
    exact ⟨abs_lt.mpr ⟨by linarith, h0⟩, abs_lt.mpr ⟨by linarith, h2⟩⟩
  have hdisc : ∀ x : ℝ², x 0 ^ 2 + x 1 ^ 2 < ((1 + Real.sqrt 2) / 2) ^ 2 → x ∈ RegularPolygon 8 1 := by
    intro x hx i
    rw [hap]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * i / 8)
    nlinarith [sq_nonneg (x 0 * Real.sin (2 * Real.pi * i / 8)
        - x 1 * Real.cos (2 * Real.pi * i / 8)),
      sq_nonneg (x 0 * Real.cos (2 * Real.pi * i / 8)
        + x 1 * Real.sin (2 * Real.pi * i / 8) + (1 + Real.sqrt 2) / 2), hsqrtpos]
  constructor
  · have hdisj_c : ∀ (c d : ℝ²),
        ((1 + Real.sqrt 2) ≤ |c 0 - d 0| ∨ (1 + Real.sqrt 2) ≤ |c 1 - d 1|) →
        Disjoint ((fun p => p + c) '' RegularPolygon 8 1)
          ((fun p => p + d) '' RegularPolygon 8 1) := by
      intro c d hcd
      rw [Set.disjoint_left]
      rintro q ⟨p, hp, rfl⟩ ⟨p', hp', hq⟩
      obtain ⟨hb0, hb1⟩ := hcoord p hp
      obtain ⟨hb'0, hb'1⟩ := hcoord p' hp'
      rw [abs_lt] at hb0 hb1 hb'0 hb'1
      have hx := congrArg (fun z : ℝ² => z 0) hq
      have hy := congrArg (fun z : ℝ² => z 1) hq
      simp only [PiLp.add_apply] at hx hy
      rcases hcd with h | h <;> rcases le_abs.mp h with h | h <;>
        nlinarith [hb0.1, hb0.2, hb'0.1, hb'0.2, hb1.1, hb1.2, hb'1.1, hb'1.2]
    refine ⟨⟨![⟨Equiv.addRight !₂[-(1 + Real.sqrt 2), 0], ?_⟩,
        ⟨Equiv.addRight !₂[0, 0], ?_⟩,
        ⟨Equiv.addRight !₂[(1 + Real.sqrt 2), 0], ?_⟩,
        ⟨Equiv.addRight !₂[0, -(1 + Real.sqrt 2)], ?_⟩], ?_, ?_⟩⟩
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[-(1 + Real.sqrt 2), 0]) (y + !₂[-(1 + Real.sqrt 2), 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, 0]) (y + !₂[0, 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[(1 + Real.sqrt 2), 0]) (y + !₂[(1 + Real.sqrt 2), 0]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · apply Isometry.of_dist_eq
      intro x y
      show dist (x + !₂[0, -(1 + Real.sqrt 2)]) (y + !₂[0, -(1 + Real.sqrt 2)]) = dist x y
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inr ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · exact absurd rfl hij
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[-(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inl (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[0, 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inr ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        show Disjoint ((fun p => p + !₂[0, -(1 + Real.sqrt 2)]) '' RegularPolygon 8 1)
          ((fun p => p + !₂[(1 + Real.sqrt 2), 0]) '' RegularPolygon 8 1)
        apply hdisj_c _ _ (Or.inl ?_)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        apply le_abs.mpr
        exact Or.inr (by nlinarith [hsqrtpos])
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_zero]
        obtain ⟨hb0, hb1⟩ := hcoord p hp
        rw [abs_lt] at hb0 hb1
        change (p + !₂[-(1 + Real.sqrt 2), 0]) ∈ TTetromino (1 + Real.sqrt 2)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> nlinarith [hb0.1, hb0.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hsqrtpos]
        · exact Or.inr (by rw [abs_lt]; constructor <;>
            nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hsqrtpos])
        · nlinarith [hb1.2, hsqrtpos]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        obtain ⟨hb0, hb1⟩ := hcoord p hp
        rw [abs_lt] at hb0 hb1
        change (p + !₂[0, 0]) ∈ TTetromino (1 + Real.sqrt 2)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> nlinarith [hb0.1, hb0.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hsqrtpos]
        · exact Or.inl (by rw [abs_lt]; constructor <;>
            nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hsqrtpos])
        · nlinarith [hb1.2, hsqrtpos]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        obtain ⟨hb0, hb1⟩ := hcoord p hp
        rw [abs_lt] at hb0 hb1
        change (p + !₂[(1 + Real.sqrt 2), 0]) ∈ TTetromino (1 + Real.sqrt 2)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> nlinarith [hb0.1, hb0.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hsqrtpos]
        · exact Or.inr (by rw [abs_lt]; constructor <;>
            nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hsqrtpos])
        · nlinarith [hb1.2, hsqrtpos]
      · rintro q ⟨p, hp, rfl⟩
        simp only [Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
        obtain ⟨hb0, hb1⟩ := hcoord p hp
        rw [abs_lt] at hb0 hb1
        change (p + !₂[0, -(1 + Real.sqrt 2)]) ∈ TTetromino (1 + Real.sqrt 2)
        simp only [TTetromino, XPentomino, Set.mem_setOf_eq, PiLp.add_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · rw [abs_lt]; constructor <;> nlinarith [hb0.1, hb0.2, hsqrtpos]
        · rw [abs_lt]; constructor <;> nlinarith [hb1.1, hb1.2, hsqrtpos]
        · exact Or.inl (by rw [abs_lt]; constructor <;>
            nlinarith [hb0.1, hb0.2, hb1.1, hb1.2, hsqrtpos])
        · nlinarith [hb1.2, hsqrtpos]
  · rintro s ⟨P⟩
    by_contra hs
    rw [not_le] at hs
    have ha_pos : (0:ℝ) < (1 + Real.sqrt 2) / 2 := by nlinarith [hsqrtpos]
    have himage : ∀ (i : Fin 4) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 →
        q ∈ P.embeddings i '' RegularPolygon 8 1 := by
      intro i q hq
      refine ⟨(P.embeddings i).symm q, ?_, by simp⟩
      apply hdisc
      have hd : dist ((P.embeddings i).symm q) !₂[0, 0] < (1 + Real.sqrt 2) / 2 := by
        have h1 := (P.embeddings i).dist_eq ((P.embeddings i).symm q) !₂[0, 0]
        simp only [IsometryEquiv.apply_symm_apply] at h1
        rw [h1] at hq
        exact hq
      have h2 : ((P.embeddings i).symm q) 0 ^ 2 + ((P.embeddings i).symm q) 1 ^ 2
          = dist ((P.embeddings i).symm q) !₂[0, 0] ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        ring
      rw [h2]
      have hdnn : (0:ℝ) ≤ dist ((P.embeddings i).symm q) !₂[0, 0] := dist_nonneg
      nlinarith [mul_pos (sub_pos.mpr hd)
        (show (0:ℝ) < (1 + Real.sqrt 2) / 2 + dist ((P.embeddings i).symm q) !₂[0, 0]
          by linarith)]
    have hmem : ∀ (i : Fin 4) (q : ℝ²),
        dist q (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 →
        q ∈ TTetromino s := fun i q hq => P.inside i (himage i q hq)
    clear hdisc hcoord hap htan
    have hcenter : ∀ i : Fin 4, P.embeddings i !₂[0, 0] ∈ TTetromino s :=
      fun i => hmem i _ (by simp only [dist_self]; exact ha_pos)
    have hs0 : 0 < s := by
      have h := (hcenter 0).1.2
      have h2 := abs_nonneg ((P.embeddings 0 !₂[0, 0]) 1)
      linarith
    have htest : ∀ (i : Fin 4) (u : ℝ²) (t : ℝ), ‖u‖ = 1 → 0 ≤ t →
        t < (1 + Real.sqrt 2) / 2 →
        P.embeddings i !₂[0, 0] + t • u ∈ TTetromino s := by
      intro i u t hu ht0 ht1
      apply hmem
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht0, hu, mul_one]
      exact ht1
    have htop : ∀ i : Fin 4, (P.embeddings i !₂[0, 0]) 1
        ≤ s / 2 - (1 + Real.sqrt 2) / 2 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      set t := (max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0
        + (1 + Real.sqrt 2) / 2) / 2 with ht
      have ht1 : t < (1 + Real.sqrt 2) / 2 := by
        have h1 : max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0
            < (1 + Real.sqrt 2) / 2 := max_lt (by linarith) ha_pos
        linarith
      have ht0 : 0 ≤ t := by
        have h1 : (0:ℝ) ≤ max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 := le_max_right _ _
        linarith [ha_pos]
      have hgt : s / 2 - (P.embeddings i !₂[0, 0]) 1 < t := by
        have h1 : s / 2 - (P.embeddings i !₂[0, 0]) 1
            ≤ max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0 := le_max_left _ _
        have h2 : max (s / 2 - (P.embeddings i !₂[0, 0]) 1) 0
            < (1 + Real.sqrt 2) / 2 := max_lt (by linarith) ha_pos
        linarith
      have hq := htest i !₂[0, 1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hyq := hq.2
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_zero, smul_eq_mul, mul_one] at hyq
      linarith
    have hbot : ∀ i : Fin 4, -s / 2 ≤ (P.embeddings i !₂[0, 0]) 1 := by
      intro i
      by_contra hlt
      rw [not_le] at hlt
      set t := (s / 2 + (1 + Real.sqrt 2) / 2) / 2 with ht
      have ht1 : t < (1 + Real.sqrt 2) / 2 := by linarith only [hs, ht]
      have ht0 : 0 ≤ t := by linarith only [hs0, ha_pos, ht]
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
    have hxbound : ∀ i : Fin 4, |(P.embeddings i !₂[0, 0]) 0| < s / 2 := by
      intro i
      by_contra hge
      rw [not_lt] at hge
      set t := (s / 2 + (1 + Real.sqrt 2) / 2) / 2 with ht
      have ht1 : t < (1 + Real.sqrt 2) / 2 := by linarith only [hs, ht]
      have ht0 : 0 ≤ t := by linarith only [hs0, ha_pos, ht]
      have hq1 := htest i !₂[0, 1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hq2 := htest i !₂[0, -1] t (by
        simp [EuclideanSpace.norm_eq]) ht0 ht1
      have hor1 := hq1.1.2.2
      have hor2 := hq2.1.2.2
      simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero] at hor1 hor2
      rcases hor1 with h | h
      · exact absurd h (not_lt.mpr hge)
      · rcases hor2 with h2 | h2
        · exact absurd h2 (not_lt.mpr hge)
        · rw [abs_lt] at h h2
          linarith
    clear htest hcenter hmem
    have hpair : ∀ i j : Fin 4, i ≠ j →
        (1 + Real.sqrt 2) ^ 2
          ≤ ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
      intro i j hij
      have hdist2 : 1 + Real.sqrt 2
          ≤ dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) := by
        by_contra hlt
        rw [not_le] at hlt
        set m := (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0]) with hm
        have hdm0 : dist m (P.embeddings i !₂[0, 0]) < (1 + Real.sqrt 2) / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings i !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings j !₂[0, 0] - P.embeddings i !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm, dist_comm]
          linarith
        have hdm1 : dist m (P.embeddings j !₂[0, 0]) < (1 + Real.sqrt 2) / 2 := by
          rw [hm, dist_eq_norm]
          have h1 : (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] + P.embeddings j !₂[0, 0])
              - P.embeddings j !₂[0, 0]
              = (2:ℝ)⁻¹ • (P.embeddings i !₂[0, 0] - P.embeddings j !₂[0, 0]) := by
            module
          rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹),
            ← dist_eq_norm]
          linarith
        have hdij : Disjoint (P.embeddings i '' RegularPolygon 8 1)
            (P.embeddings j '' RegularPolygon 8 1) := P.disjoint hij
        have hmi : m ∈ P.embeddings i '' RegularPolygon 8 1 := himage i m hdm0
        have hmj : m ∈ P.embeddings j '' RegularPolygon 8 1 := himage j m hdm1
        exact Set.disjoint_left.mp hdij hmi hmj
      have h1 : dist (P.embeddings i !₂[0, 0]) (P.embeddings j !₂[0, 0]) ^ 2
          = ((P.embeddings i !₂[0, 0]) 0 - (P.embeddings j !₂[0, 0]) 0) ^ 2
          + ((P.embeddings i !₂[0, 0]) 1 - (P.embeddings j !₂[0, 0]) 1) ^ 2 := by
        simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
      have h2 := pow_le_pow_left₀ (by nlinarith [hsqrtpos] : (0:ℝ) ≤ 1 + Real.sqrt 2)
        hdist2 2
      rw [h1] at h2
      exact h2
    have hxsq : ∀ i : Fin 4, (P.embeddings i !₂[0, 0]) 0 ^ 2 ≤ s ^ 2 / 4 := by
      intro i
      have h1 : |(P.embeddings i !₂[0, 0]) 0| ^ 2 ≤ (s / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hxbound i).le 2
      rw [sq_abs] at h1
      linarith
    have hysq : ∀ i : Fin 4, ((P.embeddings i !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2
        ≤ (s - (1 + Real.sqrt 2) / 2) ^ 2 / 4 := by
      intro i
      have htopi := htop i
      have hboti := hbot i
      have habs : |(P.embeddings i !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4|
          ≤ (s - (1 + Real.sqrt 2) / 2) / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have h1 : |(P.embeddings i !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4| ^ 2
          ≤ ((s - (1 + Real.sqrt 2) / 2) / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at h1
      linarith
    have hs_sq : s ^ 2 < (1 + Real.sqrt 2) ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hs)
        (show (0:ℝ) < 1 + Real.sqrt 2 + s by linarith [hsqrtpos, hs0])]
    have hs1_sq : (s - (1 + Real.sqrt 2) / 2) ^ 2 < ((1 + Real.sqrt 2) / 2) ^ 2 := by
      have h1 : (1 + Real.sqrt 2) / 2 ≤ s := by
        have htop0 := htop 0
        have hbot0 := hbot 0
        linarith
      nlinarith [mul_pos (sub_pos.mpr hs) (show (0:ℝ) < s by linarith)]
    have hp01 := hpair 0 1 (by decide)
    have hp02 := hpair 0 2 (by decide)
    have hp03 := hpair 0 3 (by decide)
    have hp12 := hpair 1 2 (by decide)
    have hp13 := hpair 1 3 (by decide)
    have hp23 := hpair 2 3 (by decide)
    have hid : (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 2 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 2 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        = 4 * (((P.embeddings 0 !₂[0, 0]) 0 ^ 2
            + ((P.embeddings 0 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
          + ((P.embeddings 1 !₂[0, 0]) 0 ^ 2
            + ((P.embeddings 1 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
          + ((P.embeddings 2 !₂[0, 0]) 0 ^ 2
            + ((P.embeddings 2 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
          + ((P.embeddings 3 !₂[0, 0]) 0 ^ 2
            + ((P.embeddings 3 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2))
          - (((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
            + (P.embeddings 2 !₂[0, 0]) 0 + (P.embeddings 3 !₂[0, 0]) 0) ^ 2
            + (((P.embeddings 0 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
            + ((P.embeddings 1 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
            + ((P.embeddings 2 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
            + ((P.embeddings 3 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)) ^ 2) := by ring
    have hsum : ((P.embeddings 0 !₂[0, 0]) 0 ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
        + ((P.embeddings 1 !₂[0, 0]) 0 ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
        + ((P.embeddings 2 !₂[0, 0]) 0 ^ 2
          + ((P.embeddings 2 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
        + ((P.embeddings 3 !₂[0, 0]) 0 ^ 2
          + ((P.embeddings 3 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4) ^ 2)
        ≤ s ^ 2 + (s - (1 + Real.sqrt 2) / 2) ^ 2 := by
      have hx0 := hxsq 0
      have hx1 := hxsq 1
      have hx2 := hxsq 2
      have hx3 := hxsq 3
      have hy0 := hysq 0
      have hy1 := hysq 1
      have hy2 := hysq 2
      have hy3 := hysq 3
      linarith
    have hbound : (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 1 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 1 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 0 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 0 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 2 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 2 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 1 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 1 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        + (((P.embeddings 2 !₂[0, 0]) 0 - (P.embeddings 3 !₂[0, 0]) 0) ^ 2
          + ((P.embeddings 2 !₂[0, 0]) 1 - (P.embeddings 3 !₂[0, 0]) 1) ^ 2)
        ≤ 4 * (s ^ 2 + (s - (1 + Real.sqrt 2) / 2) ^ 2) := by
      linarith [hid, hsum,
        sq_nonneg ((P.embeddings 0 !₂[0, 0]) 0 + (P.embeddings 1 !₂[0, 0]) 0
          + (P.embeddings 2 !₂[0, 0]) 0 + (P.embeddings 3 !₂[0, 0]) 0),
        sq_nonneg (((P.embeddings 0 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
          + ((P.embeddings 1 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
          + ((P.embeddings 2 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4)
          + ((P.embeddings 3 !₂[0, 0]) 1 + (1 + Real.sqrt 2) / 4))]
    have hV : (0:ℝ) < (1 + Real.sqrt 2) ^ 2 := by positivity
    linarith [hp01, hp02, hp03, hp12, hp13, hp23, hbound, hs_sq, hs1_sq, hV]

end SquarePacking
