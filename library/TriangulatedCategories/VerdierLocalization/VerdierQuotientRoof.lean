/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.Tags.Attribute

/-!
# Roofs in a Verdier quotient

Let `A` be a triangulated subcategory of a triangulated category `C`, with quotient functor
`q : C ⥤ C/A`.  A roof from `X` to `Y` is a pair of morphisms `s : X' ⟶ X` and `f : X' ⟶ Y` such
that the cone of `s` lies in `A`: Mathlib's `A.trW.RightFraction X Y`.  It represents the morphism
`q(s)⁻¹ ≫ q(f)` of the quotient, Mathlib's `CategoryTheory.MorphismProperty.RightFraction.map`.

## Main results

* `CategoryTheory.ObjectProperty.rightFraction_map_eq_iff`: the morphism that a roof represents.
* `CategoryTheory.ObjectProperty.exists_rightFraction_map_eq`: every morphism of the quotient is
  represented by a roof.

## References

* [Lan26m] P. Lank, Definition 3.1.

## Tags

triangulated category, Verdier quotient, roof, calculus of fractions
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (A : ObjectProperty C) (q : C ⥤ D)
  [q.IsLocalization A.trW] {X Y : C}

/-- **Definition 3.1** (`def:triangulated-roof`): a morphism `ψ` of the Verdier quotient by `A` is
represented by the roof `φ = (X ⟵s⟵ X' ⟶f⟶ Y)`, whose leg `s` has its cone in `A`, if it is the
morphism `q(s)⁻¹ ≫ q(f)`; that is, if `q(s) ≫ ψ = q(f)`.

Source statement: "Let $\mathcal{D}$ be a triangulated category and $\mathcal{K} \subseteq
\mathcal{D}$ a triangulated subcategory. Suppose $s\colon b^\prime \to b$ and $g\colon b^\prime \to
d$ are morphisms of $\mathcal{D}$ such that the cone of $s$ lies in $\mathcal{K}$. The morphism $g
\circ s^{-1}$ of the Verdier quotient $\mathcal{D}/\mathcal{K}$ is said to be \textbf{represented by
the roof} $b \xleftarrow{s} b^\prime \xrightarrow{g} d$."
Roofs are Mathlib's `A.trW.RightFraction X Y`, and the morphism represented by `φ` is Mathlib's
`φ.map q _`. -/
@[paper Lan26m "def:triangulated-roof"]
theorem rightFraction_map_eq_iff (φ : A.trW.RightFraction X Y) (ψ : q.obj X ⟶ q.obj Y) :
    φ.map q (Localization.inverts q A.trW) = ψ ↔ q.map φ.s ≫ ψ = q.map φ.f := by
  have := Localization.inverts q A.trW _ φ.hs
  rw [← cancel_epi (q.map φ.s), MorphismProperty.RightFraction.map_s_comp_map]
  exact eq_comm

/-- Every morphism of the Verdier quotient by a triangulated subcategory is represented by a roof
(Mathlib's `CategoryTheory.Localization.exists_rightFraction`). -/
theorem exists_rightFraction_map_eq [IsTriangulated C] [A.IsTriangulated]
    (ψ : q.obj X ⟶ q.obj Y) :
    ∃ φ : A.trW.RightFraction X Y, φ.map q (Localization.inverts q A.trW) = ψ := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction q A.trW ψ
  exact ⟨φ, hφ.symm⟩

end CategoryTheory.ObjectProperty
