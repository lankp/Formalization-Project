/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/RightDerivedCoEdgeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedCoEdge

/-!
# The morphism `R⁰(Q ∘ P) ⟶ Q ∘ R⁰P` is an isomorphism

Let `P : A ⥤ B` be an additive functor that preserves injective objects and `Q : B ⥤ D` a left exact
additive functor. The morphism `DCAG.Cohomology.RightDerivedCoEdge.secondEdge` from `Rⁿ(Q ∘ P)` to
`Q ∘ RⁿP` is the edge morphism of the Grothendieck spectral sequence.

## Main results

* `DCAG.Cohomology.RightDerivedCoEdge.isIso_homologyToMapHomology_zero`: the map `H⁰(Q C) ⟶ Q(H⁰ C)`
  is an isomorphism for every complex `C` in degrees `≥ 0`.
* `DCAG.Cohomology.RightDerivedCoEdge.isIso_secondEdge_app_zero`,
  `DCAG.Cohomology.RightDerivedCoEdge.isIso_secondEdge_zero`: the edge morphism is an isomorphism in
  degree `0`.

## References

* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
* [Stacks Project, Tag 01F2](https://stacks.math.columbia.edu/tag/01F2)
* [Stacks Project, Tag 0EZA](https://stacks.math.columbia.edu/tag/0EZA)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace DCAG.Cohomology.RightDerivedCoEdge

variable {A : Type u₁} [Category.{v₁} A] [Abelian A]
  {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {D : Type u₃} [Category.{v₃} D] [Abelian D]

section Homology

variable (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]

/-- The map `H⁰(Q C) ⟶ Q(H⁰ C)` of a left exact functor `Q` is an isomorphism for every complex `C`
in degrees `≥ 0`. -/
instance isIso_homologyToMapHomology_zero (C : CochainComplex B ℕ) :
    IsIso (homologyToMapHomology Q C 0) := by
  have key : inv (((Q.mapHomologicalComplex (ComplexShape.up ℕ)).obj C).homologyπ 0) ≫
      (mapCyclesIso Q C 0).inv ≫ Q.map (C.homologyπ 0) = homologyToMapHomology Q C 0 := by
    rw [← homologyπ_comp_homologyToMapHomology Q C 0, IsIso.inv_hom_id_assoc]
  rw [← key]
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' inferInstance inferInstance)

/-- The map `isIso_homologyToMapHomology_zero`, for the homology functors. -/
instance isIso_homologyFunctorToMapHomology_zero (C : CochainComplex B ℕ) :
    IsIso (homologyFunctorToMapHomology Q C 0) :=
  inferInstanceAs (IsIso (homologyToMapHomology Q C 0))

end Homology

section CoEdge

variable [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (P : A ⥤ B) [P.Additive] [P.PreservesInjectiveObjects]
  (Q : B ⥤ D) [Q.Additive] [PreservesFiniteLimits Q]

/-- The edge morphism `R⁰(Q ∘ P)(X) ⟶ Q(R⁰P(X))` is an isomorphism. -/
instance isIso_secondEdge_app_zero (X : A) : IsIso ((secondEdge P Q 0).app X) := by
  have h₁ : IsIso (homologyFunctorToMapHomology Q
      ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (injectiveResolution X).cocomplex) 0) := inferInstance
  have h₂ : IsIso (Q.map ((injectiveResolution X).isoRightDerivedObj P 0).inv) := inferInstance
  have h₃ : IsIso ((RightDerivedEdge.isoRightDerivedObjComp P Q
      (injectiveResolution X) 0).hom) := inferInstance
  change IsIso (secondEdgeApp P Q 0 X)
  rw [secondEdgeApp]
  exact IsIso.comp_isIso' h₃ (IsIso.comp_isIso' h₁ h₂)

/-- The edge morphism `R⁰(Q ∘ P) ⟶ Q ∘ R⁰P` is an isomorphism. -/
instance isIso_secondEdge_zero : IsIso (secondEdge P Q 0) :=
  NatIso.isIso_of_isIso_app _

end CoEdge

end DCAG.Cohomology.RightDerivedCoEdge

end
