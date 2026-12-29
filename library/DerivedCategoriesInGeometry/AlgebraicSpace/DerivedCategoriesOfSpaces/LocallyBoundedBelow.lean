/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LocallyBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules

/-!
# Locally bounded below objects of `D(𝒪_X)` for an algebraic space

An object `E` of `D(𝒪_X)` on an algebraic space `X` is *locally bounded below* when every point
of `|X|` lies in the image of an étale chart `V` of `X` over which the cohomology sheaves `H^i(E)`
vanish for all `i` below some bound. This is the condition of Stacks 0GFK (2), the étale-local
form of the condition of the same name on a ringed space. On a quasi-compact algebraic space
finitely many such charts suffice, so a locally bounded below object is bounded below.

## Main results

* `AlgebraicGeometry.Space.isZero_homology_iff_representedAffineDerivedSections`: on an affine
  represented algebraic space the cohomology sheaves of `E ∈ D_QCoh` vanish in a degree exactly
  when the cohomology of `RΓ(E)` does.

## References

* [Stacks Project, Tag 0GFK](https://stacks.math.columbia.edu/tag/0GFK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Affine

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- On an affine represented algebraic space, the `i`-th cohomology sheaf of `E ∈ D_QCoh` vanishes
exactly when the `i`-th cohomology module of `RΓ(E)` does: `E` is the associated object of
`RΓ(E)`, and the associated-module functor is exact and reflects zero objects. -/
theorem isZero_homology_iff_representedAffineDerivedSections
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS (schemeSpace U) E) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj E) ↔
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((representedAffineDerivedSections B S hS U).obj E)) := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  let c : (representedAffineDerivedAssociated B S hS U).obj
      ((representedAffineDerivedSections B S hS U).obj E) ≅ E :=
    asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)
  refine (Iso.isZero_iff ((DerivedCategory.homologyFunctor _ i).mapIso c.symm ≪≫
    ((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso i).app _)).trans ?_
  exact isZero_representedAffineAssociated_obj_iff B S hS U _

end Affine

end AlgebraicGeometry.Space

end
