/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativelyPerfectClosedFibre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartModel

/-!
# Pseudo-coherent objects are bounded above

A pseudo-coherent object of the derived category of modules on a quasi-compact algebraic space has
cohomology sheaves zero in all large degrees.

## Main results

* `AlgebraicGeometry.Space.exists_isLE_of_isPseudoCoherent`: a pseudo-coherent object of `D(𝒪_X)`,
  for `X` a quasi-compact algebraic space, is bounded above.

## Implementation notes

A quasi-compact algebraic space has an étale surjective chart `φ : Spec A ⟶ X`, and `φ^*E` is
`ε^*(P~)` for a bounded above complex `P` of finite free `A`-modules (Stacks 08HE, 08E7).  The
functors `P ↦ P~`, `ε^*` and `φ^*` are exact, and `φ^*` reflects zero modules.

## References

* [Stacks Project, Tags 08E7, 08HE](https://stacks.math.columbia.edu)

## Tags

pseudo-coherent, bounded above, algebraic space
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- On a quasi-compact algebraic space `X`, every pseudo-coherent object `E` of `D(𝒪_X)` is bounded
above: there is an `m` with `Hⁱ(E) = 0` for all `i > m`. -/
theorem exists_isLE_of_isPseudoCoherent {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiCompactSpace B S hS X.1) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) E) :
    ∃ m : ℤ, E.IsLE m := by
  obtain ⟨A, _, hA, g, φ, hφ, hφs⟩ := exists_specFppfOver_surjective_etale_chart B S hS X hX
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  obtain ⟨P, ⟨⟨m, hm⟩, -⟩, ⟨eP⟩⟩ :=
    exists_isBoundedAboveFiniteFree_etaleModulePullback_iso B S hS hA g φ hφ E hE
  have hP : (DerivedCategory.Q.obj P).IsLE m := inferInstance
  let F := tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
    (Iso.refl ((BigFppfOver.toScheme B S hS).obj (specFppfOver B S hS hA g))).hom
  have hF : (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P)).IsLE m :=
    DCAG.Homology.isLE_mapDerivedCategory_obj F _ m
  have hεF : ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
      (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P))).IsLE m :=
    DCAG.Homology.isLE_mapDerivedCategory_obj (representedAssociatedModule B S hS
      (specFppfOver B S hS hA g) (isAlgebraicSpace_yoneda B S hS _)) _ m
  have hφE : ((etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E).IsLE m :=
    DerivedCategory.TStructure.t.isLE_of_iso eP.symm m
  refine ⟨m, (DerivedCategory.isLE_iff E m).2 fun i hi ↦ ?_⟩
  exact isZero_of_isZero_etaleModulePullback_of_isSurjective B S hS φ hφ hφs _
    (((DerivedCategory.isLE_iff _ m).1 hφE i hi).of_iso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
        (etaleModulePullback.{u, u} B S hS φ hφ) i).app E).symm)

end AlgebraicGeometry.Space
