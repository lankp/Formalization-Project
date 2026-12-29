/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectNotFibrewise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.BoundedFlatRepresentative
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.SheavesOnSpaces.Stalk.Restrict
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
public import Preliminaries.ModulesOnSites.Sheaf.GeneratedByGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import Preliminaries.CohomologyOfSheaves.RestrictPseudoCoherentPullback
public import Mathlib.Geometry.RingedSpace.OpenImmersion
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.OpensLeCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.CompositionUnconditional
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatOpcycles
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic

/-!
# Relative perfectness over a field is not perfectness on the fibres

Let `k` be a field and let `X` be a scheme of finite presentation over `k`. By Stacks 0DI1,
`AlgebraicGeometry.isPerfectRelativeTo_canonical_iff_boundedCoherent`, the `Spec k`-perfect
objects of `D(𝒪_X)` are exactly the objects of `D^b_Coh(𝒪_X)`. The base being a point, the only
fibre of `X ⟶ Spec k` is `X` itself, so the closing sentence of that example — relative
perfectness does **not** mean perfectness on the fibres — says that some bounded complex with
coherent cohomology on such an `X` is not a perfect object of `D(𝒪_X)`.

This file exhibits one. Take `X = Spec k[ε]`, the dual numbers, which is of finite presentation
over `k`, and take the sheaf associated with the residue field `k[ε]/(ε)`, placed in degree zero.
It is coherent, hence `Spec k`-perfect; and it is not perfect, because by Stacks 08EB
perfectness of `M̃` on an affine scheme is perfectness of `M` over the ring, and the residue
field of the dual numbers is not a perfect module — a perfect finite module over a Noetherian
local ring would force the ring to be regular, hence a domain, and `ε² = 0`.

## Main results

* `AlgebraicGeometry.derivedCategoryBBounded_singleFunctor_obj`: a coherent module on a scheme,
  placed in degree zero, lies in `D^b_Coh(𝒪_X)`.

## References

* [Stacks Project, Example 36.35.2 (Tag 0DI1)](https://stacks.math.columbia.edu/tag/0DI1)
* [Stacks Project, Lemma 36.10.7 (Tag 08EB)](https://stacks.math.columbia.edu/tag/08EB)
* [Stacks Project, Lemma 36.35.4 (Tag 0DI3)](https://stacks.math.columbia.edu/tag/0DI3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u

namespace AlgebraicGeometry

section SingleObject

attribute [local instance] HasDerivedCategory.standard

/-- **A coherent module placed in cohomological degree zero lies in `D^b_Coh(𝒪_X)`.** Its
cohomology is the module itself in degree zero and zero in every other degree, so it is bounded
on both sides, and the zero module is coherent. -/
public theorem derivedCategoryBBounded_singleFunctor_obj (X : Scheme.{u})
    (F : OXMod.{u, u} X.toRingedSpace) (hF : F.IsCoherent) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun M : OXMod.{u, u} X.toRingedSpace => M.IsCoherent)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) := by
  have e : ∀ i : ℤ, (DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).obj
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) ≅
      ((CochainComplex.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F).homology i :=
    fun i => (DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X.toRingedSpace) i).app _
  have hzero : ∀ i : ℤ, i ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F)) :=
    fun i hi => (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi).of_iso (e i)
  refine ⟨⟨⟨0, fun n hn => hzero n (by omega)⟩, ⟨0, fun n hn => hzero n (by omega)⟩⟩, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact ObjectProperty.prop_of_iso
      (P := fun M : OXMod.{u, u} X.toRingedSpace => M.IsCoherent)
      (e 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _).symm hF
  · exact ObjectProperty.prop_of_isZero
      (P := fun M : OXMod.{u, u} X.toRingedSpace => M.IsCoherent) (hzero n hn)

end SingleObject

end AlgebraicGeometry

end
