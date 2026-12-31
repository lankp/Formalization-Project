/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoherentModuleDegreeZero
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardAffine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectTriangulated
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SchemeCoherentDerivedHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TorDimensionCanonicalCertificate
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs

/-!
# The derived direct image of the structure sheaf of a closed subscheme

For a morphism of schemes $i \colon Z \to Y$, the object $Ri_*\mathcal{O}_Z$ of $D(Y)$.  The two
cases used are the closed immersion of a closed point ([Lan26l, Lemma 3.1], `lem:skyscraper`) and
the diagonal ([Lan26l, Lemma 5.2], `lem:global_hoch`).

## Main definitions

* `DCAG.CompleteIntersection.derivedPushforwardStructureSheafIsoSingle`: for an affine
  morphism $i$ it is the sheaf $i_*\mathcal{O}_Z$ in degree zero.

## Main results

* `derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf` (namespace
  `DCAG.CompleteIntersection`): for a closed immersion into a locally Noetherian scheme
  it lies in $D^b_{\mathrm{coh}}(Y)$.

## Implementation notes

The derived categories are the standard model.

## References

* [Lan26l], Lemmas 3.1 and 5.2
* [Stacks, Tags 0G9R, 087T]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace DCAG.CompleteIntersection

variable {Z Y : Scheme.{u}} (i : Z ⟶ Y)

/-- The object $Ri_*\mathcal{O}_Z$ is the value of $Ri_*$ at $\mathcal{O}_Z$ in degree zero. -/
theorem derivedPushforwardStructureSheaf_eq :
    derivedPushforwardStructureSheaf i = (derivedPushforwardModules i).obj
      ((DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit Z.ringCatSheaf)) :=
  rfl

/-- For an affine morphism $i$, the object $Ri_*\mathcal{O}_Z$ is the sheaf $i_*\mathcal{O}_Z$ in
degree zero ([Stacks, Tag 0G9R],
`AlgebraicGeometry.Scheme.Modules.derivedPushforwardModulesSingleIso`). -/
def derivedPushforwardStructureSheafIsoSingle [IsAffineHom i] :
    derivedPushforwardStructureSheaf i ≅ (DerivedCategory.singleFunctor Y.Modules 0).obj
      ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)) :=
  (Scheme.Modules.derivedPushforwardModulesSingleIso i _).symm

/-- For a closed immersion $i \colon Z \to Y$ into a locally Noetherian scheme, the object
$Ri_*\mathcal{O}_Z$ lies in $D^b_{\mathrm{coh}}(Y)$: it is the direct image of a coherent module
along a closed immersion ([Stacks, Tag 087T]) in degree zero. -/
theorem derivedCategoryBBounded_isCoherent_derivedPushforwardStructureSheaf
    [IsLocallyNoetherian Y] [IsClosedImmersion i] :
    DerivedCategoryB.derivedCategoryBBounded (fun M : Y.Modules ↦ M.IsCoherent)
      (derivedPushforwardStructureSheaf i) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  have := DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent Z
  have h := derivedCategoryBBounded_singleFunctor_obj Y _
    (isCoherent_pushforward_of_isClosedImmersion i (SheafOfModules.unit Z.ringCatSheaf))
  exact ⟨DerivedCategoryB.isBounded_of_iso (derivedPushforwardStructureSheafIsoSingle i).symm h.1,
    fun n ↦ isCoherent_of_modulesIso ((DerivedCategory.homologyFunctor Y.Modules n).mapIso
      (derivedPushforwardStructureSheafIsoSingle i).symm) (h.2 n)⟩

end DCAG.CompleteIntersection
