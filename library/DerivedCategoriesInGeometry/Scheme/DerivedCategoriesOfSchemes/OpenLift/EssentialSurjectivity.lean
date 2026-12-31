/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/EssentialSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardQuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCohomologicalDimension
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.RestrictPushforward
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.DerivedBounds
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals

/-!
# Objects with quasi-coherent cohomology extend from a quasi-compact open

## Main results

* `AlgebraicGeometry.exists_quasicoherentDerived_lift`: for a quasi-compact open immersion
  `j : U ⟶ X` every object of `D_QCoh(𝒪_U)` is the restriction of an object of `D_QCoh(𝒪_X)`.

## References

* [Stacks, Tag 08ED](https://stacks.math.columbia.edu/tag/08ED)
* [Stacks, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback derivedPushforward
  derivedPushforwardUnit)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

section

variable {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

/-- The derived direct image `Rj_* E` as an object of `D_QCoh(𝒪_X)`. -/
private def pushforwardLift (E : QuasicoherentDerivedCategory U) :
    QuasicoherentDerivedCategory X :=
  ⟨(derivedPushforward j.toLRSHom.toShHom).obj E.obj,
    isQuasicoherent_derivedPushforward j E⟩

/-- For a quasi-compact open immersion `j : U ⟶ X` every object of `D_QCoh(𝒪_U)` is isomorphic to
`Lj^* F` for an object `F` of `D_QCoh(𝒪_X)`. -/
@[stacks 08ED "unbounded derived category"]
theorem exists_quasicoherentDerived_lift (E : QuasicoherentDerivedCategory U) :
    ∃ F : QuasicoherentDerivedCategory X,
      Nonempty ((derivedPullback j.toLRSHom.toShHom).obj F.obj ≅ E.obj) :=
  ⟨pushforwardLift j E, ⟨openDerivedPushforwardRestrictionIso j E.obj⟩⟩

end

end AlgebraicGeometry
