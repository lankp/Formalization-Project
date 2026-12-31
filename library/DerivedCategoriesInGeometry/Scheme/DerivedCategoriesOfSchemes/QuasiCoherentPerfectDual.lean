/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentPerfectDual.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.InternalHom.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint.SheafHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSitePerfectnessFromTheSpace
public import Preliminaries.CohomologyOnSites.DerivedLocality.InvertibilityOnACovering
public import Preliminaries.CohomologyOnSites.InternalHom.StrictlyPerfectInduction
public import Preliminaries.CohomologyOnSites.Perfect.StructureSheafPerfect
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidalModelComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# Left duals of perfect objects of `D_QCoh(𝒪_X)`

For a scheme `X` and a perfect object `K` of `D(𝒪_X)`, the derived dual `K^∨ = R𝓗om(K, 𝒪_X)` is a
left dual of `K` ([Stacks, Tag 0FPC]). As `K^∨` has quasi-coherent cohomology sheaves, this gives
left duals in the full monoidal subcategory `D_QCoh(𝒪_X)`.

## Main definitions

* `DCAG.Duality.exactPairingDerivedDualStandard`: the exact pairing `(K, K^∨)` at the standard
  model of `D(𝒪_X)`.
* `DCAG.Duality.perfectDual`: the dual of a perfect object of `D_QCoh(𝒪_X)`, as an object of
  `D_QCoh(𝒪_X)`.
* `DCAG.Duality.exactPairingPerfectDual`: the exact pairing `(K, K^∨)` in `D_QCoh(𝒪_X)`.

## References

* [Stacks Project, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
* [Stacks Project, Tag 0FPC](https://stacks.math.columbia.edu/tag/0FPC)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- For a perfect object `K` of `D(𝒪_X)`, the derived dual `K^∨ = R𝓗om(K, 𝒪_X)` with the
coevaluation `𝒪_X ⟶ K ⊗ᴸ K^∨` and the evaluation `K^∨ ⊗ᴸ K ⟶ 𝒪_X` is a left dual of `K` ([Stacks,
Tag 0FPC]). -/
@[instance_reducible]
def exactPairingDerivedDualStandard
    (K : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (hK : @DCAG.Cohomology.PerfectComplexes.IsPerfect X.toRingedSpace
      (HasDerivedCategory.standard _) K) :
    letI := Scheme.Modules.standardDerivedMonoidal X
    ExactPairing K (DCAG.SheafOfModules.derivedDual X.sheaf K) :=
  DCAG.SheafOfModules.exactPairingDerivedDual X.sheaf K
    (DCAG.Cohomology.PerfectComplexes.isPerfect_ringedSite_of_isPerfect X.toRingedSpace K hK)

end Standard

/-- The derived dual of a perfect object has quasi-coherent cohomology sheaves. For `K` perfect in
`D(𝒪_X)`, the cohomology sheaves of `K^∨ = R𝓗om(K, 𝒪_X)` are quasi-coherent: `K` is pseudo-coherent
and `𝒪_X` is in `D⁺_QCoh(𝒪_X)` [Stacks, Tag 0A6H]. -/
theorem isQuasicoherent_homology_derivedDual (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (DCAG.SheafOfModules.derivedDual X.sheaf K)).IsQuasicoherent :=
  InternalHom.isQuasicoherent_homology_derivedSheafHom_of_isPseudoCoherent K
    (DerivedPushforward.derivedStructureSheaf X).obj
    (DCAG.Cohomology.TorAmplitude.isPseudoCoherent_of_isPerfect K hK)
    ⟨KoszulRegular.isBoundedBelow_singleFunctor_obj (SheafOfModules.unit X.ringCatSheaf),
      (DerivedPushforward.derivedStructureSheaf X).property⟩ i

/-- The dual of a perfect object of `D_QCoh(𝒪_X)`: the derived dual `K^∨ = R𝓗om(K, 𝒪_X)`, which has
quasi-coherent cohomology sheaves. -/
def perfectDual (K : quasiCoherentDerivedCategory X)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    quasiCoherentDerivedCategory X :=
  ⟨DCAG.SheafOfModules.derivedDual X.sheaf K.obj,
    fun i ↦ isQuasicoherent_homology_derivedDual K.obj hK i⟩

/-- For a perfect object `K` of `D_QCoh(𝒪_X)`, the derived dual `K^∨ = R𝓗om(K, 𝒪_X)` is a left dual
of `K` in the monoidal category `D_QCoh(𝒪_X)`. -/
@[instance_reducible]
def exactPairingPerfectDual (K : quasiCoherentDerivedCategory X)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    ExactPairing K (perfectDual K hK) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI : ExactPairing ((ObjectProperty.ι _).obj K) ((ObjectProperty.ι _).obj (perfectDual K hK)) :=
    Scheme.Modules.exactPairingOfStandard X K.obj _
      (exactPairingDerivedDualStandard K.obj
        ((AlgebraicGeometry.PerfectApproximation.isPerfect_standard_iff K.obj).2 hK))
  ExactPairing.ofFullyFaithful (ObjectProperty.ι _) K (perfectDual K hK)

end DCAG.Duality
