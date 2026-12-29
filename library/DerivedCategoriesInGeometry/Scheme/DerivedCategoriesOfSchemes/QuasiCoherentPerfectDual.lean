/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentPerfectDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.InternalHom.LocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulRegularRightAdjoint.SheafHom
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDualLeftDual
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidalModelComparison

/-!
# Left duals of perfect objects of `D_QCoh(𝒪_X)`

For a scheme `X` and a perfect object `K` of `D(𝒪_X)`, the derived dual
`K^∨ = R𝓗om(K, 𝒪_X)` is a left dual of `K` (Stacks 0FPC). This file carries that exact pairing
from the standard model of `D(𝒪_X)`, where it is constructed, to the locally small model and then
to the full monoidal subcategory `D_QCoh(𝒪_X)`, the dual having quasi-coherent cohomology sheaves.

## Main definitions

* `DCAG.Duality.exactPairingDerivedDualStandard`: the exact pairing `(K, K^∨)` at the standard
  model of `D(𝒪_X)`.
* `DCAG.Duality.perfectDual`: the dual of a perfect object of `D_QCoh(𝒪_X)`, as an object of
  `D_QCoh(𝒪_X)`.
* `DCAG.Duality.exactPairingPerfectDual`: the exact pairing `(K, K^∨)` in `D_QCoh(𝒪_X)`.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- **The left dual of a perfect object of `D(𝒪_X)` at the standard model.** For a perfect `K`,
`K^∨ = R𝓗om(K, 𝒪_X)` with the coevaluation and the evaluation of Stacks 0FPC is an exact pairing
in the monoidal structure of Stacks 0FPT on the standard model of `D(𝒪_X)`. -/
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

/-- **The derived dual of a perfect object has quasi-coherent cohomology sheaves.** For `K`
perfect in `D(𝒪_X)`, the cohomology sheaves of `K^∨ = R𝓗om(K, 𝒪_X)` are quasi-coherent: `K` is
pseudo-coherent and `𝒪_X` is in `D⁺_QCoh(𝒪_X)` (Stacks 0A6H). -/
theorem isQuasicoherent_homology_derivedDual (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (DCAG.SheafOfModules.derivedDual X.sheaf K)).IsQuasicoherent :=
  InternalHom.isQuasicoherent_homology_derivedSheafHom_of_isPseudoCoherent K
    (DerivedPushforward.derivedStructureSheaf X).obj
    (DCAG.Cohomology.TorAmplitude.isPseudoCoherent_of_isPerfect K hK)
    ⟨KoszulRegular.isBoundedBelow_singleFunctor_obj (SheafOfModules.unit X.ringCatSheaf),
      (DerivedPushforward.derivedStructureSheaf X).property⟩ i

/-- **The dual of a perfect object of `D_QCoh(𝒪_X)`**: the derived dual `K^∨ = R𝓗om(K, 𝒪_X)`,
which has quasi-coherent cohomology sheaves. -/
def perfectDual (K : quasiCoherentDerivedCategory X)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K.obj) :
    quasiCoherentDerivedCategory X :=
  ⟨DCAG.SheafOfModules.derivedDual X.sheaf K.obj,
    fun i => isQuasicoherent_homology_derivedDual K.obj hK i⟩

/-- **The left dual of a perfect object of `D_QCoh(𝒪_X)`.** For `K` perfect, the derived dual
`K^∨ = R𝓗om(K, 𝒪_X)` is a left dual of `K` in the monoidal category `D_QCoh(𝒪_X)`: the exact
pairing of Stacks 0FPC at the standard model, carried to the locally small model and reflected
along the fully faithful monoidal inclusion `D_QCoh(𝒪_X) ⥤ D(𝒪_X)`. -/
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

end
