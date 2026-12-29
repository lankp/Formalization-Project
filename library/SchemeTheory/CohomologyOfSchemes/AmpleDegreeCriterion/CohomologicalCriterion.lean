/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/CohomologicalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ModuleGlobalSections
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.TFAE
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.QuasicoherentIdeal
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomological criterion for ampleness

[Stacks, Tag 0B5U] says: let `R` be a Noetherian ring, let `f : X ⟶ Spec R` be proper and let
`𝓛` be an invertible `𝒪_X`-module. Then the following are equivalent.

1. `𝓛` is ample.
2. For every coherent `𝒪_X`-module `ℱ` there is an `n₀ ≥ 0` with
   `Hᵖ(X, ℱ ⊗ 𝓛^{⊗ n}) = 0` for all `n ≥ n₀` and all `p > 0`.
3. For every quasi-coherent sheaf of ideals `ℐ ⊆ 𝒪_X` there is an `n ≥ 1` with
   `H¹(X, ℐ ⊗ 𝓛^{⊗ n}) = 0`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.HasEventualTwistCohomologyVanishing`: condition (2).

## Main results

* `AlgebraicGeometry.Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple`: **the
  implication (1) ⟹ (2)**, at the tag's own hypotheses.

## How each implication is proved

The source proves (1) ⟹ (2) by citing clause (4) of [Stacks, Tag 0B5T], (2) ⟹ (3) as trivial,
and (3) ⟹ (1) by citing [Stacks, Tag 0B5P]. Here:

* **(1) ⟹ (2) is clause (4) of [Stacks, Tag 0B5T]**, proved at the tag's own hypotheses as
  `DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist` in
  `../ProperAmpleCohomology/Basic.lean`. All this file adds is the passage between the two
  spellings of the tensor powers and of cohomology described below.
* **(2) ⟹ (3) is proved**, and with none of the tag's hypotheses beyond local Noetherianness of
  `X`, which is what makes a quasi-coherent subsheaf of `𝒪_X` coherent ([Stacks, Tag 01Y1],
  `DCAG.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono`, the structure sheaf being
  coherent by `DCAG.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit`). Condition (2) is
  then applied at `p = 1` and at an exponent at least `max n₀ 1`.
* **(3) ⟹ (1) is proved**, and with none of the tag's hypotheses beyond quasi-compactness of
  `X`: it is [Stacks, Tag 0B5P], proved as
  `AlgebraicGeometry.Scheme.Modules.isAmple_of_forall_isZero_h1_quasicoherentIdeal`.

## Implementation notes

**Two spellings of the tensor powers meet here, and two of cohomology.** Conditions (2) and (3)
are stated over `DCAG.SheafOfModules.Invertible.tensorPower`, the family
`AlgebraicGeometry.Scheme.Modules.IsAmple` and [Stacks, Tag 0B5P] are stated over, and with the
module-valued global sections functor `AlgebraicGeometry.moduleGlobalSections`; clause
(4) of [Stacks, Tag 0B5T] is stated over `DCAG.Ample.tensorPowModule` and
`DCAG.Ample.IsAmple`, and with the group-valued `Hgroup`. Three existing comparisons close the
gap, and each is used once: `DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso` for the
powers, `DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple` for the ampleness predicates, and
`DCAG.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup` for the cohomology;
the first and the last are collected in
`isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup`. The two spellings of the tensor
product itself — `DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf X.toRingedSpace` and
`DCAG.RelativeVeryAmple.tensorModules X` — are the same term, so nothing transports them.

## References

* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Invertible (tensorPower)
-- (open removed: its only name was the merged moduleGlobalSections)
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- **Condition (2) of [Stacks, Tag 0B5U].** For every coherent `𝒪_X`-module `ℱ` there is an
exponent `n₀` beyond which all the higher cohomology of `ℱ ⊗ 𝓛^{⊗ n}` vanishes. -/
public def HasEventualTwistCohomologyVanishing : Prop :=
  ∀ F : X.Modules, F.IsCoherent → ∃ n₀ : ℕ, ∀ n p : ℕ, n₀ ≤ n → 0 < p →
    IsZero (((moduleGlobalSections X).rightDerived p).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj
        ((tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ))))))

/-- **A vanishing twist, carried into the spelling conditions (2) and (3) are stated at.**
Vanishing of the group-valued `H ᵖ(X, ℱ ⊗ 𝓛^{⊗ n})` taken over `DCAG.Ample.tensorPowModule`
gives vanishing of the module-valued one taken over
`DCAG.SheafOfModules.Invertible.tensorPower`. -/
theorem isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup (F : X.Modules) (n : ℤ)
    (p : ℕ) (h : IsZero (Hgroup X.ringCatSheaf ⊤ p
      (DCAG.RelativeVeryAmple.tensorModules X F (DCAG.Ample.tensorPowModule X L n)))) :
    IsZero (((moduleGlobalSections X).rightDerived p).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (F)).obj
        ((tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L n))))) :=
  (DCAG.Cohomology.Affine.isZero_rightDerived_evaluation_of_isZero_Hgroup
      X.ringCatSheaf ⊤ p _ h).of_iso
    (((moduleGlobalSections X).rightDerived p).mapIso
      (DCAG.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl F)
        (DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso X L n)))

/-- **The implication (1) ⟹ (2) of [Stacks, Tag 0B5U]**, at the tag's own hypotheses: `R`
Noetherian, `f : X ⟶ Spec R` proper, `𝓛` ample.

This is clause (4) of [Stacks, Tag 0B5T],
`DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist`,
read through the two comparisons of the implementation notes: ampleness is carried across by
`DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple` and the conclusion by
`isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup`. -/
@[stacks 0B5U "the implication (1) ⟹ (2)"]
public theorem hasEventualTwistCohomologyVanishing_of_isAmple {R : Type u} [CommRing R]
    [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (hL : IsAmple X L) :
    HasEventualTwistCohomologyVanishing L := by
  intro F hF
  obtain ⟨n₀, hn₀⟩ :=
    DCAG.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist f F L
      (DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple X L hL)
  exact ⟨n₀, fun n p hn hp =>
    isZero_rightDerived_moduleGlobalSections_of_isZero_Hgroup L F (n : ℤ) p (hn₀ n p hn hp)⟩

end AlgebraicGeometry.Scheme.Modules

end
