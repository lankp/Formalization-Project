/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/IdealSheafFiniteTypeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Finite sections on affine opens, and the finite type of a sheaf of ideals

Two notions of "finite type" for a sheaf of ideals on a scheme `X` are in use:

* `AlgebraicGeometry.Scheme.IdealSheafData.IsFiniteType`, finite generation of the ideal
  `I.ideal V` for every affine open `V`;
* `SheafOfModules.IsFiniteType` of `DCAG.AlgebraicGeometry.IdealPowerColimit.idealPow I n`,
  the sheaf-of-modules condition, which is the one
  `DCAG.AlgebraicGeometry.IsIdealAffineCovering` and [Stacks, Tag 0F89] are stated with.

Passing from the first to the second needs finite type of a quasi-coherent module to be checked
on an affine open cover, from the sections alone. This file supplies that.

The missing ingredient is the converse of
`DCAG.AlgebraicGeometry.ClosedImmersionCoherence.finite_specModule`: that lemma reads off
finiteness of `specModule F hV` from finite type of `F`, while here finiteness of the sections
`Γ(F, V)` is the hypothesis and finiteness of `specModule F hV` is the goal.  The two modules
are identified by `AlgebraicGeometry.fromSpecSectionsLinearEquiv` transported along the
comparison of `F.restrict hV.fromSpec` with `specRestrict F hV`; the latter is the restriction
functor applied to `hV.isoSpec.inv ≫ V.ι`, which *is* `hV.fromSpec`.

## Main definitions

* `DCAG.AlgebraicGeometry.FiniteTypeBridge.specModuleLinearEquiv`: the sections `Γ(F, V)` over
  an affine open `V` are the module `specModule F hV` of [Stacks, Tag 01XZ] (4), `Γ(X, V)`-
  linearly.

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeBridge.finite_specModule_of_finite_sections`: the converse
  of `finite_specModule`, finiteness of `specModule F hV` from finiteness of `Γ(F, V)`.
* `DCAG.AlgebraicGeometry.FiniteTypeBridge.isFiniteType_of_finite_sections_affineOpens`:
  **finite type of a quasi-coherent module is detected by its sections on an affine open
  cover.**

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 0F89](https://stacks.math.columbia.edu/tag/0F89)
-/

@[expose] public section

open CategoryTheory Limits Opposite SheafOfModules TopologicalSpace
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.CoherentTFAE
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.AlgebraicGeometry.IdealPowerColimit

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeBridge

variable {X : Scheme.{u}}

/-! ### The sections over an affine open as the module of condition (4) -/

/-- Restricting `F` along `IsAffineOpen.fromSpec` is restricting to `V` and then reading the
result on `Spec Γ(X, V)`: the two are the restriction functor applied to the two spellings
`hV.fromSpec` and `hV.isoSpec.inv ≫ V.ι` of one morphism. -/
noncomputable def fromSpecRestrictIso (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) :
    F.restrict hV.fromSpec ≅ specRestrict F hV :=
  (Scheme.Modules.restrictFunctorComp hV.isoSpec.inv V.ι).app F

/-- **The sections of `F` over an affine open `V` are the module `specModule F hV`** of
[Stacks, Tag 01XZ] (4), `Γ(X, V)`-linearly. -/
noncomputable def specModuleLinearEquiv (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) :
    Γ(F, V) ≃ₗ[Γ(X, V)] specModule F hV :=
  (fromSpecSectionsLinearEquiv F hV).symm.trans
    (moduleSpecΓFunctor.mapIso (fromSpecRestrictIso F hV)).toLinearEquiv

/-- **The converse of
`DCAG.AlgebraicGeometry.ClosedImmersionCoherence.finite_specModule`**: if the sections of `F`
over an affine open `V` are a finite `Γ(X, V)`-module then so is `specModule F hV`.  No
hypothesis on `F` is needed: the two modules are isomorphic. -/
theorem finite_specModule_of_finite_sections (F : X.Modules) {V : X.Opens}
    (hV : IsAffineOpen V) (h : Module.Finite Γ(X, V) Γ(F, V)) :
    Module.Finite Γ(X, V) (specModule F hV) :=
  Module.Finite.equiv (specModuleLinearEquiv F hV)

/-! ### Finite type from the sections on an affine open cover -/

/-- **Finite type of a quasi-coherent module is detected by its sections on an affine open
cover.**  Combined with `AlgebraicGeometry.moduleFinite_sections_on_affine`, which is the
converse, this says that for a quasi-coherent module finite type is exactly finiteness of the
sections over the affine opens. -/
theorem isFiniteType_of_finite_sections_affineOpens (F : X.Modules) [F.IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, Module.Finite Γ(X, U i) Γ(F, U i)) : F.IsFiniteType :=
  isFiniteType_of_cover_isFiniteTildeOn F U hcov hU fun i =>
    isFiniteTildeOn_of_finite_specModule F (U i) (hU i)
      (finite_specModule_of_finite_sections F (hU i) (h i))

/-- The affine opens of `X` cover `X` and their sections detect finite type: the special case of
`isFiniteType_of_finite_sections_affineOpens` for the cover by *all* affine opens. -/
theorem isFiniteType_of_finite_sections (F : X.Modules) [F.IsQuasicoherent]
    (h : ∀ V : X.affineOpens, Module.Finite Γ(X, V.1) Γ(F, V.1)) : F.IsFiniteType :=
  isFiniteType_of_finite_sections_affineOpens F (fun V : X.affineOpens => (V : X.Opens))
    (IsOpenCover.mk (iSup_affineOpens_eq_top X)) (fun V => V.2) h

end DCAG.AlgebraicGeometry.FiniteTypeBridge

end
