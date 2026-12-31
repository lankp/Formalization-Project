/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/IdealSheafFiniteTypeBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.IdealPowerBridge
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Finite type and sections over affine opens

A quasi-coherent module on a scheme is of finite type if its sections over the members of an affine
open cover are finite modules.

## Main results

* `isFiniteType_of_finite_sections_affineOpens`: this statement.
* `isFiniteType_of_finite_sections`: the case of all affine opens.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01PB, 01XZ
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

/-- The restrictions of `F` along `Spec Γ(X, V) ⟶ X` and to `V ≅ Spec Γ(X, V)` agree. -/
noncomputable def fromSpecRestrictIso (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) :
    F.restrict hV.fromSpec ≅ specRestrict F hV :=
  (Scheme.Modules.restrictFunctorComp hV.isoSpec.inv V.ι).app F

/-- The sections of `F` over an affine open `V` are the global sections of its restriction to
`Spec Γ(X, V)`. -/
noncomputable def specModuleLinearEquiv (F : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) :
    Γ(F, V) ≃ₗ[Γ(X, V)] specModule F hV :=
  (affineSectionsLinearEquiv F hV).symm.trans
    (moduleSpecΓFunctor.mapIso (fromSpecRestrictIso F hV)).toLinearEquiv

/-- If the sections of `F` over an affine open `V` are a finite module, then so are the global
sections of the restriction of `F` to `Spec Γ(X, V)`. -/
theorem finite_specModule_of_finite_sections (F : X.Modules) {V : X.Opens}
    (hV : IsAffineOpen V) (h : Module.Finite Γ(X, V) Γ(F, V)) :
    Module.Finite Γ(X, V) (specModule F hV) :=
  Module.Finite.equiv (specModuleLinearEquiv F hV)

/-! ### Finite type from the sections on an affine open cover -/

/-- A quasi-coherent module is of finite type if its sections over the members of an affine open
cover are finite modules. -/
theorem isFiniteType_of_finite_sections_affineOpens (F : X.Modules) [F.IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hcov : IsOpenCover U) (hU : ∀ i, IsAffineOpen (U i))
    (h : ∀ i, Module.Finite Γ(X, U i) Γ(F, U i)) : F.IsFiniteType :=
  isFiniteType_of_cover_isFiniteTildeOn F U hcov hU fun i ↦
    isFiniteTildeOn_of_finite_specModule F (U i) (hU i)
      (finite_specModule_of_finite_sections F (hU i) (h i))

/-- A quasi-coherent module is of finite type if its sections over every affine open are a finite
module. -/
theorem isFiniteType_of_finite_sections (F : X.Modules) [F.IsQuasicoherent]
    (h : ∀ V : X.affineOpens, Module.Finite Γ(X, V.1) Γ(F, V.1)) : F.IsFiniteType :=
  isFiniteType_of_finite_sections_affineOpens F (fun V : X.affineOpens ↦ (V : X.Opens))
    (IsOpenCover.mk (iSup_affineOpens_eq_top X)) (fun V ↦ V.2) h

end DCAG.AlgebraicGeometry.FiniteTypeBridge
