/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/AffineOpenHomOfUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.LimitsOfSchemes.AffineRestrictSections

/-!
# Morphisms into a module supported on an affine open

Let `U` be an affine open of a scheme `X` and `F` a quasi-coherent module with `F ≅ ι_* ι^* F` for
the inclusion `ι` of `U`.  Morphisms `N ⟶ F` from a quasi-coherent module are the `Γ(X, U)`-linear
maps `Γ(N, U) → Γ(F, U)`.

## Main results

* `DCAG.AlgebraicGeometry.hom_ext_of_app_affineOpen_of_isIso_unit`
* `DCAG.AlgebraicGeometry.exists_hom_app_affineOpen_of_isIso_unit`
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry

open ModuleLimits

variable {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) {N F : X.Modules}
  [N.IsQuasicoherent] [F.IsQuasicoherent]
  (hF : IsIso ((Scheme.Modules.restrictAdjunction U.ι).unit.app F))
include hU hF

/-- Two morphisms into a module supported on an affine open `U` agree if they agree on the sections
over `U`. -/
theorem hom_ext_of_app_affineOpen_of_isIso_unit {φ φ' : N ⟶ F}
    (h : ∀ n : Γ(N, U), φ.app U n = φ'.app U n) : φ = φ' := by
  have hr : (Scheme.Modules.restrictFunctor U.ι).map φ =
      (Scheme.Modules.restrictFunctor U.ι).map φ' :=
    restrictSections_ext_of_isAffineOpen hU fun n ↦ by
      rw [restrictSections_restrictFunctor_map, restrictSections_restrictFunctor_map, h n]
  have hu : φ ≫ (Scheme.Modules.restrictAdjunction U.ι).unit.app F =
      φ' ≫ (Scheme.Modules.restrictAdjunction U.ι).unit.app F := by
    rw [← Adjunction.unit_naturality, ← Adjunction.unit_naturality, hr]
  exact (cancel_mono _).1 hu

/-- Every `Γ(X, U)`-linear map `Γ(N, U) → Γ(F, U)` into a module supported on the affine open `U` is
given by a morphism of modules. -/
theorem exists_hom_app_affineOpen_of_isIso_unit (l : Γ(N, U) →ₗ[Γ(X, U)] Γ(F, U)) :
    ∃ φ : N ⟶ F, ∀ n : Γ(N, U), φ.app U n = l n := by
  obtain ⟨θ, hθ⟩ := exists_restrictSections_eq_of_isAffineOpen (M := N) (N := F) hU l
  let adj := Scheme.Modules.restrictAdjunction U.ι
  let φ : N ⟶ F := adj.unit.app N ≫ (Scheme.Modules.pushforward U.ι).map θ ≫
    inv (adj.unit.app F)
  have hφ : φ ≫ adj.unit.app F = adj.homEquiv N _ θ := by
    simp [φ, adj.homEquiv_unit]
  have hθφ : θ = (Scheme.Modules.restrictFunctor U.ι).map φ := by
    apply (adj.homEquiv N _).injective
    rw [← hφ, adj.homEquiv_unit]
    exact (Adjunction.unit_naturality _ φ).symm
  refine ⟨φ, fun n ↦ ?_⟩
  rw [← hθ n, hθφ, restrictSections_restrictFunctor_map]

end DCAG.AlgebraicGeometry
