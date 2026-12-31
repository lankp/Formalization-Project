/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/LocalCriteria/TorAndNilpotentDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.Localization

/-!
# The local criterion for flatness along a nilpotent ideal

## Main results

* `DCAG.Flatness.flat_quotient_map_of_isLocalization`: if `N ⧸ IN` is flat over `R ⧸ I`, then
  `N ⧸ (IA)N` is flat over `A ⧸ IA`, for a localization `A` of `R` and an `A`-module `N`.

## References

* [Stacks Project, Tag 051J](https://stacks.math.columbia.edu/tag/051J)
-/

@[expose] public section

section

universe u v w

open TensorProduct

open TensorProduct

end

open TensorProduct

namespace DCAG.Flatness

/-- Let `A` be a localization of `R` and let `N` be an `A`-module. If `N/IN` is flat over `R/I`,
then it is flat over `A/IA`. -/
theorem flat_quotient_map_of_isLocalization {R : Type*} [CommRing R] (T : Submonoid R)
    (A : Type*) [CommRing A] [Algebra R A] [IsLocalization T A] (I : Ideal R) (N : Type*)
    [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    (h : Module.Flat (R ⧸ I) (N ⧸ (I • (⊤ : Submodule R N)))) :
    Module.Flat (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) T)
      (A ⧸ I.map (algebraMap R A)) :=
    IsLocalization.of_surjective T A (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (I.map (algebraMap R A))) Ideal.Quotient.mk_surjective rfl (by simp)
  let _ : Module (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    Module.compHom _ (algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)))
  have _ : IsScalarTower (R ⧸ I) (A ⧸ I.map (algebraMap R A))
      (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have _ : IsScalarTower R (R ⧸ I) (N ⧸ (I.map (algebraMap R A) • (⊤ : Submodule A N))) := by
    refine IsScalarTower.of_algebraMap_smul fun r x ↦ ?_
    calc (algebraMap R (R ⧸ I)) r • x
        = algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)) (algebraMap R (R ⧸ I) r) • x := rfl
      _ = algebraMap A (A ⧸ I.map (algebraMap R A)) (algebraMap R A r) • x := by
          rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      _ = algebraMap R A r • x := IsScalarTower.algebraMap_smul _ _ _
      _ = r • x := IsScalarTower.algebraMap_smul _ _ _
  rw [Module.flat_iff_of_isLocalization (A ⧸ I.map (algebraMap R A))
    (Algebra.algebraMapSubmonoid (R ⧸ I) T)]
  have hEq : Submodule.restrictScalars R (I.map (algebraMap R A) • (⊤ : Submodule A N))
      = I • (⊤ : Submodule R N) := by
    rw [Ideal.smul_restrictScalars, Submodule.restrictScalars_top]
  exact Module.Flat.of_linearEquiv
    (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (hEq ▸ Submodule.Quotient.restrictScalarsEquiv R
        (I.map (algebraMap R A) • (⊤ : Submodule A N))).symm)

end DCAG.Flatness
