/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.CommutativeAlgebra.Flat.TowerLTensor

/-!
# Flatness and base change

## Main results

* `Module.Flat.baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization`: for an `S`-module
  `M` flat over `R`, its base change to a localization `S'` of `S ⊗[R] R'` is flat over `R'`; the
  converse holds if `R → R'` is flat and `S → S'` is a local homomorphism of local rings.

## References

* [Stacks Project, Tag 00MQ](https://stacks.math.columbia.edu/tag/00MQ)
-/

@[expose] public section

open TensorProduct

namespace Module.Flat

/-- If `B` and `S'` are both `T`-compatible `R`-algebras over a tower `R → B → T` and
`R → T → S'`, then `R → B → S'` is a tower. -/
private theorem isScalarTower_of_tower_through {R B S' : Type*} (T : Type*) [CommRing R]
    [CommRing B] [CommRing T] [CommRing S'] [Algebra R B] [Algebra R T] [Algebra B T]
    [Algebra R S'] [Algebra B S'] [Algebra T S'] [IsScalarTower R B T] [IsScalarTower R T S']
    [IsScalarTower B T S'] : IsScalarTower R B S' :=
  .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R T S', IsScalarTower.algebraMap_apply R B T,
      ← IsScalarTower.algebraMap_apply B T S']

/-- Let `S'` be a localization of `S ⊗_R R'` and let `M' = S' ⊗_S M` for an `S`-module `M`.

1. If `M` is flat over `R`, then `M'` is flat over `R'`.
2. Let `R → R'` be flat and let `S → S'` be a local homomorphism of local rings. If `M'` is flat
   over `R'`, then `M` is flat over `R`.

The case `M = S` is the statement for the rings. -/
@[stacks 00MQ]
theorem baseChange_and_of_flat_baseChange_of_isPushout_of_isLocalization
    (R : Type*) {S R' T S' M M' : Type*}
    [CommRing R] [CommRing S] [CommRing R'] [CommRing T] [CommRing S']
    [Algebra R S] [Algebra R R'] [Algebra R T] [Algebra S T] [Algebra R' T]
    [IsScalarTower R S T] [IsScalarTower R R' T] [Algebra.IsPushout R S R' T]
    [Algebra S S'] [Algebra R' S'] [Algebra T S']
    [IsScalarTower S T S'] [IsScalarTower R' T S']
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
    [AddCommGroup M'] [Module S M'] [Module R' M'] [Module S' M']
    [IsScalarTower S S' M'] [IsScalarTower R' S' M']
    (W : Submonoid T) [IsLocalization W S'] (f : M →ₗ[S] M') (hf : IsBaseChange S' f) :
    (Module.Flat R M → Module.Flat R' M') ∧
      (∀ [IsLocalRing S] [IsLocalRing S'] [IsLocalHom (algebraMap S S')],
        Module.Flat R' M' → Module.Flat R R' → Module.Flat R M) := by
  -- `S'` is flat over `T` because it is a localization of it: this is the only use of `W`.
  have hTS' : Module.Flat T S' := IsLocalization.flat S' W
  refine ⟨fun hM ↦ ?_, fun hM' hRR' ↦ ?_⟩
  · -- Part (1). The reflected square exhibits `T ⊗_S M` as the base change `R' ⊗_R M`, which is
    -- flat over `R'` by flat base change, so `S' ⊗_T (T ⊗_S M) ≅ M'` is flat over `R'`.
    have : Algebra.IsPushout R R' S T := Algebra.IsPushout.symm inferInstance
    have : Module.Flat R' (T ⊗[S] M) :=
      Module.Flat.of_linearEquiv (Algebra.IsPushout.cancelBaseChange R R' S T M)
    have : Module.Flat R' (S' ⊗[T] (T ⊗[S] M)) :=
      Module.Flat.tensorProduct_of_flat_left (A := R') (C := T) (D := S') (P := T ⊗[S] M)
    exact Module.Flat.of_linearEquiv
      ((AlgebraTensorModule.cancelBaseChange S T S' S' M ≪≫ₗ hf.equiv).restrictScalars R').symm
  · -- Part (2). `S'` is flat over `S`, hence faithfully flat: this is part (3) for the reflected
    -- square.
    have : Module.Flat S T := Module.Flat.isBaseChange R S R' T Algebra.IsPushout.out
    have : Module.Flat S S' := Module.Flat.trans S T S'
    have : Module.FaithfullyFlat S S' := Module.FaithfullyFlat.of_flat_of_isLocalHom
    -- The two `R`-algebra structures on `S'` through the square agree, so `S'` is an `R`-algebra
    -- through either leg.
    let _ : Algebra R S' := ((algebraMap T S').comp (algebraMap R T)).toAlgebra
    have : IsScalarTower R T S' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : IsScalarTower R S S' := isScalarTower_of_tower_through T
    have : IsScalarTower R R' S' := isScalarTower_of_tower_through T
    -- `S' ⊗_S M ≅ M'` is flat over `R`, and flatness descends along the faithfully flat `S → S'`.
    have : Module.Flat R' (S' ⊗[S] M) := Module.Flat.of_linearEquiv (hf.equiv.restrictScalars R')
    have : Module.Flat R (S' ⊗[S] M) := Module.Flat.trans R R' _
    exact Module.Flat.of_tensorProduct_of_faithfullyFlat (A := R) (C := S) (D := S') (P := M)

end Module.Flat
