/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/QuotEquivMapPow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow

/-!
# The completion of an algebra as a module and as a ring

## Main definitions

* `adicCompletionLinearEquivMap`: for an `R`-algebra `U`, the `R`-linear isomorphism between the
  `I`-adic completion of the module `U` and the `IU`-adic completion of the ring `U`.
-/

@[expose] public section

/-- `quotEquivMapPow` sends the residue class of `x` modulo `Iⁿ • ⊤` to its residue class modulo
`(IU)ⁿ`. -/
theorem quotEquivMapPow_mk {R : Type*} [CommRing R] (I : Ideal R) (U : Type*)
    [CommRing U] [Algebra R U] (n : ℕ) (x : U) :
    quotEquivMapPow I U n (Submodule.Quotient.mk x) = Ideal.Quotient.mk _ x := rfl

/-- `quotEquivMapPow` commutes with the transition maps of the two towers. -/
theorem transitionMap_quotEquivMapPow {R : Type*} [CommRing R] (I : Ideal R) (U : Type*)
    [CommRing U] [Algebra R U] {m n : ℕ} (hmn : m ≤ n)
    (x : U ⧸ (I ^ n • (⊤ : Submodule R U))) :
    AdicCompletion.transitionMap (I.map (algebraMap R U)) U hmn (quotEquivMapPow I U n x)
      = quotEquivMapPow I U m (AdicCompletion.transitionMap I U hmn x) := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

/-- The `I`-adic completion of the module `U` is `R`-linearly isomorphic to the `IU`-adic
completion of the ring `U`. -/
def adicCompletionLinearEquivMap {R : Type*} [CommRing R] (I : Ideal R) (U : Type*)
    [CommRing U] [Algebra R U] :
    AdicCompletion I U ≃ₗ[R] AdicCompletion (I.map (algebraMap R U)) U where
  __ := Equiv.subtypeEquiv (Equiv.piCongrRight fun n ↦ (quotEquivMapPow I U n).toEquiv) fun v ↦ by
    refine ⟨fun hv _ _ hmn ↦ ?_, fun hv _ _ hmn ↦ ?_⟩
    · change AdicCompletion.transitionMap _ U hmn (quotEquivMapPow I U _ (v _))
        = quotEquivMapPow I U _ (v _)
      rw [transitionMap_quotEquivMapPow, hv hmn]
    · exact (quotEquivMapPow I U _).injective
        (by rw [← transitionMap_quotEquivMapPow]; exact hv hmn)
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (quotEquivMapPow I U n) (x.val n) (y.val n))
  map_smul' r x := Subtype.ext (funext fun n ↦ map_smul (quotEquivMapPow I U n) r (x.val n))

/-- Level `n` of `adicCompletionLinearEquivMap` is `quotEquivMapPow`. -/
theorem adicCompletionLinearEquivMap_val {R : Type*} [CommRing R] (I : Ideal R) (U : Type*)
    [CommRing U] [Algebra R U] (x : AdicCompletion I U) (n : ℕ) :
    (adicCompletionLinearEquivMap I U x).val n = quotEquivMapPow I U n (x.val n) := rfl
