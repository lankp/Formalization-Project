/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Noetherian/TensorProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Noetherian algebras and finitely generated field extensions

## Main results

* `isNoetherianRing_tensorProduct_of_fg`: let `R` be a Noetherian algebra over a field `k` and `K/k`
  a finitely generated field extension. Then `K ⊗[k] R` is Noetherian.

## References

* [Stacks Project, Tag 045I](https://stacks.math.columbia.edu/tag/045I)
-/

@[expose] public section

open scoped TensorProduct

/-- For a subalgebra `A` of a field `K` over `k`, the isomorphism
`(A ⊗[k] R) ⊗[A] K ≃ₐ[k] K ⊗[k] R`. -/
noncomputable def tensorTensorSubalgebraAlgEquiv
    (k : Type*) [Field k]
    (R : Type*) [CommRing R] [Algebra k R]
    (K : Type*) [Field K] [Algebra k K]
    (A : Subalgebra k K) :
    ((A ⊗[k] R) ⊗[A] K) ≃ₐ[k] (K ⊗[k] R) := by
  exact
    ((Algebra.TensorProduct.comm A (A ⊗[k] R) K).restrictScalars k).trans
      ((Algebra.TensorProduct.cancelBaseChange k A K K R).restrictScalars k)

/-- Let `R` be a Noetherian algebra over a field `k` and `K/k` a finitely generated field extension.
Then `K ⊗[k] R` is Noetherian. -/
@[stacks 045I,
  ega "IV 4.7.3" "(i), special case",
  ega "IV 6.7.1" "Affine X, special case",
  ega "IV 6.7.1.1" "more general", sga "1 III 1.4" "special case", sga "5 V 5.1.5" "special case"]
theorem isNoetherianRing_tensorProduct_of_fg
    (k : Type*) [Field k]
    (R : Type*) [CommRing R] [Algebra k R] [IsNoetherianRing R]
    (K : Type*) [Field K] [Algebra k K]
    (hK : (⊤ : IntermediateField k K).FG) :
    IsNoetherianRing (K ⊗[k] R) := by
  obtain ⟨s, hs⟩ := hK
  let A : Subalgebra k K := Algebra.adjoin k (s : Set K)
  have : Algebra.FiniteType k A :=
    (Subalgebra.fg_iff_finiteType A).mp (Subalgebra.fg_adjoin_finset s)
  have : IsFractionRing A K := by
    refine IsFractionRing.of_field A K fun z ↦ ?_
    obtain ⟨r, hr, t, ht, h⟩ := (IntermediateField.mem_adjoin_iff_div (F := k)).mp
      (hs ▸ IntermediateField.mem_top : z ∈ IntermediateField.adjoin k (s : Set K))
    exact ⟨⟨r, hr⟩, ⟨t, ht⟩, by simpa using h⟩
  have hB : IsNoetherianRing (A ⊗[k] R) := isNoetherianRing_tensorProduct_of_finiteType k A R
  have : IsLocalization (Algebra.algebraMapSubmonoid (A ⊗[k] R) (nonZeroDivisors A))
      ((A ⊗[k] R) ⊗[A] K) :=
    IsLocalization.tensor K (nonZeroDivisors A)
  have : IsNoetherianRing ((A ⊗[k] R) ⊗[A] K) :=
    IsLocalization.isNoetherianRing
      (Algebra.algebraMapSubmonoid (A ⊗[k] R) (nonZeroDivisors A)) _ hB
  exact isNoetherianRing_of_ringEquiv _ (tensorTensorSubalgebraAlgEquiv k R K A).toRingEquiv
