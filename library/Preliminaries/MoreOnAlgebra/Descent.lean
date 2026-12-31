/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.Ideal
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.MoreOnAlgebra.FlatBaseChange

/-!
# Koszul homology and flat base change

The Koszul homology of a sequence depends on the module of coefficients only up to isomorphism, and
commutes with flat base change.

## References

* [Stacks Project, Tag 068N](https://stacks.math.columbia.edu/tag/068N)
* [Stacks Project, Tag 068Q](https://stacks.math.columbia.edu/tag/068Q)
-/

@[expose] public section

namespace Koszul

/-! ## Tag 068N: faithfully flat descent of regular ideals -/

section RingMapProperty.FaithfullyFlatDescent

open CategoryTheory.Limits
open scoped TensorProduct

/-- The Koszul homology of a sequence with coefficients in a module only depends on the module up
to linear equivalence. -/
lemma homologyTensor_equiv_of_linearEquiv
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {r : ℕ} (f : Fin r → R) (e : M ≃ₗ[R] N) (i : ℕ) :
    Nonempty ((Koszul.seqComplexTensor f M).homology i ≃ₗ[R]
      (Koszul.seqComplexTensor f N).homology i) := by
  apply KoszulC.homologyTransport_of_degreewiseEquiv
    (fun n ↦ e.lTensor (⋀[R]^n (Fin r → R))) _ i
  intro n m x
  by_cases hnm : m + 1 = n
  · subst n
    rw [Koszul.seqComplexTensor_d, Koszul.seqComplexTensor_d]
    have he : (e.lTensor (⋀[R]^m (Fin r → R))).toLinearMap ∘ₗ
        (Koszul.d (Koszul.seqDual f) m).rTensor M =
      (Koszul.d (Koszul.seqDual f) m).rTensor N ∘ₗ
        (e.lTensor (⋀[R]^(m + 1) (Fin r → R))).toLinearMap := by
      apply TensorProduct.ext
      ext a b
      rfl
    exact LinearMap.congr_fun he x
  · rw [(Koszul.seqComplexTensor f M).shape n m hnm,
      (Koszul.seqComplexTensor f N).shape n m hnm]
    exact (e.lTensor (⋀[R]^m (Fin r → R))).toLinearMap.map_zero

/-- Koszul homology commutes with flat base change. -/
lemma koszulHomology_baseChange_equiv
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Flat R S]
    {r : ℕ} (f : Fin r → R) (i : ℕ) :
    Nonempty ((Koszul.seqComplex (fun j ↦ algebraMap R S (f j))).homology i ≃ₗ[S]
      (S ⊗[R] (Koszul.seqComplex f).homology i)) := by
  obtain ⟨e₁⟩ := KoszulC.homology_baseChange_linearEquiv (S := S) f R i
  obtain ⟨e₂⟩ := homologyTensor_equiv_of_linearEquiv
    (fun j ↦ algebraMap R S (f j)) (TensorProduct.AlgebraTensorModule.rid R S S) i
  exact ⟨((e₂.trans (Koszul.homologySelfIso _ i).toLinearEquiv).symm.trans e₁).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (Koszul.homologySelfIso f i).toLinearEquiv)⟩

end RingMapProperty.FaithfullyFlatDescent

end Koszul
