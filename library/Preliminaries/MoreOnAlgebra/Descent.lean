/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Preliminaries.MoreOnAlgebra.Relations
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder
public import Mathlib.Tactic.Ring
public import Preliminaries.MoreOnAlgebra.Ideal
public import Preliminaries.MoreOnAlgebra.RingTheory.Regular.Quasiregular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Descent and ascent of Koszul-regularity along flat maps

Let `A → B` be a homomorphism of commutative rings. This file collects the two results of
Section 15.30 of the Stacks Project which compare regularity over `A` with regularity over a
flat extension of `A`.

The first is *descent*: if `A → B` is faithfully flat and `I ⊆ A` is an ideal whose extension
`IB` is a Koszul-regular (resp. `H₁`-regular, resp. quasi-regular) ideal of `B`, then `I`
already has that property in `A`.

The second goes the other way and *improves* a sequence by passing to a flat extension: a
Koszul-regular sequence `f₁, …, f_n` generating a proper ideal becomes an honest regular
sequence after a generic invertible upper-triangular change of generators, carried out over the
faithfully flat smooth extension `S = A[t_ij ; i ≤ j][1/t₁₁, …, 1/t_nn]`.

## Implementation notes

The extension of an ideal along a ring homomorphism is expressed by `Ideal.map`, and the
several assertions of each tag are packaged as a conjunction so that one declaration records
the complete lemma.

The descent of Tag 068N is local on the base. A quasi-regular ideal is finitely generated with
finite projective conormal module (Tags 07CW and 08RK), so after localizing at a suitable
element `g` of `A` the conormal module becomes free and `I` acquires a generating sequence
whose length is its rank. Regularity of that sequence is then read off from the faithfully flat
base change `A_g → A_g ⊗_A B` through
`Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right`, applied both to the Koszul
homology and to the comparison map defining quasi-regularity. The naturality of that comparison
map in the module is established here as `barMap`/`srcMap`/`tgtMap` together with
`Koszul.quasiRegularCanonicalMap_srcMap`.

For Tag 068Q the ring `S` is presented as the localization of the polynomial ring on the
upper-triangular index set `{ij : Fin n × Fin n // ij.1 ≤ ij.2}` away from the product of the
diagonal variables. Splitting off the variables of the first row and inverting `t₁₁` separately
exhibits `S` as an iterated construction of the same shape, which turns the statement into an
induction on `n`: the first combination `g₁ = ∑ⱼ t_1j fⱼ` is a nonzerodivisor by Tag 068P, and
the remaining `gᵢ` are the generic upper-triangular combinations of the images of `f₂, …, f_n`
in the quotient by `g₁`.

## References

* [Stacks Project, Tag 068N](https://stacks.math.columbia.edu/tag/068N)
* [Stacks Project, Tag 068Q](https://stacks.math.columbia.edu/tag/068Q)
-/

namespace Koszul

/-! ## Tag 068N: faithfully flat descent of regular ideals -/

section FaithfullyFlatDescent

open CategoryTheory.Limits
open scoped TensorProduct

open RingTheory.Sequence

/-- The Koszul homology of a sequence with coefficients in a module only depends on the module up
to linear equivalence. -/
lemma homologyTensor_equiv_of_linearEquiv
    {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {r : ℕ} (f : Fin r → R) (e : M ≃ₗ[R] N) (i : ℕ) :
    Nonempty ((Koszul.seqComplexTensor f M).homology i ≃ₗ[R]
      (Koszul.seqComplexTensor f N).homology i) := by
  apply KoszulC.homologyTransport_of_degreewiseEquiv
    (fun n => e.lTensor (⋀[R]^n (Fin r → R))) _ i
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
    Nonempty ((Koszul.seqComplex (fun j => algebraMap R S (f j))).homology i ≃ₗ[S]
      (S ⊗[R] (Koszul.seqComplex f).homology i)) := by
  obtain ⟨e₁⟩ := KoszulC.homology_baseChange_linearEquiv (S := S) f R i
  obtain ⟨e₂⟩ := homologyTensor_equiv_of_linearEquiv
    (fun j => algebraMap R S (f j)) (TensorProduct.AlgebraTensorModule.rid R S S) i
  exact ⟨((e₂.trans (Koszul.homologySelfIso _ i).toLinearEquiv).symm.trans e₁).trans
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
      (Koszul.homologySelfIso f i).toLinearEquiv)⟩

end FaithfullyFlatDescent

end Koszul

end
