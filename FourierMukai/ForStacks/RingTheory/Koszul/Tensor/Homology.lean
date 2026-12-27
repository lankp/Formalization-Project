/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.Koszul.Tensor.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.Sup
import FourierMukai.ForStacks.RingTheory.Koszul.DerivedKoszul
import FourierMukai.ForStacks.RingTheory.Koszul.Tensor.Complex
import StacksFrontier.Homology.KunnethTopDegree
import StacksFrontier.RingTheory.Koszul.Augmentation

/-!
# The cohomology of the Koszul object in degree zero

Let `R` be a commutative ring, `x₁, …, x_q ∈ R` and `K = K(x₁) ⊗^L ⋯ ⊗^L K(x_q)`.  Then `K` lies in
`D^{≤ 0}(R)`, its cohomology is annihilated by `(x₁, …, x_q)`, and `H⁰(K) = R/(x₁, …, x_q)`.
Hence, for `M ∈ D^{≤ n}(R)`, the module `Hⁿ(M ⊗^L K)` is `Hⁿ(M)/(x₁, …, x_q)Hⁿ(M)`.  By Nakayama's
lemma, over a local ring, `M ⊗^L K` is nonzero for `M ≠ 0` in `D⁻(R)` with finitely generated
cohomology and `x_i` in the maximal ideal.

## Main results

* `DerivedCategory.Koszul.isLE_obj`, `span_le_annihilator_homology_obj`: the bound, and the
  annihilation of the cohomology.
* `DerivedCategory.Koszul.nonempty_homology_zero_iso`: the cohomology in degree `0`.
* `DerivedCategory.Koszul.nonempty_homology_tensorObj_iso`: the top degree of `M ⊗^L K`.
* `DerivedCategory.Koszul.isZero_of_isZero_tensorObj`: the consequence of Nakayama's lemma.

## References

* [Lan26m] P. Lank, the proof of Lemma 6.8.
* [Stacks] The Stacks Project, Tags 0621, 0663 and 068H.

## Tags

Koszul complex, derived tensor product, Nakayama's lemma
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CochainComplex.DerivedTensor (canonicalDerivedTensorProductFunctor)
open scoped TensorProduct

universe w u

namespace DerivedCategory.Koszul

variable {R : Type u} [CommRing R] (x : List R)

section

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The Koszul object `K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` lies in `D^{≤ 0}(R)`. -/
theorem isLE_obj : (obj x).IsLE 0 := by
  obtain ⟨e⟩ := nonempty_derivedKoszul_iso_obj x
  have := Stacks.Koszul.Truncation.isLE_derivedKoszul x.get
  exact TStructure.t.isLE_of_iso e 0

/-- The ideal `(x₁, …, x_q)` annihilates the cohomology of `K(x₁) ⊗^L ⋯ ⊗^L K(x_q)`. -/
theorem span_le_annihilator_homology_obj (n : ℤ) : Ideal.span {y | y ∈ x} ≤
    Module.annihilator R ((homologyFunctor (ModuleCat.{u} R) n).obj (obj x)) := by
  obtain ⟨e⟩ := nonempty_derivedKoszul_iso_obj x
  rw [← ((homologyFunctor (ModuleCat.{u} R) n).mapIso e).toLinearEquiv.annihilator_eq,
    ← Set.range_list_get]
  exact Stacks.Koszul.Truncation.span_range_le_annihilator_homology_derivedKoszul x.get n

/-- The cohomology of `K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` in degree `0` is `R/(x₁, …, x_q)`. -/
theorem nonempty_homology_zero_iso : Nonempty ((homologyFunctor (ModuleCat.{u} R) 0).obj (obj x) ≅
    ModuleCat.of R (R ⧸ Ideal.span {y | y ∈ x})) := by
  obtain ⟨e⟩ := nonempty_derivedKoszul_iso_obj x
  have hx : Set.range x.get = {y | y ∈ x} := Set.range_list_get x
  exact ⟨(homologyFunctor _ 0).mapIso e.symm ≪≫
    (homologyFunctorFactors (ModuleCat.{u} R) 0).app _ ≪≫
      HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingDownNat (j := 0) (by simp) ≪≫
        _root_.Koszul.homologyZeroIso x.get ≪≫ eqToIso (by rw [hx])⟩

end

attribute [local instance 10000] HasDerivedCategory.standard

/-- For `M ∈ D^{≤ n}(R)`, the cohomology of `M ⊗^L K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` in degree `n` is
`Hⁿ(M)/(x₁, …, x_q)Hⁿ(M)`: the tensor product is right exact, and the Koszul object lies in
`D^{≤ 0}(R)` (AxiomMath's `CochainComplex.Kunneth.cohomologyTensorProductIsoTop`). -/
theorem nonempty_homology_tensorObj_iso (M : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) [M.IsLE n] :
    Nonempty ((homologyFunctor (ModuleCat.{u} R) n).obj
        (((canonicalDerivedTensorProductFunctor R).obj M).obj (obj x)) ≃ₗ[R]
      (homologyFunctor (ModuleCat.{u} R) n).obj M ⧸
        Ideal.span {y | y ∈ x} •
          (⊤ : Submodule R ((homologyFunctor (ModuleCat.{u} R) n).obj M))) := by
  have := isLE_obj x
  obtain ⟨e⟩ := nonempty_homology_zero_iso x
  let H := (homologyFunctor (ModuleCat.{u} R) n).obj M
  let i := CochainComplex.Kunneth.cohomologyTensorProductIsoTop M (obj x) n 0
  rw [add_zero] at i
  exact ⟨(i.symm ≪≫ whiskerLeftIso H e).toLinearEquiv.trans
    (TensorProduct.tensorQuotEquivQuotSMul H _)⟩

/-- Let `R` be a local ring, `x₁, …, x_q` elements of its maximal ideal, and `M ∈ D⁻(R)` with
finitely generated cohomology modules.  If `M ⊗^L K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` is zero, then so is `M`:
otherwise its cohomology in the top degree `n` is `Hⁿ(M)/(x₁, …, x_q)Hⁿ(M)`, which is nonzero by
Nakayama's lemma. -/
theorem isZero_of_isZero_tensorObj [IsLocalRing R] (hx : ∀ y ∈ x, y ∈ IsLocalRing.maximalIdeal R)
    {M : DerivedCategory (ModuleCat.{u} R)} (hM : TStructure.t.minus M)
    (hM' : ∀ n, Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj M))
    (h : IsZero (((canonicalDerivedTensorProductFunctor R).obj M).obj (obj x))) : IsZero M := by
  by_contra h₀
  have := isLE_sup h₀ hM
  obtain ⟨e⟩ := nonempty_homology_tensorObj_iso x M M.sup
  have h₁ := ModuleCat.subsingleton_of_isZero
    ((homologyFunctor (ModuleCat.{u} R) M.sup).map_isZero h)
  have h₂ := Submodule.Quotient.subsingleton_iff.1 e.symm.toEquiv.subsingleton
  have h₃ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ _ Module.Finite.fg_top h₂.ge
    ((Ideal.span_le.2 hx).trans (IsLocalRing.maximalIdeal_le_jacobson _))
  have := (Submodule.subsingleton_iff R).1 (subsingleton_of_bot_eq_top h₃.symm)
  exact not_isZero_homology_sup h₀ hM (ModuleCat.isZero_of_subsingleton _)

end DerivedCategory.Koszul
