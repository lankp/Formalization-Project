/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Koszul/Localization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.MoreOnAlgebra.Descent

/-!
# Koszul-regularity is local on the spectrum

A finite sequence in a commutative ring `R` is Koszul-regular if it is so in the local rings of `R`;
likewise with coefficients in a module.

## Main results

* `Koszul.isKoszulRegular_of_forall_localization_maximal` and
  `Koszul.isKoszulRegular_of_forall_localization_prime`: a sequence is Koszul-regular if it is so in
  the localizations at all maximal, or at all prime, ideals.
* `Koszul.isKoszulRegularOn_of_forall_localization_maximal`: the version with coefficients in a
  module `M`, where the localized coefficients are `Rₚ ⊗[R] M`.
* `Koszul.subsingleton_homology_of_forall_localization_maximal`: the degree-`i`
  Koszul homology vanishes if it vanishes over `Rₚ` for every maximal ideal `P`.

## Main definitions

* `Koszul.seqComplexTensorCongr`: a linear equivalence of coefficient modules induces an
  isomorphism of Koszul complexes, and `Koszul.homologyTensorCongr` the induced isomorphism on
  homology.
* `Koszul.ridLocalization`: the `Rₚ`-linear identification `Rₚ ⊗[R] R ≃ Rₚ`.

## References

* [Stacks Project, Lemma 31.20.4 (Tag 063G)](https://stacks.math.columbia.edu/tag/063G)
* [Stacks Project, Tag 062E](https://stacks.math.columbia.edu/tag/062E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

namespace Koszul

variable {R : Type u} [CommRing R] {r : ℕ}

/-! ### Changing the coefficient module -/

/-- `lTensor` in the second variable commutes with `rTensor` in the first, as a square in
`ModuleCat R`. -/
theorem lTensor_toModuleIso_naturality {A B : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] {M N : Type w} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (g : A →ₗ[R] B) (e : M ≃ₗ[R] N) :
    (LinearEquiv.lTensor A e).toModuleIso.hom ≫ ModuleCat.ofHom (LinearMap.rTensor N g) =
      ModuleCat.ofHom (LinearMap.rTensor M g) ≫ (LinearEquiv.lTensor B e).toModuleIso.hom := by
  apply ModuleCat.hom_ext
  refine TensorProduct.ext' fun x y ↦ ?_
  simp

/-- A linear equivalence of coefficient modules induces an isomorphism of Koszul complexes,
degreewise `⋀ⁿ(Rʳ) ⊗[R] M ≃ ⋀ⁿ(Rʳ) ⊗[R] N`. -/
noncomputable def seqComplexTensorCongr (f : Fin r → R) {M N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    seqComplexTensor f M ≅ seqComplexTensor f N :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.lTensor (⋀[R]^n (Fin r → R)) e).toModuleIso)
    (fun i j hij ↦ by
      obtain rfl : j + 1 = i := hij
      rw [seqComplexTensor_d, seqComplexTensor_d]
      exact lTensor_toModuleIso_naturality (d (seqDual f) j) e)

/-- The isomorphism on Koszul homology induced by a linear equivalence of coefficient
modules. -/
noncomputable def homologyTensorCongr (f : Fin r → R) {M N : Type w} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (i : ℕ) :
    (seqComplexTensor f M).homology i ≅ (seqComplexTensor f N).homology i :=
  (HomologicalComplex.homologyFunctor _ _ i).mapIso (seqComplexTensorCongr f e)

/-- A linear equivalence `M ≃ N` carries the vanishing of Koszul homology from `M` to `N`. -/
private theorem isZero_homology_of_linearEquiv (f : Fin r → R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {i : ℕ}
    (h : IsZero ((seqComplexTensor f M).homology i)) :
    IsZero ((seqComplexTensor f N).homology i) := by
  obtain ⟨e'⟩ := homologyTensor_equiv_of_linearEquiv f e i
  have := ModuleCat.isZero_iff_subsingleton.mp h
  exact ModuleCat.isZero_iff_subsingleton.mpr e'.symm.toEquiv.subsingleton

/-- Koszul-regularity with coefficients depends on the coefficient module only up to linear
equivalence. -/
theorem isKoszulRegularOn_of_linearEquiv (f : Fin r → R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (hf : IsKoszulRegularOn f M) : IsKoszulRegularOn f N :=
  fun i hi ↦ isZero_homology_of_linearEquiv f e (hf i hi)

/-- `H₁`-regularity with coefficients depends on the coefficient module only up to linear
equivalence. -/
theorem isH1RegularOn_of_linearEquiv (f : Fin r → R) {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (hf : IsH1RegularOn f M) : IsH1RegularOn f N :=
  isZero_homology_of_linearEquiv f e hf

/-! ### Vanishing of Koszul homology is local -/

/-- If, for every maximal ideal `P`, the degree-`i` Koszul homology of
`f₁, …, f_r` with coefficients in `Rₚ ⊗[R] M` vanishes over `Rₚ`, then the degree-`i` Koszul
homology over `R` vanishes. -/
theorem subsingleton_homology_of_forall_localization_maximal
    (f : Fin r → R) (M : Type u) [AddCommGroup M] [Module R M] (i : ℕ)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      Subsingleton ((seqComplexTensor (R := Localization.AtPrime P)
        (fun j ↦ algebraMap R (Localization.AtPrime P) (f j))
        (Localization.AtPrime P ⊗[R] M)).homology i : Type u)) :
    Subsingleton ((seqComplexTensor f M).homology i : Type u) := by
  refine Module.subsingleton_of_localization_maximal
    (fun P _ ↦ Localization.AtPrime P ⊗[R] ((seqComplexTensor f M).homology i : Type u))
    (fun P _ ↦ TensorProduct.mk R (Localization.AtPrime P) _ 1) ?_
  intro P hP
  have := h P
  obtain ⟨e⟩ := KoszulC.homology_baseChange_linearEquiv
    (S := Localization.AtPrime P) f M i
  exact e.symm.toEquiv.subsingleton

/-! ### Koszul-regularity and `H₁`-regularity with coefficients -/

/-- Koszul-regularity with coefficients is detected on the localizations at maximal ideals. -/
theorem isKoszulRegularOn_of_forall_localization_maximal
    (f : Fin r → R) (M : Type u) [AddCommGroup M] [Module R M]
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      IsKoszulRegularOn (R := Localization.AtPrime P)
        (fun j ↦ algebraMap R (Localization.AtPrime P) (f j))
        (Localization.AtPrime P ⊗[R] M)) :
    IsKoszulRegularOn f M := by
  intro i hi
  rw [ModuleCat.isZero_iff_subsingleton]
  exact subsingleton_homology_of_forall_localization_maximal f M i
    (fun P _ ↦ ModuleCat.isZero_iff_subsingleton.1 (h P i hi))

/-! ### Koszul-regularity and `H₁`-regularity of the sequence -/

/-- Taking coefficients in `R` and then localizing is the same as taking coefficients in the
localization: the `Rₚ`-linear identification `Rₚ ⊗[R] R ≃ Rₚ`. -/
noncomputable def ridLocalization (P : Ideal R) [P.IsPrime] :
    (Localization.AtPrime P ⊗[R] R) ≃ₗ[Localization.AtPrime P] Localization.AtPrime P :=
  (Algebra.TensorProduct.rid R (Localization.AtPrime P) (Localization.AtPrime P)).toLinearEquiv

/-- A Koszul-regular sequence stays Koszul-regular in a flat algebra. This is
`KoszulC.isKoszulRegular_baseChange` with the coefficients cancelled. -/
theorem isKoszulRegular_map_of_flat {S : Type u} [CommRing S] [Algebra R S] [Module.Flat R S]
    (f : Fin r → R) (hf : IsKoszulRegular f) :
    IsKoszulRegular (fun j ↦ algebraMap R S (f j)) :=
  (isKoszulRegularOn_self_iff _).1
    (isKoszulRegularOn_of_linearEquiv _ (TensorProduct.AlgebraTensorModule.rid R S S)
      (KoszulC.isKoszulRegular_baseChange f R ((isKoszulRegularOn_self_iff f).2 hf)))

/-- An `H₁`-regular sequence stays `H₁`-regular in a flat algebra. -/
theorem isH1Regular_map_of_flat {S : Type u} [CommRing S] [Algebra R S] [Module.Flat R S]
    (f : Fin r → R) (hf : IsH1Regular f) :
    IsH1Regular (fun j ↦ algebraMap R S (f j)) :=
  (isH1RegularOn_self_iff _).1
    (isH1RegularOn_of_linearEquiv _ (TensorProduct.AlgebraTensorModule.rid R S S)
      (KoszulC.isH1Regular_baseChange f R ((isH1RegularOn_self_iff f).2 hf)))

/-- A sequence is Koszul-regular as soon as its image in the localization at every maximal
ideal is. -/
theorem isKoszulRegular_of_forall_localization_maximal (f : Fin r → R)
    (h : ∀ (P : Ideal R) [P.IsMaximal],
      IsKoszulRegular (fun j ↦ algebraMap R (Localization.AtPrime P) (f j))) :
    IsKoszulRegular f := by
  rw [← isKoszulRegularOn_self_iff]
  refine isKoszulRegularOn_of_forall_localization_maximal f R fun P hP i hi ↦ ?_
  exact ((isKoszulRegularOn_self_iff _).2 (h P) i hi).of_iso
    (homologyTensorCongr _ (ridLocalization P) i)

/-- The prime-indexed form of the sufficient condition, which is what a stalkwise hypothesis on
`Spec R` supplies. -/
theorem isKoszulRegular_of_forall_localization_prime (f : Fin r → R)
    (h : ∀ (P : Ideal R) [P.IsPrime],
      IsKoszulRegular (fun j ↦ algebraMap R (Localization.AtPrime P) (f j))) :
    IsKoszulRegular f :=
  isKoszulRegular_of_forall_localization_maximal f fun P _ ↦ h P

end Koszul
