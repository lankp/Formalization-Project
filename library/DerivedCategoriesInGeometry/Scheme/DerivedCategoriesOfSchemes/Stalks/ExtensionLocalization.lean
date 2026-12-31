/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
public import Mathlib.RingTheory.Localization.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductBaseChange
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.DerivedCategories.DerivedCategory.TruncationLevelHomology
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft

/-!
# Cohomology of a derived localization

Let `A → B` be a homomorphism of commutative rings and `X` an object of `D(A)`.  If `B` is flat over
`A`, then `Hⁱ(X ⊗ᴸ_A B)` vanishes with `Hⁱ(X)`.  If `B` is the localization of `A` at a submonoid
`M`, then the map `x ↦ x ⊗ 1` from `Hⁿ(X)` to `Hⁿ(X ⊗ᴸ_A B)` is the localization at `M`.

## Main results

* `RingTheory.TorProducts.isZero_homology_derivedExtensionScalars_of_flat`: the vanishing.
* `RingTheory.TorProducts.exists_smul_eq_extendClass` and
  `RingTheory.TorProducts.exists_smul_eq_zero_of_extendClass_eq_zero`: the two properties of a
  localization.

## Tags

derived tensor product, extension of scalars, localization
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct DerivedCategory
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

variable {A B : Type u} [CommRing A] [CommRing B]

/-- If `B` is flat over `A` and `Hⁱ(X)` vanishes, then so does `Hⁱ(X ⊗ᴸ_A B)`. -/
theorem isZero_homology_derivedExtensionScalars_of_flat {f : A →+* B} (hf : f.Flat)
    {X : DerivedCat A} {i : ℤ} (h : IsZero ((homologyFunctor (ModuleCat.{u} A) i).obj X)) :
    IsZero ((homologyFunctor (ModuleCat.{u} B) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.obj X)) :=
  have := (ModuleCat.extendRestrictScalarsAdj.{u, u, u} f).left_adjoint_additive
  IsZero.of_iso ((ModuleCat.extendScalars.{u, u, u} f).map_isZero h)
    ((derivedExtensionScalarsHomologyIso.{u, u, u} f hf i).app X)

/-- If `B` is flat over `A`, then the truncation at `n` does not change `Hⁿ(X ⊗ᴸ_A B)`. -/
private theorem bijective_homologyMap_map_truncLEι {f : A →+* B} (hf : f.Flat) (X : DerivedCat A)
    (n : ℤ) : Function.Bijective ((homologyFunctor (ModuleCat.{u} B) n).map
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.map
        ((TStructure.t.truncLEι n).app X))) := by
  let T := totalDerivedExtensionScalars.{u, u, u} f
  let := T.commShift
  have := T.isTriangulated
  have hΔ := T.functor.map_distinguished _ (TStructure.t.triangleLEGT_distinguished n X)
  have hG (i : ℤ) (hi : i ≤ n) : IsZero ((homologyFunctor (ModuleCat.{u} B) i).obj
      (T.functor.obj ((TStructure.t.truncGT n).obj X))) :=
    isZero_homology_derivedExtensionScalars_of_flat hf
      (isZero_of_isGE ((TStructure.t.truncGT n).obj X) (n + 1) i (by lia))
  exact ⟨(ModuleCat.mono_iff_injective _).mp
      ((HomologySequence.mono_homologyMap_mor₁_iff _ hΔ (n - 1) n (by lia)).mpr
        ((hG (n - 1) (by lia)).eq_of_src _ _)),
    (ModuleCat.epi_iff_surjective _).mp
      ((HomologySequence.epi_homologyMap_mor₁_iff _ hΔ n).mpr ((hG n le_rfl).eq_of_tgt _ _))⟩

/-- The truncation at `n` does not change `Hⁿ(X)`. -/
private theorem bijective_homologyMap_truncLEι (X : DerivedCat A) (n : ℤ) :
    Function.Bijective ((homologyFunctor (ModuleCat.{u} A) n).map
      ((TStructure.t.truncLEι n).app X)) := by
  have := DerivedCategory.isIso_homologyMap_truncLEι_app n n le_rfl X
  exact ConcreteCategory.bijective_of_isIso _

variable [Algebra A B] (M : Submonoid A) [IsLocalization M B]

include M in
private theorem flat_algebraMap : (algebraMap A B).Flat :=
  RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B M)

private theorem exists_smul_eq_extendClass_of_isLE (X : DerivedCat A) (n : ℤ) [X.IsLE n]
    (w : (homologyFunctor (ModuleCat.{u} B) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj X)) :
    ∃ (s : M) (x : (homologyFunctor (ModuleCat.{u} A) n).obj X),
      algebraMap A B s • w = extendClass (algebraMap A B) X n x := by
  have hw := (span_range_extendClass_eq_top (algebraMap A B) X n).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, rfl⟩ := hw
    exact ⟨1, x, by simp⟩
  | zero => exact ⟨1, 0, by simp⟩
  | add w w' _ _ h h' =>
    obtain ⟨s, x, hx⟩ := h
    obtain ⟨s', x', hx'⟩ := h'
    refine ⟨s' * s, (s' : A) • x + (s : A) • x', ?_⟩
    rw [map_add, map_smulₛₗ, map_smulₛₗ, ← hx, ← hx', smul_smul, smul_smul, smul_add,
      Submonoid.coe_mul, map_mul, mul_comm (algebraMap A B s)]
  | smul k w _ h =>
    obtain ⟨s, x, hx⟩ := h
    obtain ⟨⟨r, t⟩, hk⟩ := IsLocalization.surj M k
    refine ⟨t * s, r • x, ?_⟩
    rw [map_smulₛₗ, ← hx, ← hk, smul_smul, smul_smul, Submonoid.coe_mul, map_mul]
    ring_nf

/-- Every element of `Hⁿ(X ⊗ᴸ_A B)`, for a localization `B` of `A` at `M`, has a multiple `x ⊗ 1` by
an element of `M`. -/
theorem exists_smul_eq_extendClass (X : DerivedCat A) (n : ℤ)
    (w : (homologyFunctor (ModuleCat.{u} B) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap A B)).functor.obj X)) :
    ∃ (s : M) (x : (homologyFunctor (ModuleCat.{u} A) n).obj X),
      algebraMap A B s • w = extendClass (algebraMap A B) X n x := by
  obtain ⟨w', rfl⟩ := (bijective_homologyMap_map_truncLEι (flat_algebraMap (B := B) M) X n).2 w
  obtain ⟨s, x, hx⟩ := exists_smul_eq_extendClass_of_isLE M _ n w'
  exact ⟨s, _, (map_smul _ _ _).symm.trans ((congrArg _ hx).trans
    (extendClass_naturality (algebraMap A B) ((TStructure.t.truncLEι n).app X) n x))⟩

private theorem exists_smul_eq_zero_of_isLE (X : DerivedCat A) (n : ℤ) [X.IsLE n]
    {y : (homologyFunctor (ModuleCat.{u} A) n).obj X}
    (h : extendClass (algebraMap A B) X n y = 0) : ∃ s : M, s • y = 0 := by
  let H := (homologyFunctor (ModuleCat.{u} A) n).obj X
  let μ : H →ₛₗ[algebraMap A B] ModuleCat.of B (B ⊗[A] H) :=
    { TensorProduct.mk A B H 1 with
      map_smul' := fun r y ↦ ((TensorProduct.mk A B H 1).map_smul r y).trans
        (algebraMap_smul B r _).symm }
  obtain ⟨b, hb⟩ := exists_linearMap_extendClass_eq (algebraMap A B) X n μ
  exact (IsLocalizedModule.eq_zero_iff M (TensorProduct.mk A B H 1)).mp
    ((hb y).symm.trans ((congrArg b h).trans (map_zero b)))

/-- An element `y` of `Hⁿ(X)` with `y ⊗ 1 = 0` in `Hⁿ(X ⊗ᴸ_A B)`, for a localization `B` of `A` at
`M`, is annihilated by an element of `M`. -/
theorem exists_smul_eq_zero_of_extendClass_eq_zero (X : DerivedCat A) (n : ℤ)
    {y : (homologyFunctor (ModuleCat.{u} A) n).obj X}
    (h : extendClass (algebraMap A B) X n y = 0) : ∃ s : M, s • y = 0 := by
  let ι := (TStructure.t.truncLEι n).app X
  obtain ⟨y', rfl⟩ := (bijective_homologyMap_truncLEι X n).2 y
  obtain ⟨s, hs⟩ := exists_smul_eq_zero_of_isLE (B := B) M _ n (y := y')
    ((bijective_homologyMap_map_truncLEι (flat_algebraMap (B := B) M) X n).1
      ((extendClass_naturality (algebraMap A B) ι n y').trans (h.trans (map_zero _).symm)))
  exact ⟨s, (map_smul ((homologyFunctor (ModuleCat.{u} A) n).map ι).hom (s : A) y').symm.trans
    ((congrArg _ hs).trans (map_zero _))⟩

end RingTheory.TorProducts
