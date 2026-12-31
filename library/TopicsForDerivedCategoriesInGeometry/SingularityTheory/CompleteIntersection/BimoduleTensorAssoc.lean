/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorAssocShift
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorLeftAction
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBimodule

/-!
# Composition of bimodules and associativity of the tensor product over the right action

Let `A`, `B`, `C` be commutative algebras over a commutative ring `k`, with `C` flat over `k`.  For
an object `P` of `D(A ⊗[k] B)` and an object `Q` of `D(B ⊗[k] C)`, seen as complexes of bimodules,
this file defines the derived tensor product `P ⊗ᴸ_B Q` as an object of `D(A ⊗[k] C)`, and it
constructs the isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` in `D(A)`, natural in `P`, `Q`
and the object `M` of `D(C)` and compatible with the shifts of `P`.  For `A = B = C = R` the tensor
product with `M` is the functor `bimoduleTensor` of [Lan26l, Notation 4.1].

## Main definitions

* `DCAG.CompleteIntersection.algebraTensor`: the functor `(P, M) ↦ P ⊗ᴸ_B M`.
* `DCAG.CompleteIntersection.bimoduleComposition`: the functor `(P, Q) ↦ P ⊗ᴸ_B Q`.
* `DCAG.CompleteIntersection.algebraTensorAssocIso`: the associativity isomorphism.
* `DCAG.CompleteIntersection.bimoduleTensorAssocIso`: the case `A = B = C = R`.

## Main results

* `DCAG.CompleteIntersection.isPushout_tripleTensor`: `A ⊗[k] B ⊗[k] C` is the pushout of
  `A ⊗[k] B` and `B ⊗[k] C` over `B`.
* `DCAG.CompleteIntersection.instCommShiftAlgebraTensorAssocIsoLeftHom`: the associativity
  isomorphism commutes with the shifts of `P`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CochainComplex.ExtendScalars

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k A B C : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing C] [Algebra k A]
  [Algebra k B] [Algebra k C]

set_option quotPrecheck false in
/-- The first inclusion `X → X ⊗[k] Y`. -/
local notation "inl" X:arg Y:arg =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := X) (B := Y)).toRingHom

set_option quotPrecheck false in
/-- The second inclusion `Y → X ⊗[k] Y`. -/
local notation "inr" X:arg Y:arg =>
  (Algebra.TensorProduct.includeRight (R := k) (A := X) (B := Y)).toRingHom

/-! ### The triple tensor product -/

/-- The homomorphism `A ⊗[k] B → A ⊗[k] B ⊗[k] C`, `a ⊗ b ↦ a ⊗ b ⊗ 1`. -/
def tripleLeft : A ⊗[k] B →ₐ[k] A ⊗[k] (B ⊗[k] C) :=
  Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft

/-- The homomorphism `B ⊗[k] C → A ⊗[k] B ⊗[k] C`, `b ⊗ c ↦ 1 ⊗ b ⊗ c`. -/
def tripleRight : B ⊗[k] C →ₐ[k] A ⊗[k] (B ⊗[k] C) :=
  Algebra.TensorProduct.includeRight

/-- The homomorphism `A ⊗[k] C → A ⊗[k] B ⊗[k] C`, `a ⊗ c ↦ a ⊗ 1 ⊗ c`. -/
def tripleOuter : A ⊗[k] C →ₐ[k] A ⊗[k] (B ⊗[k] C) :=
  Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight

/-- The homomorphism `tripleLeft` from `A ⊗[k] B` to `A ⊗[k] B ⊗[k] C` sends `a ⊗ b` to
`a ⊗ b ⊗ 1`. -/
@[simp]
lemma tripleLeft_tmul (a : A) (b : B) : tripleLeft k A B C (a ⊗ₜ[k] b) = a ⊗ₜ[k] (b ⊗ₜ[k] 1) :=
  rfl

/-- The homomorphism `tripleRight` from `B ⊗[k] C` to `A ⊗[k] B ⊗[k] C` sends `x` to `1 ⊗ x`. -/
@[simp]
lemma tripleRight_apply (x : B ⊗[k] C) : tripleRight k A B C x = 1 ⊗ₜ[k] x :=
  rfl

/-- The homomorphism `tripleRight` is the inclusion of the second factor of `A ⊗[k] (B ⊗[k] C)`. -/
lemma tripleRight_eq_includeRight :
    tripleRight k A B C = Algebra.TensorProduct.includeRight :=
  rfl

/-- The homomorphism `tripleOuter` from `A ⊗[k] C` to `A ⊗[k] B ⊗[k] C` sends `a ⊗ c` to
`a ⊗ 1 ⊗ c`. -/
@[simp]
lemma tripleOuter_tmul (a : A) (c : C) : tripleOuter k A B C (a ⊗ₜ[k] c) = a ⊗ₜ[k] (1 ⊗ₜ[k] c) :=
  rfl

/-- The homomorphisms from `A` to `A ⊗[k] B ⊗[k] C` through `A ⊗[k] B` and through `A ⊗[k] C`
agree. -/
lemma tripleLeft_comp_includeLeft :
    (tripleLeft k A B C).toRingHom.comp (inl A B) =
      (tripleOuter k A B C).toRingHom.comp (inl A C) := by
  ext a
  simp

/-- The homomorphisms from `C` to `A ⊗[k] B ⊗[k] C` through `A ⊗[k] C` and through `B ⊗[k] C`
agree. -/
lemma tripleOuter_comp_includeRight :
    (tripleOuter k A B C).toRingHom.comp (inr A C) =
      (tripleRight k A B C).toRingHom.comp (inr B C) := by
  ext c
  simp

/-- The homomorphisms from `B` to `A ⊗[k] B ⊗[k] C` through `B ⊗[k] C` and through `A ⊗[k] B`
agree. -/
lemma tripleRight_comp_includeLeft :
    (tripleRight k A B C).toRingHom.comp (inl B C) =
      (tripleLeft k A B C).toRingHom.comp (inr A B) := by
  ext b
  simp

/-- The ring `A ⊗[k] B ⊗[k] C` is the pushout of `A ⊗[k] B` and `B ⊗[k] C` over `B`. -/
lemma isPushout_tripleTensor :
    IsPushout (CommRingCat.ofHom (inl B C)) (CommRingCat.ofHom (inr A B))
      (CommRingCat.ofHom (tripleRight k A B C).toRingHom)
      (CommRingCat.ofHom (tripleLeft k A B C).toRingHom) := by
  have h₁ : CommRingCat.ofHom (algebraMap k B) ≫ CommRingCat.ofHom (inl B C) =
      CommRingCat.ofHom (algebraMap k (B ⊗[k] C)) := rfl
  have h₂ : CommRingCat.ofHom (inl A B) ≫ CommRingCat.ofHom (tripleLeft k A B C).toRingHom =
      CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := k)) := by
    ext a
    simp [tripleLeft, Algebra.TensorProduct.one_def]
  refine IsPushout.of_left (h₁₁ := CommRingCat.ofHom (algebraMap k B))
    (v₁₁ := CommRingCat.ofHom (algebraMap k A)) (h₂₁ := CommRingCat.ofHom (inl A B)) ?_ ?_
      (CommRingCat.isPushout_tensorProduct k A B).flip
  · rw [h₁, h₂]
    exact (CommRingCat.isPushout_tensorProduct k A (B ⊗[k] C)).flip
  · exact CommRingCat.hom_ext (tripleRight_comp_includeLeft k A B C)

/-- If `C` is flat over `k`, then `B ⊗[k] C` is flat over `B`. -/
lemma flat_includeLeft [Module.Flat k C] : (inl B C).Flat :=
  RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat B (B ⊗[k] C)))

/-- If `C` is flat over `k`, the homomorphism `A ⊗[k] B → A ⊗[k] B ⊗[k] C`, `a ⊗ b ↦ a ⊗ b ⊗ 1`, is
flat. -/
lemma flat_tripleLeft [Module.Flat k C] : (tripleLeft k A B C).toRingHom.Flat :=
  MorphismProperty.of_isPushout (P := CommRingCat.flat) (isPushout_tripleTensor k A B C).flip
    (flat_includeLeft k B C)

/-- If `A` is flat over `k`, the homomorphism `B ⊗[k] C → A ⊗[k] B ⊗[k] C`, `b ⊗ c ↦ 1 ⊗ b ⊗ c`, is
flat. -/
lemma flat_tripleRight [Module.Flat k A] : (tripleRight k A B C).toRingHom.Flat :=
  MorphismProperty.of_isPushout (P := CommRingCat.flat)
    (CommRingCat.isPushout_tensorProduct k A (B ⊗[k] C)).flip
      (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-! ### Derived tensor products -/

/-- The derived tensor product `(P, M) ↦ P ⊗ᴸ_B M` from `D(A ⊗[k] B) × D(B)` to `D(A)`.  An
abbreviation, so that the compatibility of `derivedRestrictTensor` with the shifts in both variables
applies. -/
abbrev algebraTensor :
    DerivedCategory (ModuleCat.{u} (A ⊗[k] B)) ⥤ DerivedCategory (ModuleCat.{u} B) ⥤
      DerivedCategory (ModuleCat.{u} A) :=
  derivedRestrictTensor (inl A B) (inr A B)

/-- The derived tensor product `P ⊗ᴸ_B Q` of bimodules, from `D(A ⊗[k] B) × D(B ⊗[k] C)` to
`D(A ⊗[k] C)`: the derived tensor product over `A ⊗[k] B ⊗[k] C` of the derived extensions of
scalars of `P` along `a ⊗ b ↦ a ⊗ b ⊗ 1` and of `Q` along `b ⊗ c ↦ 1 ⊗ b ⊗ c`, with scalars
restricted along `a ⊗ c ↦ a ⊗ 1 ⊗ c`.  An abbreviation, so that the compatibility of
`derivedBimoduleComp` with the shifts in both variables applies. -/
abbrev bimoduleComposition :
    DerivedCategory (ModuleCat.{u} (A ⊗[k] B)) ⥤ DerivedCategory (ModuleCat.{u} (B ⊗[k] C)) ⥤
      DerivedCategory (ModuleCat.{u} (A ⊗[k] C)) :=
  derivedBimoduleComp (tripleOuter k A B C).toRingHom (tripleLeft k A B C).toRingHom
    (tripleRight k A B C).toRingHom

/-- For complexes `P` of `A ⊗[k] B`-modules and `Q` of `B ⊗[k] C`-modules, the isomorphism of
complexes of `A`-modules from `P ⊗_B Q`, formed with the left action of `B` on `Q`, to the underived
composition `bimoduleComp` of `P` and `Q`, restricted to `A`.  It sends `x ⊗ y` to
`(1 ⊗ x) ⊗ (1 ⊗ y)`. -/
def bimoduleCompositionComplexIso (P : CochainComplex (ModuleCat.{u} (A ⊗[k] B)) ℤ)
    (Q : CochainComplex (ModuleCat.{u} (B ⊗[k] C)) ℤ) :
    restrictTensor (inl A B) (inr A B) P (((ModuleCat.restrictScalars.{u, u, u}
        (inl B C)).mapHomologicalComplex (ComplexShape.up ℤ)).obj Q) ≅
      ((ModuleCat.restrictScalars.{u, u, u} (inl A C)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (((bimoduleComp (tripleOuter k A B C).toRingHom
          (tripleLeft k A B C).toRingHom (tripleRight k A B C).toRingHom).obj P).obj Q) :=
  restrictTensorLeftActionIso (isPushout_tripleTensor k A B C)
    (tripleLeft_comp_includeLeft k A B C) P Q

/-- **Associativity of the derived tensor product.**  For `C` flat over `k`, the isomorphism
`P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` in `D(A)`, natural in the objects `P` of `D(A ⊗[k] B)`, `Q`
of `D(B ⊗[k] C)` and `M` of `D(C)`. -/
def algebraTensorAssocIso [Module.Flat k C] :
    bifunctorComp₂₃ (algebraTensor k A B) (algebraTensor k B C) ≅
      bifunctorComp₁₂ (bimoduleComposition k A B C) (algebraTensor k A C) :=
  derivedRestrictTensorAssocIso (isPushout_tripleTensor k A B C)
    (tripleLeft_comp_includeLeft k A B C) (tripleOuter_comp_includeRight k A B C)
      (flat_includeLeft k B C)

variable {B C} in
/-- For objects `Q` of `D(B ⊗[k] C)` and `M` of `D(C)`, the associativity isomorphism
`P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` as an isomorphism of functors of `P`. -/
def algebraTensorAssocIsoLeft [Module.Flat k C] (Q : DerivedCategory (ModuleCat.{u} (B ⊗[k] C)))
    (M : DerivedCategory (ModuleCat.{u} C)) :
    (algebraTensor k A B).flip.obj (((algebraTensor k B C).obj Q).obj M) ≅
      (bimoduleComposition k A B C).flip.obj Q ⋙ (algebraTensor k A C).flip.obj M :=
  derivedRestrictTensorAssocIsoLeft (isPushout_tripleTensor k A B C)
    (tripleLeft_comp_includeLeft k A B C) (tripleOuter_comp_includeRight k A B C)
      (flat_includeLeft k B C) Q M

variable {B C} in
/-- For `C` flat over `k` and fixed `Q` and `M`, the isomorphism `algebraTensorAssocIsoLeft` at `P`
is the associativity isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M`. -/
lemma algebraTensorAssocIsoLeft_hom_app [Module.Flat k C]
    (P : DerivedCategory (ModuleCat.{u} (A ⊗[k] B)))
    (Q : DerivedCategory (ModuleCat.{u} (B ⊗[k] C))) (M : DerivedCategory (ModuleCat.{u} C)) :
    (algebraTensorAssocIsoLeft k A Q M).hom.app P =
      (((algebraTensorAssocIso k A B C).hom.app P).app Q).app M :=
  rfl

/-- The associativity isomorphism `P ⊗ᴸ_B (Q ⊗ᴸ_C M) ≅ (P ⊗ᴸ_B Q) ⊗ᴸ_C M` commutes with the shifts
of `P`. -/
instance instCommShiftAlgebraTensorAssocIsoLeftHom [Module.Flat k C]
    (Q : DerivedCategory (ModuleCat.{u} (B ⊗[k] C))) (M : DerivedCategory (ModuleCat.{u} C)) :
    NatTrans.CommShift (algebraTensorAssocIsoLeft k A Q M).hom ℤ :=
  instCommShiftDerivedRestrictTensorAssocIsoLeftHom (isPushout_tripleTensor k A B C)
    (tripleLeft_comp_includeLeft k A B C) (tripleOuter_comp_includeRight k A B C)
      (flat_includeLeft k B C)

/-- **Associativity of the tensor product over the right action.**  For a flat commutative
`k`-algebra `R`, objects `P` and `Q` of `D(R ⊗[k] R)` and an object `M` of `D(R)`, the isomorphism
`P ⊗ᴸ_R (Q ⊗ᴸ_R M) ≅ (P ⊗ᴸ_R Q) ⊗ᴸ_R M`, natural in `P`, `Q` and `M`. -/
def bimoduleTensorAssocIso (R : Type u) [CommRing R] [Algebra k R] [Module.Flat k R] :
    bifunctorComp₂₃ (bimoduleTensor k R) (bimoduleTensor k R) ≅
      bifunctorComp₁₂ (bimoduleComposition k R R R) (bimoduleTensor k R) :=
  algebraTensorAssocIso k R R R

end DCAG.CompleteIntersection
