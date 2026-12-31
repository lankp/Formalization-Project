/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductFlatModule
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.CechFormula.Flatness
import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
import Preliminaries.MoreOnAlgebra.Tor.CohomologyProduct

/-!
# Products with a free generator of the cohomology

Let `A` be a commutative ring and `B` an object of `D(A)`.  A class `b` in `H⁰(B)` is a *free
generator* of `B` if there is an isomorphism from `A` in degree zero to `B` that sends `1` to `b`.
Then `e ↦ e · b` is a bijection from `Hⁿ(X)` to `Hⁿ(X ⊗ᴸ B)` for every `X` in `D(A)` with
Noetherian `Hⁿ(X)`.  Derived extension of scalars preserves free generators.

## Main definitions

* `RingTheory.TorProducts.IsFreeGenerator`: the notion.

## Main results

* `RingTheory.TorProducts.bijective_product_of_isFreeGenerator`: the bijection above.
* `RingTheory.TorProducts.IsFreeGenerator.extendClass`: derived extension of scalars.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 068G, 06XS and 0GMT.

## Tags

derived tensor product, cup product, extension of scalars
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct DerivedCategory
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open RingTheory.TorIndependence (totalDerivedExtensionScalarsAdjunction)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace RingTheory.TorProducts

section Generator

variable {A : Type u} [CommRing A]

/-- The class of `1` in the cohomology of `A` placed in degree zero. -/
def unitClass (A : Type u) [CommRing A] : (homologyFunctor (ModuleCat.{u} A) 0).obj
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.app (ModuleCat.of A A) (1 : A)

/-- Every class in the cohomology of `A` placed in degree zero is a multiple of the class of
`1`. -/
theorem exists_smul_unitClass_eq (x : (homologyFunctor (ModuleCat.{u} A) 0).obj
    ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))) :
    ∃ a : A, a • unitClass A = x := by
  let σ : (homologyFunctor (ModuleCat.{u} A) 0).obj
      ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅ ModuleCat.of A A :=
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).app (ModuleCat.of A A)
  let a : A := σ.hom x
  refine ⟨a, (map_smul σ.inv.hom a (1 : A)).symm.trans ?_⟩
  exact (congrArg σ.inv.hom (mul_one a)).trans congr($(σ.hom_inv_id) x)

/-- The class `b` in `H⁰(B)` is a **free generator** of `B`: there is an isomorphism from `A` in
degree zero to `B` that sends `1` to `b`. -/
def IsFreeGenerator {B : DerivedCat A} (b : (homologyFunctor (ModuleCat.{u} A) 0).obj B) : Prop :=
  ∃ e : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ≅ B,
    (homologyFunctor (ModuleCat.{u} A) 0).map e.hom (unitClass A) = b

/-- An isomorphism sends free generators to free generators. -/
theorem IsFreeGenerator.map_iso {B B' : DerivedCat A}
    {b : (homologyFunctor (ModuleCat.{u} A) 0).obj B} (hb : IsFreeGenerator b) (e : B ≅ B') :
    IsFreeGenerator ((homologyFunctor (ModuleCat.{u} A) 0).map e.hom b) := by
  obtain ⟨e', rfl⟩ := hb
  exact ⟨e' ≪≫ e, congr($((homologyFunctor (ModuleCat.{u} A) 0).map_comp e'.hom e.hom)
    (unitClass A))⟩

/-- A morphism from `A` in degree zero is determined by the image of the class of `1`. -/
theorem hom_ext_unitClass {B : DerivedCat A}
    {f g : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ B}
    (h : (homologyFunctor (ModuleCat.{u} A) 0).map f (unitClass A) =
      (homologyFunctor (ModuleCat.{u} A) 0).map g (unitClass A)) : f = g := by
  refine (homologyFromSingleLinearEquiv (ModuleCat.of A A) B 0 A).injective ?_
  rw [homologyFromSingleLinearEquiv_apply, homologyFromSingleLinearEquiv_apply]
  exact ModuleCat.hom_ext (LinearMap.ext_ring h)

/-- Every class in `H⁰(B)` is the image of the class of `1` under a morphism from `A` in degree
zero. -/
theorem exists_hom_map_unitClass_eq {B : DerivedCat A}
    (b : (homologyFunctor (ModuleCat.{u} A) 0).obj B) :
    ∃ f : (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ B,
      (homologyFunctor (ModuleCat.{u} A) 0).map f (unitClass A) = b := by
  obtain ⟨f, hf⟩ := (homologyFromSingleLinearEquiv (ModuleCat.of A A) B 0 A).surjective
    (ModuleCat.ofHom (LinearMap.toSpanSingleton A _ b))
  rw [homologyFromSingleLinearEquiv_apply] at hf
  exact ⟨f, congr($hf (1 : A)).trans (one_smul A b)⟩

/-- A free generator of `M` is one of `M` placed in degree zero. -/
theorem isFreeGenerator_single {M : ModuleCat.{u} A} (e : A ≃ₗ[A] M) :
    IsFreeGenerator ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.app M (e 1)) :=
  ⟨(singleFunctor (ModuleCat.{u} A) 0).mapIso e.toModuleIso,
    congr($((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).inv.naturality
      e.toModuleIso.hom) (1 : A)).symm⟩

/-- The product is the value of AxiomMath's `cohomologyTensorProduct` at a pure tensor. -/
theorem product_apply (X B : DerivedCat A) (i j : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} A) i).obj X)
    (b : (homologyFunctor (ModuleCat.{u} A) j).obj B) :
    product X B i j x b = (cohomologyTensorProduct X B i j).map (x ⊗ₜ[A] b) :=
  rfl

/-- The product is natural in both factors. -/
theorem map_product {X X' B B' : DerivedCat A} (f : X ⟶ X') (g : B ⟶ B') (i j : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} A) i).obj X)
    (b : (homologyFunctor (ModuleCat.{u} A) j).obj B) :
    (homologyFunctor (ModuleCat.{u} A) (i + j)).map
        (((canonicalDerivedTensorProductFunctor A).map f).app B ≫
          ((canonicalDerivedTensorProductFunctor A).obj X').map g) (product X B i j x b) =
      product X' B' i j ((homologyFunctor (ModuleCat.{u} A) i).map f x)
        ((homologyFunctor (ModuleCat.{u} A) j).map g b) :=
  congr($(cohomologyTensorProduct_naturality f g i j) (x ⊗ₜ[A] b)).symm

/-- Every class in the cohomology of `X ⊗ᴸ A` is the product of one of `X` with the class of `1`. -/
private theorem surjective_product_unitClass (X : DerivedCat A) (n : ℤ) :
    Function.Surjective ((product X ((singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      n 0).flip (unitClass A)) := fun y ↦ by
  let S := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let p := (product X S n 0).flip (unitClass A)
  obtain ⟨t, rfl⟩ := surjective_cohomologyTensorProduct_single_of_flat X (ModuleCat.of A A) n y
  induction t using TensorProduct.inductionOn with
  | tmul x a =>
    obtain ⟨c, rfl⟩ := exists_smul_unitClass_eq a
    exact ⟨c • x, congrArg (cohomologyTensorProduct X S n 0).map (smul_tmul c x (unitClass A))⟩
  | add s t hs ht =>
    obtain ⟨x, hx⟩ := hs
    obtain ⟨y, hy⟩ := ht
    exact ⟨x + y, (map_add p x y).trans ((congrArg₂ (· + ·) hx hy).trans
      (map_add (cohomologyTensorProduct X S n 0).map.hom s t).symm)⟩

/-- **The product with a free generator is bijective**: if `b` is a free generator of `B`, then
`e ↦ e · b` is a bijection from `Hⁿ(X)` to `Hⁿ(X ⊗ᴸ B)`, for `Hⁿ(X)` Noetherian. -/
theorem bijective_product_of_isFreeGenerator (X : DerivedCat A) (n : ℤ)
    [IsNoetherian A ((homologyFunctor (ModuleCat.{u} A) n).obj X)] {B : DerivedCat A}
    {b : (homologyFunctor (ModuleCat.{u} A) 0).obj B} (hb : IsFreeGenerator b) :
    Function.Bijective fun x ↦ product X B n 0 x b := by
  obtain ⟨e, rfl⟩ := hb
  let S := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let p := (product X S n 0).flip (unitClass A)
  have hp : Function.Surjective p := surjective_product_unitClass X n
  let c : (homologyFunctor (ModuleCat.{u} A) (n + 0)).obj
      (((canonicalDerivedTensorProductFunctor A).obj X).obj S) ≅
      (homologyFunctor (ModuleCat.{u} A) n).obj X :=
    (homologyFunctor (ModuleCat.{u} A) (n + 0)).mapIso (derivedTensorProductCommIso X S) ≪≫
      DCAG.LocalCohomology.CechFormula.flatTensorHomologyIso.{u, u}
        (canonicalDerivedTensorProduct A).toGeneral (ModuleCat.of A A) X (n + 0) ≪≫
      λ_ _ ≪≫ eqToIso (by rw [add_zero])
  have hpi : Function.Bijective p := by
    refine ⟨?_, hp⟩
    have := IsNoetherian.injective_of_surjective_endomorphism (c.hom.hom ∘ₗ p)
      (((ConcreteCategory.isIso_iff_bijective c.hom).mp inferInstance).2.comp hp)
    exact Function.Injective.of_comp (f := c.hom.hom) this
  have he : IsIso ((homologyFunctor (ModuleCat.{u} A) (n + 0)).map
      (((canonicalDerivedTensorProductFunctor A).map (𝟙 X)).app S ≫
        ((canonicalDerivedTensorProductFunctor A).obj X).map e.hom)) := inferInstance
  convert ((ConcreteCategory.isIso_iff_bijective _).mp he).comp hpi using 1
  funext x
  refine Eq.symm ((map_product (𝟙 X) e.hom n 0 x (unitClass A)).trans ?_)
  exact congr(product X B n 0
    ($((homologyFunctor (ModuleCat.{u} A) n).map_id X) x)
      ((homologyFunctor (ModuleCat.{u} A) 0).map e.hom (unitClass A)))

end Generator

section Extension

variable {R A : Type u} [CommRing R] [CommRing A] (f : R →+* A)

/-- A morphism `g` out of `X ⊗ᴸ_R A` acts on the classes `x ⊗ 1` through its adjoint. -/
theorem map_extendClass (X : DerivedCat R) (i : ℤ) {Z : DerivedCat A}
    (g : (totalDerivedExtensionScalars.{u, u, u} f).functor.obj X ⟶ Z)
    (x : (homologyFunctor (ModuleCat.{u} R) i).obj X) :
    (homologyFunctor (ModuleCat.{u} A) i).map g (extendClass f X i x) =
      ((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso i).hom.app Z
        ((homologyFunctor (ModuleCat.{u} R) i).map
          ((totalDerivedExtensionScalarsAdjunction f).homEquiv X Z g) x) := by
  let σ := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso i
  rw [Adjunction.homEquiv_unit, Functor.map_comp]
  exact congr($(σ.hom.naturality g)
    ((homologyFunctor (ModuleCat.{u} R) i).map
      ((totalDerivedExtensionScalarsAdjunction f).unit.app X) x)).symm

/-- The map `x ↦ x ⊗ 1` is natural. -/
theorem extendClass_naturality {X Y : DerivedCat R} (g : X ⟶ Y) (i : ℤ)
    (x : (homologyFunctor (ModuleCat.{u} R) i).obj X) :
    (homologyFunctor (ModuleCat.{u} A) i).map
        ((totalDerivedExtensionScalars.{u, u, u} f).functor.map g) (extendClass f X i x) =
      extendClass f Y i ((homologyFunctor (ModuleCat.{u} R) i).map g x) := by
  rw [map_extendClass]
  have h := (totalDerivedExtensionScalarsAdjunction f).homEquiv_naturality_left g (𝟙 _)
  rw [Category.comp_id, Adjunction.homEquiv_id] at h
  rw [h]
  exact congrArg (((ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso
    i).hom.app _) (ConcreteCategory.congr_hom ((homologyFunctor _ i).map_comp _ _) x)

/-- Morphisms out of `R[0] ⊗ᴸ_R A` are determined by the image of `1 ⊗ 1`. -/
private theorem hom_ext_extendClass_unitClass {Z : DerivedCat A}
    {g g' : (totalDerivedExtensionScalars.{u, u, u} f).functor.obj
      ((singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ⟶ Z}
    (h : (homologyFunctor (ModuleCat.{u} A) 0).map g (extendClass f _ 0 (unitClass R)) =
      (homologyFunctor (ModuleCat.{u} A) 0).map g' (extendClass f _ 0 (unitClass R))) : g = g' := by
  rw [map_extendClass, map_extendClass] at h
  exact ((totalDerivedExtensionScalarsAdjunction f).homEquiv _ _).injective (hom_ext_unitClass
    (((ConcreteCategory.isIso_iff_bijective (((ModuleCat.restrictScalars.{u, u, u}
      f).mapDerivedCategoryHomologyFunctorIso 0).hom.app Z)).mp inferInstance).1 h))

/-- **Derived extension of scalars preserves free generators**: if `b` is a free generator of `B`
over `R`, then `b ⊗ 1` is one of `B ⊗ᴸ_R A` over `A`. -/
theorem IsFreeGenerator.extendClass {B : DerivedCat R}
    {b : (homologyFunctor (ModuleCat.{u} R) 0).obj B} (hb : IsFreeGenerator b) :
    IsFreeGenerator (extendClass f B 0 b) := by
  obtain ⟨e, rfl⟩ := hb
  let D := (totalDerivedExtensionScalars.{u, u, u} f).functor
  let adj := totalDerivedExtensionScalarsAdjunction f
  let SR := (singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)
  let SA := (singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let σ := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategoryHomologyFunctorIso 0
  obtain ⟨h, hh⟩ := exists_hom_map_unitClass_eq (TorProducts.extendClass f SR 0 (unitClass R))
  obtain ⟨g₀, hg₀⟩ := exists_hom_map_unitClass_eq
    (B := (ModuleCat.restrictScalars.{u, u, u} f).mapDerivedCategory.obj SA)
      (σ.inv.app SA (unitClass A))
  let g : D.obj SR ⟶ SA := (adj.homEquiv _ _).symm g₀
  have hg : (homologyFunctor (ModuleCat.{u} A) 0).map g
      (TorProducts.extendClass f SR 0 (unitClass R)) = unitClass A := by
    rw [map_extendClass]
    refine (congrArg (fun q ↦ σ.hom.app SA ((homologyFunctor (ModuleCat.{u} R) 0).map q
      (unitClass R))) ((adj.homEquiv _ _).apply_symm_apply g₀)).trans ?_
    exact (congrArg (σ.hom.app SA) hg₀).trans congr($(σ.inv_hom_id_app SA) (unitClass A))
  let E : SA ≅ D.obj SR := ⟨h, g,
    hom_ext_unitClass (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact (congrArg _ hh).trans hg),
    hom_ext_extendClass_unitClass f (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact (congrArg _ hg).trans hh)⟩
  have hE : IsFreeGenerator (TorProducts.extendClass f SR 0 (unitClass R)) := ⟨E, hh⟩
  rw [← extendClass_naturality]
  exact hE.map_iso (D.mapIso e)

end Extension

end RingTheory.TorProducts
