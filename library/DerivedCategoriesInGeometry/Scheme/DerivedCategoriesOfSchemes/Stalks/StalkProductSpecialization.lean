/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkSpecialization
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance

import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductFlatModule
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkTensorNaturality
import Preliminaries.DerivedCategories.CyclesToObject
import Preliminaries.SheavesOfModules.ExtensionByZeroStalk
import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk

/-!
# Products of classes in derived stalks and specialization

Let `x` be a generalization of a point `y` of a scheme `W`.  For objects `E` and `F` of `D(𝒪_W)` the
product of cohomology classes is a map `Hⁿ(E_y) × H⁰(F_y) → Hⁿ((E ⊗ᴸ F)_y)` ([Stacks, Tag 068G]).
It is compatible with the maps `Hⁿ(E_y) → Hⁿ(E_x)` up to a factor in `𝒪_{W,x}` that depends neither
on the objects nor on the classes.

## Main definitions

* `AlgebraicGeometry.Scheme.derivedStalkProduct`: the product on the stalks.

## Main results

* `AlgebraicGeometry.Scheme.exists_derivedStalkSpecialization_product_eq`: the compatibility.

## Implementation notes

The factor is `1`, which is not needed here.  The proof represents the classes by morphisms from
extensions by zero of `𝒪_U` for open neighbourhoods `U` of `y`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CB, 05NI and 068G.

## Tags

derived tensor product, stalk, specialization, cup product
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace RingTheory.TorProducts
  CochainComplex.DerivedTensor
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} {x y : W}

/-- The product `Hⁿ(E_y) × H⁰(F_y) → Hⁿ((E ⊗ᴸ F)_y)` on the stalks at `y`. -/
def derivedStalkProduct (y : W) (E F : DerivedCategory W.Modules) (n : ℤ) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).obj ((derivedStalkFunctor y).obj E)
      →ₗ[W.presheaf.stalk y]
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) 0).obj ((derivedStalkFunctor y).obj F)
      →ₗ[W.presheaf.stalk y]
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).obj ((derivedStalkFunctor y).obj
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj E).obj F)) :=
  (product _ _ n 0).compr₂ ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).map
    (derivedStalkTensorIso W y E F).inv).hom

/-- The product on the stalks is natural in both factors. -/
theorem derivedStalkProduct_map {E E' F F' : DerivedCategory W.Modules} (φ : E ⟶ E') (ψ : F ⟶ F')
    (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj E))
    (f : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) 0).obj
      ((derivedStalkFunctor y).obj F)) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).map ((derivedStalkFunctor y).map
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).map φ).app F ≫
          ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj E').map ψ))
      (derivedStalkProduct y E F n e f) =
    derivedStalkProduct y E' F' n
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).map ((derivedStalkFunctor y).map φ)
        e)
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) 0).map ((derivedStalkFunctor y).map ψ)
        f) := by
  have h₁ := (CommSq.mk (derivedStalkTensorIso_hom_naturality W y φ ψ).symm).horiz_inv.w
  let H := homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)
  have h₂ := map_product ((derivedStalkFunctor y).map φ) ((derivedStalkFunctor y).map ψ) n 0 e f
  exact congr($(H.map_comp _ _) _).symm.trans (congr(H.map $h₁ _).trans
    (congr($(H.map_comp _ _) _).trans congr(H.map (derivedStalkTensorIso W y E' F').inv $h₂)))

/-- The element `1` of the stalk of the structure sheaf. -/
private def one (y : W) : (modulesStalkFunctor W y).obj (unitModule W) :=
  (unitModule W).presheaf.germ ⊤ y trivial (1 : W.ringCatSheaf.obj.obj (.op ⊤))

private theorem stalkSpecialization_one (h : x ⤳ y) :
    (unitModule W).stalkSpecialization h (one y) = one x :=
  TopCat.Presheaf.germ_stalkSpecializes_apply (unitModule W).presheaf (U := ⊤) (y := y)
    trivial h (1 : W.ringCatSheaf.obj.obj (.op ⊤))

private theorem exists_smul_one_eq (b : (modulesStalkFunctor W y).obj (unitModule W)) :
    ∃ a : W.presheaf.stalk y, a • one y = b := by
  refine ⟨DCAG.Ample.unitStalkEquiv W y b, (DCAG.Ample.unitStalkEquiv W y).injective ?_⟩
  have h₁ : DCAG.Ample.unitStalkEquiv W y (one y) = 1 :=
    (DCAG.Ample.unitStalkFun_germ W y ⊤ trivial _).trans
      (map_one (W.presheaf.germ ⊤ y trivial).hom)
  exact (map_smul (DCAG.Ample.unitStalkEquiv W y) _ _).trans (by rw [h₁, smul_eq_mul, mul_one])

/-- An element of the stalk of a module `Z` at `y` is the image of an element `u` of the stalk of a
module `P` that has a morphism to the structure sheaf with `u ↦ 1` and is of rank one at `x`. -/
private theorem exists_hom_stalk_eq (h : x ⤳ y) (Z : W.Modules)
    (m : (modulesStalkFunctor W y).obj Z) :
    ∃ (P : W.Modules) (ψ : P ⟶ Z) (ε : P ⟶ unitModule W) (u : (modulesStalkFunctor W y).obj P),
      (modulesStalkFunctor W y).map ψ u = m ∧ (modulesStalkFunctor W y).map ε u = one y ∧
        IsIso ((modulesStalkFunctor W x).map ε) := by
  obtain ⟨U, hy, ψ, u, hu, hu'⟩ :=
    ExtensionByZeroModules.exists_hom_jShriek_unit_stalk_eq W.ringCatSheaf Z (y := y) m
  have := ExtensionByZeroModules.isIso_stalk_jShriekUnitToUnit U W.ringCatSheaf x
    (h.mem_open U.isOpen hy)
  have h' : Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((ExtensionByZeroModules.toAb W.ringCatSheaf).map
        (ExtensionByZeroModules.jShriekUnitToUnit U W.ringCatSheaf))) :=
    (ConcreteCategory.isIso_iff_bijective _).mp this
  exact ⟨_, ψ, ExtensionByZeroModules.jShriekUnitToUnit U W.ringCatSheaf, u, hu, hu',
    (ConcreteCategory.isIso_iff_bijective _).mpr h'⟩

/-- A property of the classes in `Hⁿ(E_y)` holds if it holds for the images of the elements `u` of
stalks of modules `P` in degree `n` that have a morphism to the structure sheaf with `u ↦ 1` and are
of rank one at `x`. -/
private theorem homology_stalk_induction (h : x ⤳ y) (E : DerivedCategory W.Modules) (n : ℤ)
    {p : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj E) → Prop}
    (hp : ∀ (P : W.Modules) (φ : (singleFunctor W.Modules n).obj P ⟶ E) (ε : P ⟶ unitModule W)
      (u : (modulesStalkFunctor W y).obj P), (modulesStalkFunctor W y).map ε u = one y →
      IsIso ((modulesStalkFunctor W x).map ε) →
      p ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).map
        ((derivedStalkFunctor y).map φ) (singleStalkClass y P n u)))
    (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj E)) : p e := by
  obtain ⟨Z, φ, hφ⟩ := exists_single_hom_epi_homology E n
  have h₁ : Function.Surjective ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).map
      ((derivedStalkFunctor y).map φ)) := by
    refine (ModuleCat.epi_iff_surjective _).mp ?_
    let α := (modulesStalkFunctor W y).mapDerivedCategoryHomologyIso n
    exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso α).app (Arrow.mk φ))).mpr
      (inferInstanceAs (Epi ((modulesStalkFunctor W y).map ((homologyFunctor _ n).map φ))))
  obtain ⟨z, hz⟩ := h₁ e
  obtain ⟨m, rfl⟩ := (singleStalkClass y Z n).surjective z
  obtain ⟨P, ψ, ε, u, rfl, hu', hε⟩ := exists_hom_stalk_eq h Z m
  have h₂ := hp P ((singleFunctor W.Modules n).map ψ ≫ φ) ε u hu' hε
  rw [Functor.map_comp, Functor.map_comp, ModuleCat.comp_apply, singleStalkClass_map, hz] at h₂
  exact h₂

/-- If `Hⁿ(X)` and `H⁰(B)` are generated by `x₀` and `b₀`, for `B` a flat module in degree zero,
then the product of `x₀` and `b₀` generates `Hⁿ(X ⊗ᴸ B)`. -/
private theorem exists_smul_product_eq {A : Type u} [CommRing A] {X B : DerivedCat A} {n : ℤ}
    {F : ModuleCat.{u} A} [Module.Flat A F] (σ : B ≅ (singleFunctor (ModuleCat.{u} A) 0).obj F)
    {x₀ : (homologyFunctor (ModuleCat.{u} A) n).obj X}
    {b₀ : (homologyFunctor (ModuleCat.{u} A) 0).obj B}
    (hx : ∀ x, ∃ a : A, a • x₀ = x) (hb : ∀ b, ∃ a : A, a • b₀ = b)
    (z : (homologyFunctor (ModuleCat.{u} A) (n + 0)).obj
      (((canonicalDerivedTensorProductFunctor A).obj X).obj B)) :
    ∃ a : A, a • product X B n 0 x₀ b₀ = z := by
  let T := (canonicalDerivedTensorProductFunctor A).obj X
  let H := homologyFunctor (ModuleCat.{u} A) (n + 0)
  obtain ⟨t, ht⟩ := surjective_cohomologyTensorProduct_single_of_flat X F n (H.map (T.map σ.hom) z)
  have hz : z = H.map (T.map σ.inv) ((cohomologyTensorProduct X _ n 0).map t) := by
    rw [ht, ← ModuleCat.comp_apply, ← H.map_comp, ← T.map_comp, σ.hom_inv_id]
    simp
  rw [hz]
  clear hz ht
  induction t using TensorProduct.inductionOn with
  | tmul x b =>
    obtain ⟨a, rfl⟩ := hx x
    obtain ⟨c, hc⟩ := hb ((homologyFunctor (ModuleCat.{u} A) 0).map σ.inv b)
    refine ⟨c * a, ?_⟩
    have h₁ : ((canonicalDerivedTensorProductFunctor A).map (𝟙 X)).app _ ≫ T.map σ.inv =
      T.map σ.inv := congr(($((canonicalDerivedTensorProductFunctor A).map_id X)).app _ ≫
        T.map σ.inv).trans (Category.id_comp _)
    have h₂ : (homologyFunctor (ModuleCat.{u} A) n).map (𝟙 X) (a • x₀) = a • x₀ :=
      congr($((homologyFunctor (ModuleCat.{u} A) n).map_id X) (a • x₀))
    refine Eq.trans ?_ (congr(H.map $h₁.symm _).trans (map_product (𝟙 X) σ.inv n 0 (a • x₀) b)).symm
    rw [h₂, ← hc]
    simp [mul_smul]
  | add s t hs ht =>
    obtain ⟨a, ha⟩ := hs
    obtain ⟨c, hc⟩ := ht
    exact ⟨a + c, by rw [add_smul, ha, hc, ← map_add, ← map_add]⟩

/-- The tensor product `𝒪[-n] ⊗ᴸ 𝒪`. -/
private abbrev oneTensor (W : Scheme.{u}) (n : ℤ) : DerivedCategory W.Modules :=
  ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj
    ((singleFunctor W.Modules n).obj (unitModule W))).obj
      ((singleFunctor W.Modules 0).obj (unitModule W))

/-- The product of the classes of `1`. -/
private def oneProduct (y : W) (n : ℤ) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).obj
      ((derivedStalkFunctor y).obj (oneTensor W n)) :=
  derivedStalkProduct y _ _ n (singleStalkClass y (unitModule W) n (one y))
    (singleStalkClass y (unitModule W) 0 (one y))

/-- The product of the classes of `1` generates the cohomology of the tensor product. -/
private theorem exists_smul_oneProduct_eq (y : W) (n : ℤ)
    (b : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).obj
      ((derivedStalkFunctor y).obj (oneTensor W n))) :
    ∃ a : W.presheaf.stalk y, a • oneProduct y n = b := by
  have : Module.Flat (W.presheaf.stalk y) ((modulesStalkFunctor W y).obj (unitModule W)) :=
    Module.Flat.of_linearEquiv (DCAG.Ample.unitStalkEquiv W y)
  have h₁ (n) (b) : ∃ a : W.presheaf.stalk y,
      a • singleStalkClass y (unitModule W) n (one y) = b := by
    obtain ⟨m, rfl⟩ := (singleStalkClass y (unitModule W) n).surjective b
    obtain ⟨a, rfl⟩ := exists_smul_one_eq m
    exact ⟨a, (map_smul _ _ _).symm⟩
  let τ := ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) (n + 0)).mapIso
    (derivedStalkTensorIso W y ((singleFunctor W.Modules n).obj (unitModule W))
      ((singleFunctor W.Modules 0).obj (unitModule W)))).toLinearEquiv
  obtain ⟨a, ha⟩ := exists_smul_product_eq
    (((modulesStalkFunctor W y).mapDerivedCategorySingleFunctor 0).app (unitModule W))
    (h₁ n) (h₁ 0) (τ b)
  refine ⟨a, τ.injective (Eq.trans ?_ ha)⟩
  exact (map_smul τ a _).trans congr(a • $(τ.apply_symm_apply _))

/-- The value of a natural map at the image of an element, from its value at the element. -/
private theorem apply_eq_smul_of_natural {A B : Type*} [CommRing A] [CommRing B] {ρ : A →+* B}
    {M M' : ModuleCat.{u} A} {N N' : ModuleCat.{u} B} {s : M →ₛₗ[ρ] N} {s' : M' →ₛₗ[ρ] N'}
    {f : M ⟶ M'} {g : N ⟶ N'} (h : ∀ m, s' (f m) = g (s m)) {m : M} {m' : M'} (hm : f m = m')
    {c : B} {l : N} {l' : N'} (hs : s m = c • l) (hl : g l = l') : s' m' = c • l' := by
  rw [← hm, h, hs, map_smul, hl]

private theorem homology_map_singleStalkClass {P : W.Modules} (ε : P ⟶ unitModule W) (n : ℤ)
    {u : (modulesStalkFunctor W y).obj P} (hu : (modulesStalkFunctor W y).map ε u = one y) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).map ((derivedStalkFunctor y).map
        ((singleFunctor W.Modules n).map ε)) (singleStalkClass y P n u) =
      singleStalkClass y (unitModule W) n (one y) :=
  (singleStalkClass_map y ε n u).trans congr(singleStalkClass y (unitModule W) n $hu)

private theorem homology_map_specialization (h : x ⤳ y) {P : W.Modules} (ε : P ⟶ unitModule W)
    (n : ℤ) {u : (modulesStalkFunctor W y).obj P} (hu : (modulesStalkFunctor W y).map ε u = one y) :
    (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) n).map ((derivedStalkFunctor x).map
        ((singleFunctor W.Modules n).map ε))
          (derivedStalkSpecialization h _ n (singleStalkClass y P n u)) =
      singleStalkClass x (unitModule W) n (one x) :=
  (derivedStalkSpecialization_map h _ n _).symm.trans <|
    congr(derivedStalkSpecialization h _ n $(homology_map_singleStalkClass ε n hu)).trans <|
    (derivedStalkSpecialization_singleStalkClass h _ n _).trans
      congr(singleStalkClass x (unitModule W) n $(stalkSpecialization_one h))

private theorem isIso_derivedStalkFunctor_map_single {P Q : W.Modules} (ε : P ⟶ Q) (n : ℤ)
    [IsIso ((modulesStalkFunctor W x).map ε)] :
    IsIso ((derivedStalkFunctor x).map ((singleFunctor W.Modules n).map ε)) :=
  (NatIso.isIso_map_iff ((modulesStalkFunctor W x).mapDerivedCategorySingleFunctor n) ε).mpr
    (inferInstanceAs (IsIso ((singleFunctor _ n).map ((modulesStalkFunctor W x).map ε))))

/-- A tensor product of morphisms that are isomorphisms on the stalks at `x` is one. -/
private theorem isIso_derivedStalkFunctor_map_tensor {E E' F F' : DerivedCategory W.Modules}
    (φ : E ⟶ E') (ψ : F ⟶ F') [IsIso ((derivedStalkFunctor x).map φ)]
    [IsIso ((derivedStalkFunctor x).map ψ)] :
    IsIso ((derivedStalkFunctor x).map
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).map φ).app F ≫
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj E').map ψ)) := by
  let T := canonicalDerivedTensorProductFunctor (W.presheaf.stalk x)
  have h₁ : IsIso ((T.map ((derivedStalkFunctor x).map φ)).app ((derivedStalkFunctor x).obj F) ≫
    (T.obj ((derivedStalkFunctor x).obj E')).map ((derivedStalkFunctor x).map ψ)) := inferInstance
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk (derivedStalkTensorIso W x E F) (derivedStalkTensorIso W x E' F')
      (derivedStalkTensorIso_hom_naturality W x φ ψ).symm)).mpr h₁

/-- The compatibility of the product with specialization for classes in the stalks of modules of
rank one at `x`. -/
private theorem derivedStalkSpecialization_product_singleStalkClass (h : x ⤳ y) (n : ℤ)
    {c : W.presheaf.stalk x} (hc : c • oneProduct x n =
      derivedStalkSpecialization h (oneTensor W n) (n + 0) (oneProduct y n))
    {P Q : W.Modules} (ε : P ⟶ unitModule W) (η : Q ⟶ unitModule W)
    {u : (modulesStalkFunctor W y).obj P} {v : (modulesStalkFunctor W y).obj Q}
    (hu : (modulesStalkFunctor W y).map ε u = one y)
    (hv : (modulesStalkFunctor W y).map η v = one y)
    [IsIso ((modulesStalkFunctor W x).map ε)] [IsIso ((modulesStalkFunctor W x).map η)] :
    derivedStalkSpecialization h
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj
          ((singleFunctor W.Modules n).obj P)).obj ((singleFunctor W.Modules 0).obj Q)) (n + 0)
        (derivedStalkProduct y _ _ n (singleStalkClass y P n u) (singleStalkClass y Q 0 v)) =
      c • derivedStalkProduct x _ _ n
        (derivedStalkSpecialization h _ n (singleStalkClass y P n u))
        (derivedStalkSpecialization h _ 0 (singleStalkClass y Q 0 v)) := by
  let ε' := (singleFunctor W.Modules n).map ε
  let η' := (singleFunctor W.Modules 0).map η
  let T := DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf
  let κ := (T.map ε').app ((singleFunctor W.Modules 0).obj Q) ≫
    (T.obj ((singleFunctor W.Modules n).obj (unitModule W))).map η'
  have := isIso_derivedStalkFunctor_map_single (x := x) ε n
  have := isIso_derivedStalkFunctor_map_single (x := x) η 0
  have hκ' := isIso_derivedStalkFunctor_map_tensor (x := x) ε' η'
  have hκ : Function.Injective ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) (n + 0)).map
      ((derivedStalkFunctor x).map κ)) :=
    ((ConcreteCategory.isIso_iff_bijective _).mp
      (@Functor.map_isIso _ _ _ _ _ _ (homologyFunctor _ (n + 0)) _ hκ')).1
  have h₁ := (derivedStalkProduct_map ε' η' n (singleStalkClass y P n u)
    (singleStalkClass y Q 0 v)).trans congr(derivedStalkProduct y _ _ n
      $(homology_map_singleStalkClass ε n hu) $(homology_map_singleStalkClass η 0 hv))
  have h₂ := (derivedStalkProduct_map ε' η' n
    (derivedStalkSpecialization h _ n (singleStalkClass y P n u))
    (derivedStalkSpecialization h _ 0 (singleStalkClass y Q 0 v))).trans
      congr(derivedStalkProduct x _ _ n $(homology_map_specialization h ε n hu)
        $(homology_map_specialization h η 0 hv))
  refine hκ ((derivedStalkSpecialization_map h κ (n + 0) _).symm.trans
    (congr(derivedStalkSpecialization h (oneTensor W n) (n + 0) $h₁).trans
    (hc.symm.trans (congr(c • $h₂).symm.trans (map_smul _ c _).symm))))

/-- **Products are compatible with specialization** up to a factor in `𝒪_{W,x}` that depends only
on the degree: the image of `e · f` in `Hⁿ((E ⊗ᴸ F)_x)` is a multiple by this factor of the product
of the images of `e` and `f`. -/
theorem exists_derivedStalkSpecialization_product_eq (h : x ⤳ y) (n : ℤ) :
    ∃ c : W.presheaf.stalk x, ∀ (E F : DerivedCategory W.Modules)
      (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) n).obj
        ((derivedStalkFunctor y).obj E))
      (f : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk y)) 0).obj
        ((derivedStalkFunctor y).obj F)),
      derivedStalkSpecialization h
          (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj E).obj F)
          (n + 0) (derivedStalkProduct y E F n e f) =
        c • derivedStalkProduct x E F n (derivedStalkSpecialization h E n e)
          (derivedStalkSpecialization h F 0 f) := by
  have h₀ := exists_smul_oneProduct_eq x n
    (derivedStalkSpecialization h (oneTensor W n) (n + 0) (oneProduct y n))
  refine h₀.imp fun c hc E F e f ↦ ?_
  induction e using homology_stalk_induction h with | hp P φ ε u hu hε => ?_
  induction f using homology_stalk_induction h with | hp Q ψ η v hv hη => ?_
  have h₁ := derivedStalkProduct_map φ ψ n (singleStalkClass y P n u) (singleStalkClass y Q 0 v)
  have h₂ := derivedStalkProduct_map φ ψ n
    (derivedStalkSpecialization h _ n (singleStalkClass y P n u))
    (derivedStalkSpecialization h _ 0 (singleStalkClass y Q 0 v))
  have h₃ := derivedStalkSpecialization_product_singleStalkClass h n hc ε η hu hv
  have h₄ := derivedStalkSpecialization_map h φ n (singleStalkClass y P n u)
  have h₅ := derivedStalkSpecialization_map h ψ 0 (singleStalkClass y Q 0 v)
  exact apply_eq_smul_of_natural (derivedStalkSpecialization_map h
    (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).map φ).app _ ≫
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.sheaf).obj E).map ψ)
    (n + 0)) h₁ h₃ (h₂.trans congr(derivedStalkProduct x E F n $(h₄.symm) $(h₅.symm)))

end AlgebraicGeometry.Scheme
