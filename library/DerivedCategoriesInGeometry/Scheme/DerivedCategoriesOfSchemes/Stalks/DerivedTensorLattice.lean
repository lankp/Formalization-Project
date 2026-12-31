/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PrincipalIdealDomain
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ExtensionLocalization
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductBaseChange
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductFlatModule
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import Mathlib.RingTheory.Flat.TorsionFree
import Preliminaries.CommutativeAlgebra.LinearAlgebra.TensorProduct.FractionField
import Preliminaries.DerivedCategories.DerivedCategory.Ext.BoundedBelowSplitting
import Preliminaries.MoreOnAlgebra.KunnethTopDegree
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange

/-!
# Lattices of generic cohomology under isomorphisms of derived tensor products

Let `R` be a principal ideal domain with fraction field `K`, and `A`, `B₁`, `B₂` objects of `D(R)`
with an isomorphism `θ : A ⊗ᴸ B₁ ≅ A ⊗ᴸ B₂`.  Suppose that the generic fibres `Bᵢ ⊗ᴸ K` are
concentrated in degree zero and that `Hⁿ(A ⊗ᴸ K)` has dimension one.  If `θ ⊗ᴸ K` is on `Hⁿ` the
tensor product of the identity with a map `ψ`, then `ψ` maps the image of `H⁰(B₁)` in
`H⁰(B₁ ⊗ᴸ K)` onto the one of `H⁰(B₂)` in `H⁰(B₂ ⊗ᴸ K)`.

## Main results

* `Dualizing.image_range_extendClass_eq`: the statement above.

## Tags

derived tensor product, principal ideal domain, lattice
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct DerivedCategory RingTheory.TorProducts
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DCAG.TorAmplitudeTriangle (DerivedCat)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace Dualizing

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

section TorsionFreeQuotient

variable (B : DerivedCat R)

/-- The image `B^♯` of `H⁰(B)` in `H⁰(B ⊗ᴸ K)`, as a quotient of `H⁰(B)`. -/
private noncomputable abbrev lattice : ModuleCat.{u} R :=
  ModuleCat.of R (_ ⧸ LinearMap.ker (extendClass (algebraMap R K) B 0))

private theorem flat_lattice : Module.Flat R (lattice K B) := by
  refine IsDedekindDomain.flat_iff_torsion_eq_bot.mpr ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
  obtain ⟨r, hr⟩ := (Submodule.mem_torsion_iff x).mp hx
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : extendClass (algebraMap R K) B 0 ((r : R) • y) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mp hr
  rw [map_smulₛₗ] at h
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((smul_eq_zero.mp h).resolve_left (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors r.2))

omit [IsDomain R] [IsPrincipalIdealRing R] [Algebra R K] [IsFractionRing R K] in
/-- A morphism that is surjective on the highest cohomology is so after derived extension of
scalars. -/
private theorem surjective_homologyMap_extendScalars (f : R →+* K) {B T : DerivedCat R} [T.IsLE 0]
    (q : B ⟶ T) (hq : Function.Surjective ((homologyFunctor (ModuleCat.{u} R) 0).map q)) :
    Function.Surjective ((homologyFunctor (ModuleCat.{u} K) 0).map
      ((totalDerivedExtensionScalars.{u, u, u} f).functor.map q)) := by
  refine (LinearMap.range_eq_top (f := ((homologyFunctor (ModuleCat.{u} K) 0).map _).hom)).mp ?_
  rw [eq_top_iff, ← span_range_extendClass_eq_top f T 0, Submodule.span_le]
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, rfl⟩ := hq z
  exact ⟨_, extendClass_naturality f q 0 y⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- If `B ⊗ᴸ K` is concentrated in degree zero, then `B → B^♯` becomes an isomorphism after
tensoring with `K`. -/
private theorem exists_hom_lattice [B.IsLE 0] (hB : ∀ i ≠ 0, IsZero
      ((homologyFunctor (ModuleCat.{u} K) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B))) :
    ∃ q : B ⟶ (singleFunctor (ModuleCat.{u} R) 0).obj (lattice K B),
      Function.Surjective ((homologyFunctor (ModuleCat.{u} R) 0).map q) ∧
        IsIso ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.map q) := by
  let f := algebraMap R K
  let N := LinearMap.ker (extendClass f B 0)
  have hf : f.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))
  obtain ⟨q, hq⟩ := exists_hom_single_apply_eq B (lattice K B) (ModuleCat.ofHom N.mkQ)
  let D := (totalDerivedExtensionScalars.{u, u, u} f).functor
  let T := (singleFunctor (ModuleCat.{u} R) 0).obj (lattice K B)
  let e := ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app
    (lattice K B)).toLinearEquiv
  have hq' (y) : e ((homologyFunctor (ModuleCat.{u} R) 0).map q y) = N.mkQ y := congr($hq y)
  have hqs : Function.Surjective ((homologyFunctor (ModuleCat.{u} R) 0).map q) := fun z ↦ by
    obtain ⟨y, hy⟩ := N.mkQ_surjective (e z)
    exact ⟨y, e.injective ((hq' y).trans hy)⟩
  refine ⟨q, hqs, (DerivedCategory.isIso_iff _ _).mpr fun i ↦ ?_⟩
  by_cases hi : i = 0
  swap
  · have hT := isZero_homology_derivedExtensionScalars_of_flat hf (X := T)
      (isZero_homologyFunctor_obj_singleFunctor_obj _ (Ne.symm hi))
    exact ⟨0, (hB i hi).eq_of_src _ _, hT.eq_of_src _ _⟩
  subst hi
  let g := ((homologyFunctor (ModuleCat.{u} K) 0).map (D.map q)).hom
  have hg (y) : g (extendClass f B 0 y) = extendClass f T 0 _ := extendClass_naturality f q 0 y
  obtain ⟨b, hb⟩ := exists_linearMap_extendClass_eq f T 0
    ((N.liftQ (extendClass f B 0) le_rfl).comp e.toLinearMap)
  have hbg : b ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext_on (span_range_extendClass_eq_top f B 0) ?_
    rintro _ ⟨y, rfl⟩
    exact (congr(b $(hg y)).trans (hb _)).trans congr(N.liftQ (extendClass f B 0) le_rfl $(hq' y))
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨Function.LeftInverse.injective (g := b) fun x ↦ congr($hbg x),
      surjective_homologyMap_extendScalars K f q hqs⟩

end TorsionFreeQuotient

section Image

/-- The map from `Hⁿ(A ⊗ᴸ B)` to `Hⁿ((A ⊗ᴸ K) ⊗ᴸ (B ⊗ᴸ K))`. -/
private noncomputable def genericClass (A B : DerivedCat R) (n : ℤ)
    (z : (homologyFunctor (ModuleCat.{u} R) (n + 0)).obj
      (((canonicalDerivedTensorProductFunctor R).obj A).obj B)) :
    (homologyFunctor (ModuleCat.{u} K) (n + 0)).obj (((canonicalDerivedTensorProductFunctor K).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj A)).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B)) :=
  (homologyFunctor (ModuleCat.{u} K) (n + 0)).map
    (derivedTensorBaseChangeIso (algebraMap R K)
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B).inv
        (extendClass (algebraMap R K) _ (n + 0) z)

variable {A B : DerivedCat R} {n : ℤ}

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
private theorem genericClass_add (z z') : genericClass K A B n (z + z') =
    genericClass K A B n z + genericClass K A B n z' :=
  (congrArg _ (map_add _ z z')).trans (map_add _ _ _)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
/-- The map is natural in `B`. -/
private theorem map_genericClass {B' : DerivedCat R} (q : B ⟶ B') (z) :
    let D := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor
    (homologyFunctor (ModuleCat.{u} K) (n + 0)).map
        (((canonicalDerivedTensorProductFunctor K).obj (D.obj A)).map (D.map q))
          (genericClass K A B n z) =
      genericClass K A B' n ((homologyFunctor (ModuleCat.{u} R) (n + 0)).map
        (((canonicalDerivedTensorProductFunctor R).obj A).map q) z) := by
  intro D
  let τ := derivedTensorBaseChangeIso (algebraMap R K)
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K))
  have h : ((canonicalDerivedTensorProductFunctor K).obj (D.obj A)).map (D.map q) ≫
      (τ A B').hom = (τ A B).hom ≫
        D.map (((canonicalDerivedTensorProductFunctor R).obj A).map q) := by
    have h := derivedTensorBaseChangeIso_hom_naturality (algebraMap R K) (𝟙 A) q
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, NatTrans.id_app,
      Category.id_comp, Category.id_comp] at h
  have h' := (Iso.eq_comp_inv (τ A B')).mpr ((Category.assoc _ _ _).trans
    ((Iso.inv_comp_eq (τ A B)).mpr h))
  let H := homologyFunctor (ModuleCat.{u} K) (n + 0)
  have h₁ := (H.map_comp _ _).symm.trans ((congrArg H.map h').trans (H.map_comp _ _))
  exact congr($h₁ _).trans congr(H.map (τ A B').inv
    $(extendClass_naturality (algebraMap R K) _ (n + 0) z))

/-- **The image of the cohomology of a derived tensor product.**  The images of `Hⁿ(A ⊗ᴸ B)` and of
`Hⁿ(A) ⊗ H⁰(B)` in `Hⁿ((A ⊗ᴸ K) ⊗ᴸ (B ⊗ᴸ K))` agree. -/
private theorem exists_genericClass_eq [B.IsLE 0] (hB : ∀ i ≠ 0, IsZero
      ((homologyFunctor (ModuleCat.{u} K) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B))) (z) :
    ∃ t, genericClass K A B n z =
      genericClass K A B n ((cohomologyTensorProduct A B n 0).map t) := by
  obtain ⟨q, hq, hq'⟩ := exists_hom_lattice K B hB
  have := flat_lattice K B
  let D := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor
  let H := homologyFunctor (ModuleCat.{u} R) (n + 0)
  let T := (canonicalDerivedTensorProductFunctor R).obj A
  obtain ⟨s, hs⟩ := surjective_cohomologyTensorProduct_single_of_flat A (lattice K B) n
    (H.map (T.map q) z)
  obtain ⟨t, rfl⟩ := LinearMap.lTensor_surjective ((homologyFunctor (ModuleCat R) n).obj A)
    (g := ((homologyFunctor (ModuleCat R) 0).map q).hom) hq s
  refine ⟨t, ((ConcreteCategory.isIso_iff_bijective ((homologyFunctor (ModuleCat.{u} K) (n + 0)).map
    (((canonicalDerivedTensorProductFunctor K).obj (D.obj A)).map (D.map q)))).mp
      inferInstance).1 ?_⟩
  rw [map_genericClass, map_genericClass, ← hs]
  exact congrArg _ (cohomologyTensorProduct_naturality_right A q n t).symm

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
/-- The product of the images of `x` and `y` is a constant multiple of the image of `x · y`. -/
private theorem exists_product_eq_smul_genericClass (n : ℤ) :
    ∃ c : K, ∀ (A B : DerivedCat R) (x) (y),
    product _ _ n 0 (extendClass (algebraMap R K) A n x) (extendClass (algebraMap R K) B 0 y) =
      c • genericClass K A B n (product A B n 0 x y) := by
  obtain ⟨c, hc⟩ := exists_map_product_extendClass_eq_smul (algebraMap R K) n
  refine ⟨c, fun A B x y ↦ ?_⟩
  let τ := ((homologyFunctor (ModuleCat.{u} K) (n + 0)).mapIso
    (derivedTensorBaseChangeIso (algebraMap R K)
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B)).toLinearEquiv
  exact (τ.eq_symm_apply.mpr (hc A B x y)).trans (map_smul τ.symm c _)

end Image

section Lattice

variable {A B B₁ B₂ : DerivedCat R} {n : ℤ}

/-- The image of `Hⁿ(A)` in the one-dimensional space `Hⁿ(A ⊗ᴸ K)` is generated over `R` by a
nonzero element. -/
private theorem exists_extendClass_eq_smul
    [Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj A)]
    (hA : Module.finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj A)) = 1) :
    ∃ x₀, extendClass (algebraMap R K) A n x₀ ≠ 0 ∧ ∀ x, ∃ r : R,
      extendClass (algebraMap R K) A n x =
        algebraMap R K r • extendClass (algebraMap R K) A n x₀ := by
  let V := (homologyFunctor (ModuleCat.{u} K) n).obj
    ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj A)
  let : Module R V := .compHom V (algebraMap R K)
  have : IsScalarTower R K V := .of_algebraMap_smul fun _ _ ↦ rfl
  let a : (homologyFunctor (ModuleCat.{u} R) n).obj A →ₗ[R] V :=
    { extendClass (algebraMap R K) A n with map_smul' := fun r x ↦ map_smulₛₗ _ r x }
  obtain ⟨ζ, hζ⟩ := (Module.Finite.fg_top.map a).exists_eq_span_singleton (K := K) hA
  rw [Submodule.map_top] at hζ
  obtain ⟨x₀, rfl⟩ : ζ ∈ LinearMap.range a := hζ ▸ Submodule.mem_span_singleton_self ζ
  have h (x) : ∃ r : R, a x = algebraMap R K r • a x₀ := by
    have hx : a x ∈ Submodule.span R {a x₀} := hζ ▸ ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, hr.symm⟩
  refine ⟨x₀, fun h₀ ↦ ?_, h⟩
  have := Module.nontrivial_of_finrank_eq_succ hA
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨s, x, hx⟩ := exists_smul_eq_extendClass (nonZeroDivisors R) A n v
  obtain ⟨r, hr⟩ := h x
  refine hv ((smul_eq_zero.mp (hx.trans (hr.trans ?_))).resolve_left
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2))
  exact congr(_ • $h₀).trans (smul_zero _)

omit [IsDomain R] [IsPrincipalIdealRing R] [IsFractionRing R K] in
/-- The map to the generic fibre is compatible with `θ` and `θ ⊗ᴸ K`. -/
private theorem map_genericClass_of_hom
    (θ : ((canonicalDerivedTensorProductFunctor R).obj A).obj B₁ ⟶
      ((canonicalDerivedTensorProductFunctor R).obj A).obj B₂) (z) :
    (homologyFunctor (ModuleCat.{u} K) (n + 0)).map
        ((derivedTensorBaseChangeIso (algebraMap R K)
          (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B₁).hom ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.map θ ≫
          (derivedTensorBaseChangeIso (algebraMap R K)
            (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B₂).inv)
        (genericClass K A B₁ n z) =
      genericClass K A B₂ n ((homologyFunctor (ModuleCat.{u} R) (n + 0)).map θ z) := by
  let H := homologyFunctor (ModuleCat.{u} K) (n + 0)
  let D := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor
  let τ := derivedTensorBaseChangeIso (algebraMap R K)
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A
  have h : H.map (τ B₁).inv ≫ H.map ((τ B₁).hom ≫ D.map θ ≫ (τ B₂).inv) =
      H.map (D.map θ) ≫ H.map (τ B₂).inv := by
    rw [← H.map_comp, ← H.map_comp, Iso.inv_hom_id_assoc]
  exact congr($h _).trans congr(H.map (τ B₂).inv
    $(extendClass_naturality (algebraMap R K) θ (n + 0) z))

/-- Let the image of `Hⁿ(A)` be generated by the one of `x₀`.  Then the multiples of the images of
the classes in `Hⁿ(A ⊗ᴸ B)` by the constant `c` are the products of `x₀` with the images of the
elements of `H⁰(B)`. -/
private theorem exists_smul_genericClass_eq_product [B.IsLE 0] (hB : ∀ i ≠ 0, IsZero
      ((homologyFunctor (ModuleCat.{u} K) i).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B))) {c : K}
    (hc : ∀ x y, product _ _ n 0 (extendClass (algebraMap R K) A n x)
      (extendClass (algebraMap R K) B 0 y) = c • genericClass K A B n (product A B n 0 x y))
    {x₀} (hx₀ : ∀ x, ∃ r : R, extendClass (algebraMap R K) A n x =
      algebraMap R K r • extendClass (algebraMap R K) A n x₀) (z) :
    ∃ y, c • genericClass K A B n z = product _ _ n 0 (extendClass (algebraMap R K) A n x₀)
      (extendClass (algebraMap R K) B 0 y) := by
  obtain ⟨t, ht⟩ := exists_genericClass_eq K hB z
  rw [ht]
  clear ht
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨r, hr⟩ := hx₀ x
    refine ⟨r • y, (hc x y).symm.trans ?_⟩
    rw [hr, map_smul, LinearMap.smul_apply, map_smulₛₗ, map_smul]
  | add s t hs ht =>
    obtain ⟨y, hy⟩ := hs
    obtain ⟨y', hy'⟩ := ht
    refine ⟨y + y', ?_⟩
    refine Eq.trans ?_ ((congrArg _ (map_add _ y y')).trans (map_add _ _ _)).symm
    rw [← hy, ← hy', ← smul_add, ← genericClass_add]
    exact congr(c • genericClass K A B n $(map_add _ s t))

/-- For a nonzero class `x` in `Hⁿ(A)` over a field, multiplication by `x` is injective on `H⁰(B)`,
if `A` has no cohomology above `n` and `B` none above `0`. -/
private theorem injective_product {A B : DerivedCat K} [A.IsLE n] [B.IsLE 0]
    {x : (homologyFunctor (ModuleCat.{u} K) n).obj A} (hx : x ≠ 0) :
    Function.Injective (product A B n 0 x) := by
  have := CochainComplex.Kunneth.isIso_cohomologyTensorProduct_map_top A B n 0
  exact (ConcreteCategory.bijective_of_isIso (cohomologyTensorProduct A B n 0).map).1.comp
    (injective_mk_of_ne_zero hx)

/-- **Lattices under isomorphisms of derived tensor products.**  Let `R` be a principal ideal domain
with fraction field `K`, let `A` be an object of `D(R)` with `Hⁿ(A)` finitely generated such that
`A ⊗ᴸ K` has no cohomology above `n` and one of dimension one in degree `n`, and let `B₁` and `B₂`
have no cohomology in positive degrees and generic fibres concentrated in degree zero.  Let `θ` be
an isomorphism from `A ⊗ᴸ B₁` to `A ⊗ᴸ B₂` such that `θ ⊗ᴸ K` is on `Hⁿ` the tensor product of the
identity of `Hⁿ(A ⊗ᴸ K)` with `ψ`.  Then `ψ` maps the image of `H⁰(B₁)` onto the image of
`H⁰(B₂)`. -/
theorem image_range_extendClass_eq
    [Module.Finite R ((homologyFunctor (ModuleCat.{u} R) n).obj A)] [B₁.IsLE 0] [B₂.IsLE 0]
    [((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj A).IsLE n]
    (hA : Module.finrank K ((homologyFunctor (ModuleCat.{u} K) n).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj A)) = 1)
    (hB₁ : ∀ i ≠ 0, IsZero ((homologyFunctor (ModuleCat.{u} K) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B₁)))
    (hB₂ : ∀ i ≠ 0, IsZero ((homologyFunctor (ModuleCat.{u} K) i).obj
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B₂)))
    (θ : ((canonicalDerivedTensorProductFunctor R).obj A).obj B₁ ≅
      ((canonicalDerivedTensorProductFunctor R).obj A).obj B₂)
    (ψ : (homologyFunctor (ModuleCat.{u} K) 0).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B₁) →
      (homologyFunctor (ModuleCat.{u} K) 0).obj
        ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.obj B₂))
    (hψ : ∀ x w, (homologyFunctor (ModuleCat.{u} K) (n + 0)).map
        ((derivedTensorBaseChangeIso (algebraMap R K)
          (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B₁).hom ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.map θ.hom ≫
          (derivedTensorBaseChangeIso (algebraMap R K)
            (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) A B₂).inv)
        (product _ _ n 0 x w) = product _ _ n 0 x (ψ w)) :
    ψ '' Set.range (extendClass (algebraMap R K) B₁ 0) =
      Set.range (extendClass (algebraMap R K) B₂ 0) := by
  obtain ⟨x₀, h₀, hx₀⟩ := exists_extendClass_eq_smul K (A := A) hA
  obtain ⟨c, hc⟩ := exists_product_eq_smul_genericClass (K := K) (R := R) n
  have := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).maps_t_le B₂ 0
  have hi := injective_product K (B := (totalDerivedExtensionScalars.{u, u, u}
    (algebraMap R K)).functor.obj B₂) h₀
  -- `θ ⊗ᴸ K` on the images of the classes in `Hⁿ(A ⊗ᴸ B₁)`
  have hθ (y z) (h : product _ _ n 0 (extendClass (algebraMap R K) A n x₀)
      (extendClass (algebraMap R K) B₁ 0 y) = c • genericClass K A B₁ n z) :
      product _ _ n 0 (extendClass (algebraMap R K) A n x₀)
        (ψ (extendClass (algebraMap R K) B₁ 0 y)) = c • genericClass K A B₂ n
          ((homologyFunctor (ModuleCat.{u} R) (n + 0)).map θ.hom z) := by
    rw [← hψ, h, map_smul, map_genericClass_of_hom]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨y', hy'⟩ := exists_smul_genericClass_eq_product K hB₂ (hc A B₂) hx₀ _
    exact ⟨y', hi (hy'.symm.trans (hθ y _ (hc A B₁ x₀ y)).symm)⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso
      ((homologyFunctor (ModuleCat.{u} R) (n + 0)).map θ.hom)).2 (product A B₂ n 0 x₀ y)
    obtain ⟨y', hy'⟩ := exists_smul_genericClass_eq_product K hB₁ (hc A B₁) hx₀ z
    refine ⟨_, ⟨y', rfl⟩, hi ((hθ y' z hy'.symm).trans ?_)⟩
    rw [hz, hc]

end Lattice

end Dualizing
