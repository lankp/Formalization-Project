/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductBaseChange
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.PullbackClassSpecialization
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProductSpecialization
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkSpecializationLocalization
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange

/-!
# Derived base change of the stalks of a derived tensor product at a generalization

Let `x` be a generalization of a point `v` of a scheme `W`, with compatible homomorphisms
`ρ : 𝒪_{W,v} → R`, `ρ' : 𝒪_{W,x} → K` and `R → K`.  For `E` and `F` in `D(𝒪_W)` set
`A = E_v ⊗ᴸ R` and `B = F_v ⊗ᴸ R`.  Then `(A ⊗ᴸ_R K) ⊗ᴸ_K (B ⊗ᴸ_R K)` is `(E ⊗ᴸ F)_x ⊗ᴸ K`.

## Main definitions

* `AlgebraicGeometry.Scheme.derivedStalkTensorExtensionIso`: the isomorphism from `A ⊗ᴸ_R B` to
  `(E ⊗ᴸ F)_v ⊗ᴸ R`.
* `AlgebraicGeometry.Scheme.derivedStalkTensorBaseChange`: the morphism between the two.
* `AlgebraicGeometry.Scheme.derivedStalkTensorExtensionMapIso`: the isomorphism from `A ⊗ᴸ_R B₁` to
  `A ⊗ᴸ_R B₂` that an isomorphism from `E ⊗ᴸ F₁` to `E ⊗ᴸ F₂` induces.

## Main results

* `AlgebraicGeometry.Scheme.isIso_derivedStalkTensorBaseChange`: the morphism
  `derivedStalkTensorBaseChange` is an isomorphism for quasi-coherent cohomology.
* `AlgebraicGeometry.Scheme.derivedStalkTensorExtensionMapIso_comp_baseChange`: it is compatible
  with the isomorphisms that an isomorphism from `E ⊗ᴸ F₁` to `E ⊗ᴸ F₂` induces at `v` and at `x`.
* `AlgebraicGeometry.Scheme.exists_homologyMap_derivedStalkTensorBaseChange_product`: it is
  compatible with products.

## Tags

derived tensor product, stalk, specialization, base change
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory DerivedCategory RingTheory.TorProducts CochainComplex.DerivedTensor
  CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open DCAG.Duality hiding derivedPullback

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {W : Scheme.{u}} {x v : W} (h : x ⤳ v) {R K : Type u} [CommRing R] [CommRing K]
  [Algebra R K] {ρ : W.presheaf.stalk v →+* R} {ρ' : W.presheaf.stalk x →+* K}
  (hρ : ρ'.comp (W.presheaf.stalkSpecializes h).hom = (algebraMap R K).comp ρ)

/-- The isomorphism `(E_v ⊗ᴸ R) ⊗ᴸ_R (F_v ⊗ᴸ R) ≅ (E ⊗ᴸ F)_v ⊗ᴸ R`. -/
noncomputable def derivedStalkTensorExtensionIso (ρ : W.presheaf.stalk v →+* R)
    (E F : DerivedCategory W.Modules) :
    ((canonicalDerivedTensorProductFunctor R).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj
          ((derivedStalkFunctor v).obj E))).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj ((derivedStalkFunctor v).obj F)) ≅
      (totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj ((derivedStalkFunctor v).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
          W.toRingedSpace.sheaf).obj E).obj F)) :=
  derivedTensorBaseChangeIso ρ (totalDerivedExtensionScalars.{u, u, u} ρ) _ _ ≪≫
    (totalDerivedExtensionScalars.{u, u, u} ρ).functor.mapIso (derivedStalkTensorIso W v E F).symm

/-- The morphism `((E_v ⊗ᴸ R) ⊗ᴸ_R K) ⊗ᴸ_K ((F_v ⊗ᴸ R) ⊗ᴸ_R K) → (E ⊗ᴸ F)_x ⊗ᴸ K`. -/
noncomputable def derivedStalkTensorBaseChange (E F : DerivedCategory W.Modules) :
    let D := (totalDerivedExtensionScalars.{u, u, u} ρ).functor
    let D' := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor
    ((canonicalDerivedTensorProductFunctor K).obj
      (D'.obj (D.obj ((derivedStalkFunctor v).obj E)))).obj
        (D'.obj (D.obj ((derivedStalkFunctor v).obj F))) ⟶
      (totalDerivedExtensionScalars.{u, u, u} ρ').functor.obj ((derivedStalkFunctor x).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
          W.toRingedSpace.sheaf).obj E).obj F)) :=
  (derivedTensorBaseChangeIso (algebraMap R K)
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) _ _).hom ≫
    (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.map
      (derivedStalkTensorExtensionIso ρ E F).hom ≫ (derivedStalkBaseChange h hρ).app _

/-- The morphism is an isomorphism if `E ⊗ᴸ F` has quasi-coherent cohomology. -/
theorem isIso_derivedStalkTensorBaseChange {E F : DerivedCategory W.Modules}
    (hEF : ∀ i, ((homologyFunctor W.Modules i).obj
      (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        W.toRingedSpace.sheaf).obj E).obj F)).IsQuasicoherent) :
    IsIso (derivedStalkTensorBaseChange h hρ E F) := by
  have := isIso_derivedStalkBaseChange_app h hρ _ hEF
  unfold derivedStalkTensorBaseChange
  infer_instance

section Hom

variable {E F₁ F₂ : DerivedCategory W.Modules}

/-- The isomorphism `(E_v ⊗ᴸ R) ⊗ᴸ_R (F_{1,v} ⊗ᴸ R) → (E_v ⊗ᴸ R) ⊗ᴸ_R (F_{2,v} ⊗ᴸ R)` induced by an
isomorphism from `E ⊗ᴸ F₁` to `E ⊗ᴸ F₂`. -/
noncomputable def derivedStalkTensorExtensionMapIso (ρ : W.presheaf.stalk v →+* R)
    (θ : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        W.toRingedSpace.sheaf).obj E).obj F₁ ≅
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        W.toRingedSpace.sheaf).obj E).obj F₂) :
    ((canonicalDerivedTensorProductFunctor R).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj
          ((derivedStalkFunctor v).obj E))).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj ((derivedStalkFunctor v).obj F₁)) ≅
      ((canonicalDerivedTensorProductFunctor R).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj
          ((derivedStalkFunctor v).obj E))).obj
        ((totalDerivedExtensionScalars.{u, u, u} ρ).functor.obj ((derivedStalkFunctor v).obj F₂)) :=
  derivedStalkTensorExtensionIso ρ E F₁ ≪≫
    (totalDerivedExtensionScalars.{u, u, u} ρ).functor.mapIso
      ((derivedStalkFunctor v).mapIso θ) ≪≫ (derivedStalkTensorExtensionIso ρ E F₂).symm

/-- The base change to `K` of the isomorphism induced by `θ` on the stalks at `v` is the one of the
isomorphism induced by `θ` on the stalks at `x`. -/
theorem derivedStalkTensorExtensionMapIso_comp_baseChange
    (θ : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        W.toRingedSpace.sheaf).obj E).obj F₁ ≅
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
        W.toRingedSpace.sheaf).obj E).obj F₂) :
    ((derivedTensorBaseChangeIso (algebraMap R K)
          (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) _ _).hom ≫
        (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor.map
          (derivedStalkTensorExtensionMapIso ρ θ).hom ≫
        (derivedTensorBaseChangeIso (algebraMap R K)
          (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) _ _).inv) ≫
      derivedStalkTensorBaseChange h hρ E F₂ =
    derivedStalkTensorBaseChange h hρ E F₁ ≫
      (totalDerivedExtensionScalars.{u, u, u} ρ').functor.map
        ((derivedStalkFunctor x).map θ.hom) := by
  have hν := (derivedStalkBaseChange h hρ).naturality θ.hom
  simp only [derivedStalkTensorBaseChange, Category.assoc, Iso.inv_hom_id_assoc]
  refine congr(_ ≫ $(?_))
  refine Eq.trans ?_ ((congr(_ ≫ $hν)))
  rw [← Functor.map_comp_assoc, derivedStalkTensorExtensionMapIso]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Functor.map_comp]
  rfl

end Hom

section Product

variable (n : ℤ)

omit [Algebra R K] in
/-- The isomorphism `E_v ⊗ᴸ F_v ⊗ᴸ R ≅ (E ⊗ᴸ F)_v ⊗ᴸ R` sends the product of the classes of `e` and
`m` to a multiple of the class of their product, by a scalar that depends on the degree only. -/
private theorem exists_homologyMap_derivedStalkTensorExtensionIso_product
    (ρ : W.presheaf.stalk v →+* R) (n : ℤ) : ∃ c₂ : R,
    ∀ {Y : Scheme.{u}} (p : W ⟶ Y) (M : Y.Modules) (E : DerivedCategory W.Modules)
      (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E)) (m : (modulesStalkFunctor Y (p v)).obj M),
      (homologyFunctor (ModuleCat.{u} R) (n + 0)).map (derivedStalkTensorExtensionIso ρ E
          ((derivedPullback p).obj ((singleFunctor _ 0).obj M))).hom
        (product _ _ n 0 (extendClass ρ _ n e) (extendClass ρ _ 0 (p.pullbackStalkClass v M m))) =
        c₂ • extendClass ρ _ (n + 0) (p.stalkProduct v E M n e m) := by
  obtain ⟨c₂, h₂⟩ := exists_map_product_extendClass_eq_smul ρ n
  refine ⟨c₂, fun p M E e m ↦ ?_⟩
  refine congr($((homologyFunctor (ModuleCat.{u} R) (n + 0)).map_comp _ _) _).trans
    ((congrArg _ (h₂ _ _ e _)).trans ?_)
  exact (map_smul _ _ _).trans (congrArg _ (extendClass_naturality ρ _ (n + 0) _))

/-- The morphism on the products of the images of classes in the stalks at `v`. -/
private theorem exists_homologyMap_product_extendClass : ∃ c : K,
    ∀ {Y : Scheme.{u}} (p : W ⟶ Y) (M : Y.Modules) (E : DerivedCategory W.Modules)
      (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E)) (m : (modulesStalkFunctor Y (p v)).obj M),
      (homologyFunctor (ModuleCat.{u} K) (n + 0)).map (derivedStalkTensorBaseChange h hρ E
          ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M)))
        (product _ _ n 0 (extendClass (algebraMap R K) _ n (extendClass ρ _ n e))
          (extendClass (algebraMap R K) _ 0 (extendClass ρ _ 0 (p.pullbackStalkClass v M m)))) =
      c • extendClass ρ' _ (n + 0) (p.stalkProduct x E M n (derivedStalkSpecialization h E n e)
        (M.stalkSpecialization (h.map p.continuous) m)) := by
  obtain ⟨c₁, h₁⟩ := exists_map_product_extendClass_eq_smul (algebraMap R K) n
  obtain ⟨c₂, h₂⟩ := exists_homologyMap_derivedStalkTensorExtensionIso_product (v := v) ρ n
  obtain ⟨c₃, h₃⟩ := exists_derivedStalkSpecialization_product_eq h n
  refine ⟨c₁ * algebraMap R K c₂ * ρ' c₃, fun p M E e m ↦ ?_⟩
  let H := homologyFunctor (ModuleCat.{u} K) (n + 0)
  let F := (derivedPullback p).obj ((singleFunctor _ 0).obj M)
  let D' := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)).functor
  have hs : derivedStalkSpecialization h _ (n + 0) (p.stalkProduct v E M n e m) =
      c₃ • p.stalkProduct x E M n (derivedStalkSpecialization h E n e)
        (M.stalkSpecialization (h.map p.continuous) m) :=
    (h₃ E _ e (p.pullbackStalkClass v M m)).trans congr(c₃ • derivedStalkProduct x E _ n _
      $(p.derivedStalkSpecialization_pullbackStalkClass h M m))
  have hc : H.map (derivedStalkTensorBaseChange h hρ E F) = H.map (derivedTensorBaseChangeIso
      (algebraMap R K) (totalDerivedExtensionScalars.{u, u, u} (algebraMap R K)) _ _).hom ≫
        H.map (D'.map (derivedStalkTensorExtensionIso ρ E F).hom) ≫
          H.map ((derivedStalkBaseChange h hρ).app _) :=
    (H.map_comp _ _).trans congr(_ ≫ $(H.map_comp _ _))
  let T := (H.map (D'.map (derivedStalkTensorExtensionIso ρ E F).hom)).hom
  let N := (H.map ((derivedStalkBaseChange h hρ).app
    (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      W.toRingedSpace.sheaf).obj E).obj F))).hom
  have hT := (extendClass_naturality (algebraMap R K)
    (derivedStalkTensorExtensionIso ρ E F).hom (n + 0) _).trans
      ((congrArg _ (h₂ p M E e m)).trans (map_smulₛₗ _ c₂ _))
  have hN := (homologyMap_derivedStalkBaseChange_extendClass h hρ _ (n + 0) _).trans
    ((congrArg _ hs).trans (map_smulₛₗ _ c₃ _))
  refine congr($hc _).trans ((congrArg (N ∘ₗ T) (h₁ _ _ _ _)).trans ?_)
  rw [map_smul, mul_smul, mul_smul]
  exact congr(c₁ • $((congrArg N hT).trans ((map_smul N _ _).trans congr(_ • $hN))))

/-- The product `e · (m ⊗ 1)` is bilinear. -/
private theorem stalkProduct_smul_smul {Y : Scheme.{u}} (p : W ⟶ Y) (M : Y.Modules)
    (E : DerivedCategory W.Modules) {n : ℤ} (r : W.presheaf.stalk x) (c : Y.presheaf.stalk (p x))
    (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) n).obj
      ((derivedStalkFunctor x).obj E)) (m : (modulesStalkFunctor Y (p x)).obj M) :
    p.stalkProduct x E M n (r • e) (c • m) =
      r • p.stalkMap x c • p.stalkProduct x E M n e m := by
  refine congr(derivedStalkProduct x E _ n (r • e)
    $((p.pullbackStalkClass x M).map_smulₛₗ c m)).trans ?_
  exact ((derivedStalkProduct x E _ n).map_smul₂ _ _ _).trans
    congr(r • $((derivedStalkProduct x E _ n e).map_smul _ _))

/-- Units can be cancelled in `s' • s • X = c • s • s' • Y`. -/
private theorem eq_smul_of_smul_smul_eq {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V]
    {s s' c : A} (hs : IsUnit (s * s')) {X Y : V} (h : s' • s • X = c • s • s' • Y) :
    X = c • Y :=
  hs.smul_left_cancel.mp <| by
    rw [mul_smul, smul_comm s s', h, smul_comm c s, smul_comm c s', mul_smul]

/-- The class of `e₀ ⊗ 1` over a generalization `v` of `x` is a multiple of the class that
corresponds to `e ⊗ 1`, if the specialization of `e₀` is that multiple of `e`. -/
private theorem extendClass_extendClass_eq_smul (F : DerivedCategory W.Modules)
    [IsIso ((derivedStalkBaseChange h hρ).app F)] {q : ℤ} {a}
    {e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) q).obj
      ((derivedStalkFunctor x).obj F)}
    {e₀ : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) q).obj
      ((derivedStalkFunctor v).obj F)} {r : W.presheaf.stalk x}
    (ha : (homologyFunctor (ModuleCat.{u} K) q).map ((derivedStalkBaseChange h hρ).app F) a =
      extendClass ρ' _ q e) (he₀ : derivedStalkSpecialization h F q e₀ = r • e) :
    extendClass (algebraMap R K) _ q (extendClass ρ _ q e₀) = ρ' r • a := by
  refine (ConcreteCategory.bijective_of_isIso ((homologyFunctor (ModuleCat.{u} K) q).map
    ((derivedStalkBaseChange h hρ).app F))).1 ?_
  rw [homologyMap_derivedStalkBaseChange_extendClass, he₀, map_smulₛₗ, map_smul, ha]

/-- **Products under the base change at a generalization.**  There is a constant `c` in `K` such
that the morphism `((E_v ⊗ᴸ R) ⊗ᴸ_R K) ⊗ᴸ_K (((Lp^*M)_v ⊗ᴸ R) ⊗ᴸ_R K) → (E ⊗ᴸ Lp^*M)_x ⊗ᴸ K`
sends the product of the classes corresponding to `e ⊗ 1` and `m ⊗ 1`, for `e` in `Hⁿ(E_x)` and `m`
in `M_{p(x)}`, to `c • (e · m) ⊗ 1`. -/
theorem exists_homologyMap_derivedStalkTensorBaseChange_product : ∃ c : K,
    ∀ {Y : Scheme.{u}} (p : W ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent]
      (E : DerivedCategory W.Modules) [((homologyFunctor W.Modules n).obj E).IsQuasicoherent]
      [IsIso ((derivedStalkBaseChange h hρ).app E)]
      [IsIso ((derivedStalkBaseChange h hρ).app
        ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M)))]
      (a) (b) (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk x)) n).obj
        ((derivedStalkFunctor x).obj E)) (m : (modulesStalkFunctor Y (p x)).obj M),
      (homologyFunctor (ModuleCat.{u} K) n).map ((derivedStalkBaseChange h hρ).app E) a =
        extendClass ρ' _ n e →
      (homologyFunctor (ModuleCat.{u} K) 0).map ((derivedStalkBaseChange h hρ).app _) b =
        extendClass ρ' _ 0 (p.pullbackStalkClass x M m) →
      (homologyFunctor (ModuleCat.{u} K) (n + 0)).map (derivedStalkTensorBaseChange h hρ E
          ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))) (product _ _ n 0 a b) =
        c • extendClass ρ' _ (n + 0) (p.stalkProduct x E M n e m) := by
  obtain ⟨c, hc⟩ := exists_homologyMap_product_extendClass h hρ n
  refine ⟨c, fun {Y} p M _ E _ _ _ a b e m ha hb ↦ ?_⟩
  obtain ⟨r, e₀, hr, he₀⟩ := exists_derivedStalkSpecialization_eq_smul h e
  obtain ⟨r', m₀, hr', hm₀⟩ := M.exists_stalkSpecialization_eq_smul (h.map p.continuous) m
  let s := ρ' (W.presheaf.stalkSpecializes h r)
  let s' := ρ' (p.stalkMap x (Y.presheaf.stalkSpecializes (h.map p.continuous) r'))
  have hs : IsUnit (s * s') := (hr.map ρ').mul ((hr'.map (p.stalkMap x).hom).map ρ')
  have ha' : extendClass (algebraMap R K) _ n (extendClass ρ _ n e₀) = s • a :=
    extendClass_extendClass_eq_smul h hρ E ha he₀
  have hb' : extendClass (algebraMap R K) _ 0 (extendClass ρ _ 0 (p.pullbackStalkClass v M m₀)) =
      s' • b :=
    extendClass_extendClass_eq_smul h hρ _ hb
      ((p.derivedStalkSpecialization_pullbackStalkClass h M m₀).trans
        ((congrArg _ hm₀).trans (map_smulₛₗ _ _ _)))
  have key := hc p M E e₀ m₀
  have hR : extendClass ρ' _ (n + 0) (p.stalkProduct x E M n (W.presheaf.stalkSpecializes h r • e)
      (Y.presheaf.stalkSpecializes (h.map p.continuous) r' • m)) =
        s • s' • extendClass ρ' _ (n + 0) (p.stalkProduct x E M n e m) := by
    rw [stalkProduct_smul_smul, map_smulₛₗ, map_smulₛₗ]
  rw [ha', hb', he₀, hm₀, hR, map_smul, map_smul, map_smul, LinearMap.smul_apply, map_smul] at key
  exact eq_smul_of_smul_smul_eq hs key

end Product

end AlgebraicGeometry.Scheme
