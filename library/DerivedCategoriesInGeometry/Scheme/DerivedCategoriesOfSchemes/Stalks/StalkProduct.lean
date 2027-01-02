/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.ProductWithGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FibreTensorStalkInstance
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
import Preliminaries.CommutativeAlgebra.LinearAlgebra.TensorProduct.RankOne

/-!
# Products on the stalks of a derived tensor product with a pullback

Let `p : W → Y` be a morphism of schemes, `v` a point of `W`, `E` an object of `D(W)` and `M` a
module on `Y`.  The stalk at `v` of `E ⊗ᴸ Lp^*M` is `E_v ⊗ᴸ (M_{p(v)} ⊗ᴸ 𝒪_{W,v})`
([Stacks, Tags 06YB and 01CB]).  This file constructs the product of a class of `Hⁿ(E_v)` with an
element of `M_{p(v)}`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.bijective_tensorStalkProduct`: this map is bijective if `M` is free
  of rank one at `p(v)`.
* `AlgebraicGeometry.Scheme.Hom.existsUnique_addEquiv_stalkProduct`: for two morphisms from `W`
  and modules that are free of rank one at the images of `v`, an isomorphism between the derived
  tensor products with `E` is, at `v`, the product of the identity with a unique isomorphism of the
  stalks of the modules.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01CB, 068G and 06YB.

## Tags

derived tensor product, stalk, derived pullback
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory DerivedCategory RingTheory.TorProducts
  CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
open DCAG.ModuleSkyscraper (modulesStalkFunctor)
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {W Y : Scheme.{u}} (p : W ⟶ Y) (v : W)

/-- The map `m ↦ m ⊗ 1` sends a basis of a stalk of rank one to a free generator. -/
theorem isFreeGenerator_pullbackStalkClass {M : Y.Modules}
    (e : Y.presheaf.stalk (p v) ≃ₗ[Y.presheaf.stalk (p v)] (modulesStalkFunctor Y (p v)).obj M) :
    IsFreeGenerator (p.pullbackStalkClass v M (e 1)) :=
  ((isFreeGenerator_single e).extendClass (p.stalkMap v).hom).map_iso
    (p.derivedPullbackSingleStalkIso v M).symm

/-- On `a ⊗ m` the map `tensorStalkProduct` is the product of `a` and `m`. -/
@[simp]
theorem tensorStalkProduct_tmul (E : DerivedCategory W.Modules) (M : Y.Modules) (n : ℤ)
    (a : (ModuleCat.restrictScalars (p.stalkMap v).hom).obj
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E))) (m : (modulesStalkFunctor Y (p v)).obj M) :
    p.tensorStalkProduct v E M n (a ⊗ₜ m) = p.stalkProduct v E M n a m :=
  rfl

/-- If `M` is free of rank one at `p(v)`, then the product identifies `Hⁿ(E_v) ⊗ M_{p(v)}` with
`Hⁿ((E ⊗ᴸ Lp^*M)_v)`. -/
theorem bijective_tensorStalkProduct (E : DerivedCategory W.Modules) {M : Y.Modules} {n : ℤ}
    [_root_.IsNoetherian (W.presheaf.stalk v)
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E))]
    (e : Y.presheaf.stalk (p v) ≃ₗ[Y.presheaf.stalk (p v)] (modulesStalkFunctor Y (p v)).obj M) :
    Function.Bijective (p.tensorStalkProduct v E M n) := by
  let j := (TensorProduct.rid (Y.presheaf.stalk (p v))
    ((ModuleCat.restrictScalars (p.stalkMap v).hom).obj
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E)))).symm ≪≫ₗ TensorProduct.congr (.refl _ _) e
  refine (Function.Bijective.of_comp_iff _ j.bijective).mp ?_
  exact ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).mapIso
    (derivedStalkTensorIso W v E
      ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))).symm)
      |>.toLinearEquiv.bijective.comp
        (bijective_product_of_isFreeGenerator _ n (p.isFreeGenerator_pullbackStalkClass v e))

/-- If `M` is free of rank one at `p(v)` and `Hⁿ(E_v)` vanishes, then so does `Hⁿ` of the stalk at
`v` of `E ⊗ᴸ Lp^*M`. -/
theorem isZero_homology_stalk_derivedTensor (E : DerivedCategory W.Modules) {M : Y.Modules} {n : ℤ}
    (e : Y.presheaf.stalk (p v) ≃ₗ[Y.presheaf.stalk (p v)] (modulesStalkFunctor Y (p v)).obj M)
    (h : Limits.IsZero ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E))) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.toRingedSpace.sheaf).obj
          E).obj ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))))) := by
  have := ModuleCat.subsingleton_of_isZero h
  have hb := bijective_product_of_isFreeGenerator ((derivedStalkFunctor v).obj E) n
    (p.isFreeGenerator_pullbackStalkClass v e)
  have h' := (ModuleCat.isZero_iff_subsingleton.mpr hb.surjective.subsingleton).of_iso
    ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).mapIso
      (derivedStalkTensorIso W v E ((derivedPullback p).obj ((singleFunctor Y.Modules 0).obj M))))
  rwa [add_zero] at h'

/-- If the local rings of `Y` and of `Y'` act on `Hⁿ(E_v)` compatibly along `σ`, then they do so on
the products with the elements of a stalk of a module on `Y'`. -/
private theorem smul_tensorStalkProduct {Y Y' : Scheme.{u}} (p : W ⟶ Y) (p' : W ⟶ Y')
    (E : DerivedCategory W.Modules) {M : Y'.Modules} {n : ℤ}
    (σ : Y.presheaf.stalk (p v) → Y'.presheaf.stalk (p' v))
    (hσ : ∀ c (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E)), (p.stalkMap v).hom c • e = (p'.stalkMap v).hom (σ c) • e)
    (c z) : (show (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).obj _ from
      (p.stalkMap v).hom c • p'.tensorStalkProduct v E M n z) =
        p'.tensorStalkProduct v E M n (σ c • z) := by
  let μ := (product ((derivedStalkFunctor v).obj E)
    ((derivedStalkFunctor v).obj ((derivedPullback p').obj ((singleFunctor Y'.Modules 0).obj M))) n
      0).compr₂
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).map
        (derivedStalkTensorIso W v E _).inv).hom
  induction z using TensorProduct.inductionOn with
  | tmul e m =>
    exact congr($(μ.map_smul ((p.stalkMap v).hom c) e) _).symm.trans
      congr(p'.stalkProduct v E M n $(hσ c e) m)
  | add x y hx hy =>
    exact ((congrArg _ (map_add _ x y)).trans (smul_add _ _ _)).trans
      (congr($hx + $hy).trans ((map_add _ _ _).symm.trans (congrArg _ (smul_add _ x y).symm)))

/-- **An isomorphism of the derived tensor products with two pullbacks at a point.**  Let `p₁` and
`p₂` be morphisms from `W`, and `M₁` and `M₂` modules whose stalks at the images of `v` are free of
rank one.  Suppose the local rings at these images act on `Hⁿ(E_v)`, which is free of rank one over
the first, through an isomorphism `σ` between them.  Then every isomorphism `θ` from
`E ⊗ᴸ Lp₁^*M₁` to `E ⊗ᴸ Lp₂^*M₂` is on `Hⁿ` of the stalks at `v` the product of the identity of
`Hⁿ(E_v)` with a unique isomorphism `ψ` of the stalks of `M₁` and `M₂` that is linear along `σ`. -/
theorem existsUnique_addEquiv_stalkProduct {Y₁ Y₂ : Scheme.{u}} (p₁ : W ⟶ Y₁) (p₂ : W ⟶ Y₂)
    (E : DerivedCategory W.Modules) {M₁ : Y₁.Modules} {M₂ : Y₂.Modules} {n : ℤ}
    [_root_.IsNoetherian (W.presheaf.stalk v)
      ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
        ((derivedStalkFunctor v).obj E))]
    (σ : Y₁.presheaf.stalk (p₁ v) ≃+* Y₂.presheaf.stalk (p₂ v))
    {e₀ : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E)}
    (he : Function.Bijective fun c ↦ (p₁.stalkMap v).hom c • e₀)
    (hσ : ∀ c (e : (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
      ((derivedStalkFunctor v).obj E)), (p₁.stalkMap v).hom c • e = (p₂.stalkMap v).hom (σ c) • e)
    (e₁ : Y₁.presheaf.stalk (p₁ v) ≃ₗ[Y₁.presheaf.stalk (p₁ v)]
      (modulesStalkFunctor Y₁ (p₁ v)).obj M₁)
    (e₂ : Y₂.presheaf.stalk (p₂ v) ≃ₗ[Y₂.presheaf.stalk (p₂ v)]
      (modulesStalkFunctor Y₂ (p₂ v)).obj M₂)
    (θ : ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.toRingedSpace.sheaf).obj
        E).obj ((derivedPullback p₁).obj ((singleFunctor Y₁.Modules 0).obj M₁)) ≅
      ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor W.toRingedSpace.sheaf).obj
        E).obj ((derivedPullback p₂).obj ((singleFunctor Y₂.Modules 0).obj M₂))) :
    ∃! ψ : (modulesStalkFunctor Y₁ (p₁ v)).obj M₁ ≃+ (modulesStalkFunctor Y₂ (p₂ v)).obj M₂,
      (∀ c m, ψ (c • m) = σ c • ψ m) ∧
      ∀ e m, (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).map
          ((derivedStalkFunctor v).map θ.hom) (p₁.stalkProduct v E M₁ n e m) =
        p₂.stalkProduct v E M₂ n e (ψ m) := by
  let H := (homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) n).obj
    ((derivedStalkFunctor v).obj E)
  let T₁ := AddEquiv.ofBijective _ (p₁.bijective_tensorStalkProduct v E (n := n) e₁)
  let T₂ := AddEquiv.ofBijective _ (p₂.bijective_tensorStalkProduct v E (n := n) e₂)
  let Θ := ((homologyFunctor (ModuleCat.{u} (W.presheaf.stalk v)) (n + 0)).mapIso
    ((derivedStalkFunctor v).mapIso θ)).toLinearEquiv
  -- the stalk of `θ` as an isomorphism from `Hⁿ(E_v) ⊗ M₁` to `Hⁿ(E_v) ⊗ M₂`
  let θ' := T₁.trans (Θ.toAddEquiv.trans T₂.symm)
  have h := TensorProduct.existsUnique_addEquiv_tmul σ
    (H₁ := (ModuleCat.restrictScalars (p₁.stalkMap v).hom).obj H)
    (H₂ := (ModuleCat.restrictScalars (p₂.stalkMap v).hom).obj H)
    (AddEquiv.refl H) hσ he θ' fun c z ↦ T₂.injective ?_
  · refine (existsUnique_congr fun ψ ↦ and_congr_right fun _ ↦ forall₂_congr fun e m ↦ ?_).mp h
    exact T₂.symm_apply_eq
  · refine (T₂.apply_symm_apply _).trans
      (Eq.trans ?_ (smul_tensorStalkProduct v p₁ p₂ E σ hσ c (θ' z)))
    refine (congrArg Θ (map_smul (p₁.tensorStalkProduct v E M₁ n) c z)).trans
      ((Θ.map_smul ((p₁.stalkMap v).hom c) (T₁ z)).trans ?_)
    exact congr((p₁.stalkMap v).hom c • $((T₂.apply_symm_apply (Θ (T₁ z))).symm))

end AlgebraicGeometry.Scheme.Hom
