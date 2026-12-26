/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Basic
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Compactness against direct sums indexed by a given universe

The compactness `IsCompactAb.{w} K` of [LP26, §2.1.2] (`sec:prelim_generation`), for direct sums
indexed by `Type w`: for every family `E : I → C`, `I : Type w`, with a direct sum, the map
`⨁ i, (K ⟶ E i) → (K ⟶ ∐ E)`, `(f_i) ↦ ∑ f_i ≫ ι_i`, is bijective (Stacks 07LS).  The universe `w`
is independent of the universe `v` of the morphisms: AxiomMath's derived categories `D(𝒪_X)` have
morphisms in `Type (u + 1)` and direct sums indexed by `Type u` only.

## Main results

* `FourierMukai.WeakApproximability.isCompactAb_iff_bijective_of_isColimit`: compactness tested on
  arbitrary colimit cofans.
* `FourierMukai.WeakApproximability.isCompactAb_of_iso`,
  `FourierMukai.WeakApproximability.isCompactAb_of_isZero`: invariance under isomorphism, and zero
  objects.
* `FourierMukai.WeakApproximability.isCompactAb_leftAdjoint_obj`: a left adjoint whose right adjoint
  is additive and preserves `Type w`-indexed coproducts preserves compactness; the two categories
  may have different Hom universes.
* `FourierMukai.WeakApproximability.isCompactAb_functor_obj_iff`: invariance under additive
  equivalences.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- The finite-support comparison map `⨁ i, (K ⟶ f i) → (K ⟶ c.pt)` of a cofan. -/
noncomputable abbrev sumMap (K : C) {I : Type w} [DecidableEq I] {f : I → C} (c : Cofan f) :
    (DirectSum I fun i => (K ⟶ f i)) →+ (K ⟶ c.pt) :=
  DirectSum.toAddMonoid fun i => Preadditive.rightComp K (c.inj i)

/-- Compactness tested on an arbitrary colimit cofan: the comparison map for a colimit cofan
`c` is the one for the chosen coproduct, followed by the isomorphism `∐ f ≅ c.pt`. -/
theorem bijective_sumMap_of_isColimit {K : C} (hK : IsCompactAb.{w} K) {I : Type w}
    [DecidableEq I] {f : I → C} {c : Cofan f} (hc : IsColimit c) :
    Function.Bijective (sumMap K c) := by
  have : HasCoproduct f := ⟨⟨⟨c, hc⟩⟩⟩
  let e : ∐ f ≅ c.pt := colimit.isoColimitCocone ⟨c, hc⟩
  have he : ∀ i, Sigma.ι f i ≫ e.hom = c.inj i := fun i =>
    colimit.isoColimitCocone_ι_hom ⟨c, hc⟩ (Discrete.mk i)
  have hpost : Function.Bijective (Preadditive.rightComp K e.hom) :=
    ⟨fun a b hab => by
        change a ≫ e.hom = b ≫ e.hom at hab
        simpa using congrArg (· ≫ e.inv) hab,
      fun g => ⟨g ≫ e.inv, by change (g ≫ e.inv) ≫ e.hom = g; simp⟩⟩
  have hcomp : (Preadditive.rightComp K e.hom).comp
      (DirectSum.toAddMonoid fun i => Preadditive.rightComp K (Sigma.ι f i)) = sumMap K c := by
    apply DirectSum.addHom_ext
    intro i y
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, ← he]
    exact Category.assoc _ _ _
  rw [← hcomp, AddMonoidHom.coe_comp]
  exact hpost.comp (hK.bijective f)

/-- Compactness is the bijectivity of the comparison map for every colimit cofan of every
`Type w`-indexed family. -/
theorem isCompactAb_iff_bijective_of_isColimit (K : C) :
    IsCompactAb.{w} K ↔ ∀ (I : Type w) [DecidableEq I] (f : I → C) (c : Cofan f),
      IsColimit c → Function.Bijective (sumMap K c) := by
  refine ⟨fun hK I _ f c hc => bijective_sumMap_of_isColimit hK hc, fun h => ⟨?_⟩⟩
  intro I _ E _
  exact h I E (Cofan.mk (∐ E) (Sigma.ι E)) (colimit.isColimit (Discrete.functor E))

/-- Bijectivity transfers along a square of additive maps whose vertical maps are additive
equivalences. -/
lemma bijective_of_comm {A B A' B' : Type*} [AddCommMonoid A] [AddCommMonoid B]
    [AddCommMonoid A'] [AddCommMonoid B'] (f : A →+ B) (g : A' →+ B') (α : A' ≃+ A)
    (β : B' ≃+ B) (h : ∀ x, β (g x) = f (α x)) (hf : Function.Bijective f) :
    Function.Bijective g := by
  have hg : ⇑g = β.symm ∘ f ∘ α := funext fun x => by
    simp only [Function.comp_apply, ← h, AddEquiv.symm_apply_apply]
  rw [hg]
  exact β.symm.bijective.comp (hf.comp α.bijective)

lemma mapRange_addEquiv_of {ι : Type*} [DecidableEq ι] {β γ : ι → Type*}
    [∀ i, AddCommMonoid (β i)] [∀ i, AddCommMonoid (γ i)] (φ : ∀ i, β i ≃+ γ i) (i : ι)
    (y : β i) :
    DFinsupp.mapRange.addEquiv φ (DirectSum.of β i y) = DirectSum.of γ i (φ i y) :=
  DFinsupp.mapRange_single (hf := fun i => map_zero (φ i))

/-- Compactness is invariant under isomorphism. -/
theorem isCompactAb_of_iso {X Y : C} (e : X ≅ Y) (hX : IsCompactAb.{w} X) :
    IsCompactAb.{w} Y := by
  constructor
  intro I _ E _
  let φi : ∀ i, (Y ⟶ E i) ≃+ (X ⟶ E i) := fun i =>
    { toFun := fun g => e.hom ≫ g
      invFun := fun g => e.inv ≫ g
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      map_add' := fun a b => Preadditive.comp_add _ _ _ _ _ _ }
  let ψ : (Y ⟶ ∐ E) ≃+ (X ⟶ ∐ E) :=
    { toFun := fun g => e.hom ≫ g
      invFun := fun g => e.inv ≫ g
      left_inv := fun g => by simp
      right_inv := fun g => by simp
      map_add' := fun a b => Preadditive.comp_add _ _ _ _ _ _ }
  refine bijective_of_comm _ _ (DFinsupp.mapRange.addEquiv φi) ψ (fun x => ?_) (hX.bijective E)
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i g =>
    rw [mapRange_addEquiv_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
    exact (Category.assoc _ _ _).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Zero objects are compact. -/
theorem isCompactAb_of_isZero {X : C} (hX : IsZero X) : IsCompactAb.{w} X := by
  constructor
  intro I _ E _
  have : ∀ Y : C, Subsingleton (X ⟶ Y) := fun Y => ⟨fun a b => hX.eq_of_src a b⟩
  have : Subsingleton (DirectSum I fun i => (X ⟶ E i)) :=
    ⟨fun a b => DFinsupp.ext fun i => Subsingleton.elim _ _⟩
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun g => ⟨0, Subsingleton.elim _ _⟩⟩

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- **Compactness along an adjunction**, across Hom universes: if `F ⊣ G` with `G` additive and
preserving `Type w`-indexed coproducts, then `F` sends compact objects to compact objects.
The Hom groups `F X ⟶ E i` and `X ⟶ G E i` are identified by the adjunction, naturally in
`E i`, and `G` carries the direct sum of `E` to a direct sum of the `G E i`. -/
theorem isCompactAb_leftAdjoint_obj {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Additive]
    [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] {X : C}
    (hX : IsCompactAb.{w} X) : IsCompactAb.{w} (F.obj X) := by
  constructor
  intro I _ E _
  let c : Cofan E := Cofan.mk (∐ E) (Sigma.ι E)
  have hc : IsColimit c := colimit.isColimit (Discrete.functor E)
  let cG : Cofan (fun i => G.obj (E i)) := Cofan.mk (G.obj c.pt) fun i => G.map (c.inj i)
  have hcG : IsColimit cG :=
    (Cofan.isColimitMapCoconeEquiv G E c) (isColimitOfPreserves G hc)
  let φi : ∀ i, (F.obj X ⟶ E i) ≃+ (X ⟶ G.obj (E i)) := fun i =>
    { adj.homEquiv X (E i) with
      map_add' := fun a b => by
        simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, G.map_add,
          Preadditive.comp_add] }
  let ψ : (F.obj X ⟶ ∐ E) ≃+ (X ⟶ G.obj (∐ E)) :=
    { adj.homEquiv X (∐ E) with
      map_add' := fun a b => by
        simp only [Equiv.toFun_as_coe, Adjunction.homEquiv_unit, G.map_add,
          Preadditive.comp_add] }
  refine bijective_of_comm _ _ (DFinsupp.mapRange.addEquiv φi) ψ (fun x => ?_)
    (bijective_sumMap_of_isColimit hX hcG)
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i g =>
    rw [mapRange_addEquiv_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
    exact adj.homEquiv_naturality_right g (Sigma.ι E i)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **Compactness is invariant under additive equivalences**, across Hom universes. -/
theorem isCompactAb_functor_obj_iff (e : C ≌ D) [e.functor.Additive] (X : C) :
    IsCompactAb.{w} (e.functor.obj X) ↔ IsCompactAb.{w} X := by
  have : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) e.inverse := fun _ =>
    e.symm.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) e.functor := fun _ =>
    e.toAdjunction.leftAdjoint_preservesColimits.preservesColimitsOfShape
  have : e.symm.inverse.Additive := inferInstanceAs e.functor.Additive
  have : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) e.symm.inverse := fun J =>
    inferInstanceAs (PreservesColimitsOfShape (Discrete J) e.functor)
  constructor
  · intro h
    exact isCompactAb_of_iso (e.unitIso.app X).symm
      (isCompactAb_leftAdjoint_obj e.symm.toAdjunction h)
  · exact isCompactAb_leftAdjoint_obj e.toAdjunction

end FourierMukai.WeakApproximability

#print axioms FourierMukai.WeakApproximability.isCompactAb_functor_obj_iff
