/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Localization/RelocalizeRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Preliminaries.SitesAndSheaves.Localization.Relocalize

/-!
# Extension of representable presheaves, and connected limits

Let `f : V ⟶ U` be a morphism of a category `C` and `Λ` the extension of presheaves from `C/V` to
`C/U`.

## Main definitions

* `CategoryTheory.OverShriek.relocalizeYonedaIso`: `Λ h_Z` is represented by `Z → V → U`.
* `CategoryTheory.OverShriek.relocalizeYonedaFactorIso`: if `ψ ≫ f = W.hom`, then `h_W` is `Λ h_ψ`.

## Main results

* `CategoryTheory.OverShriek.preservesLimitsOfShape_relocalizePresheafFunctor`: `Λ` preserves
  connected limits.
* `CategoryTheory.OverShriek.exists_eq_relocalizeYonedaFactorIso_comp`: each morphism `h_W ⟶ Λ G`
  comes from a morphism `h_ψ ⟶ G` with `ψ ≫ f = W.hom`.
* `CategoryTheory.OverShriek.isPullback_map_relocalize_of_factor`: the base change of `Λ p` along
  `h_W ⟶ Λ B` is the extension of a base change of `p`.
* `CategoryTheory.OverShriek.presheaf_map_relocalize`,
  `CategoryTheory.OverShriek.presheaf_of_presheaf_map_relocalize`: a property of representable
  morphisms holds for `Λ p` if and only if it holds for `p`.
* `CategoryTheory.OverShriek.relocalize_map_diagonal`: `Λ` sends the diagonal of `p` to the
  diagonal of `Λ p`.

## References

* [Stacks Project, Tag 03HU](https://stacks.math.columbia.edu/tag/03HU)
* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 04BB](https://stacks.math.columbia.edu/tag/04BB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w' v u

namespace CategoryTheory

/-- The functor `Over.map h` preserves connected limits. -/
instance Over.preservesLimitsOfShape_map_of_isConnected {T : Type u} [Category.{v} T]
    {J : Type w} [Category.{w'} J] [IsConnected J] {X Y : T} (h : X ⟶ Y) :
    PreservesLimitsOfShape J (Over.map h) :=
  have : PreservesLimitsOfShape J (Over.map h ⋙ Over.forget Y) :=
    preservesLimitsOfShape_of_natIso (Over.mapForget h).symm
  preservesLimitsOfShape_of_reflects_of_preserves (Over.map h) (Over.forget Y)

namespace OverShriek

variable {C : Type u} [Category.{v} C] {U V : C} (f : V ⟶ U)

/-- The functor from presheaves on `C/U` to presheaves over `h_U` is an equivalence. -/
instance isEquivalence_presheafFunctorToOver :
    (presheafFunctorToOver (U := U) (C := C)).IsEquivalence :=
  (presheafEquivalence (U := U)).isEquivalence_functor

/-- The functor from presheaves over `h_U` to presheaves on `C/U` is an equivalence. -/
instance isEquivalence_fiberFunctor_id :
    (fiberFunctor (𝟙 (yoneda.obj U)) (C := C)).IsEquivalence :=
  (presheafEquivalence (U := U)).isEquivalence_inverse

/-- The extension of presheaves along `f : V ⟶ U` preserves connected limits. -/
instance preservesLimitsOfShape_relocalizePresheafFunctor
    {J : Type w} [Category.{w'} J] [IsConnected J] :
    PreservesLimitsOfShape J (relocalizePresheafFunctor f) :=
  inferInstanceAs (PreservesLimitsOfShape J
    (presheafFunctorToOver ⋙ Over.map (yoneda.map f) ⋙ fiberFunctor (𝟙 (yoneda.obj U))))

/-- The morphism `Λ h_Z ⟶ h_{Z → V → U}` that sends a section to its morphism to `Z`. -/
def relocalizeYonedaHom :
    yoneda ⋙ relocalizePresheafFunctor f ⟶ Over.map f ⋙ yoneda where
  app Z :=
    { app := fun W ↦ ↾fun p ↦ Over.homMk p.val.snd.left
        ((Category.assoc p.val.snd.left Z.hom f).symm.trans
          ((congrArg (fun t ↦ t ≫ f) (Over.w p.val.snd)).trans p.2))
      naturality := fun _ _ _ ↦ by ext p; exact Over.OverMorphism.ext rfl }
  naturality Z Z' k := by ext W p; exact Over.OverMorphism.ext rfl

/-- The morphism `Λ h_Z ⟶ h_{Z → V → U}` is bijective on sections. -/
theorem bijective_relocalizeYonedaHom_app_app (Z : Over V) (W : (Over U)ᵒᵖ) :
    Function.Bijective (((relocalizeYonedaHom f).app Z).app W) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨ψ, s⟩, h⟩ ⟨⟨ψ', s'⟩, h'⟩ he
    have hl : s.left = s'.left := congrArg Over.Hom.left he
    have hψ : ψ = ψ' :=
      (Over.w s).symm.trans ((congrArg (fun t ↦ t ≫ Z.hom) hl).trans (Over.w s'))
    subst hψ
    exact Subtype.ext (congrArg (Sigma.mk ψ) (Over.OverMorphism.ext hl))
  · intro t
    refine ⟨⟨⟨t.left ≫ Z.hom, Over.homMk t.left rfl⟩,
      (Category.assoc t.left Z.hom f).trans (Over.w t)⟩, ?_⟩
    exact Over.OverMorphism.ext rfl

/-- The morphism `Λ h_Z ⟶ h_{Z → V → U}` is an isomorphism on sections. -/
instance isIso_relocalizeYonedaHom_app_app (Z : Over V) (W : (Over U)ᵒᵖ) :
    IsIso (((relocalizeYonedaHom f).app Z).app W) :=
  (isIso_iff_bijective _).2 (bijective_relocalizeYonedaHom_app_app f Z W)

/-- The morphism `Λ h_Z ⟶ h_{Z → V → U}` is an isomorphism. -/
instance isIso_relocalizeYonedaHom_app (Z : Over V) :
    IsIso ((relocalizeYonedaHom f).app Z) :=
  NatIso.isIso_of_isIso_app _

/-- The natural transformation `Λ h_Z ⟶ h_{Z → V → U}` is an isomorphism. -/
instance isIso_relocalizeYonedaHom : IsIso (relocalizeYonedaHom f) :=
  NatIso.isIso_of_isIso_app _

/-- The extension `Λ h_Z` of a representable presheaf is represented by `Z → V → U`, naturally in
`Z`. -/
noncomputable def relocalizeYonedaIso :
    yoneda ⋙ relocalizePresheafFunctor f ≅ Over.map f ⋙ yoneda :=
  asIso (relocalizeYonedaHom f)

/-- If `ψ ≫ f = W.hom`, then `W` is the image of `ψ` under `C/V ⥤ C/U`. -/
def relocalizeFactorIso {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    W ≅ (Over.map f).obj (Over.mk ψ) :=
  Over.isoMk (Iso.refl W.left) (by simpa using h)

/-- If `ψ ≫ f = W.hom`, then `h_W` is isomorphic to `Λ h_ψ`. -/
noncomputable def relocalizeYonedaFactorIso {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    yoneda.obj W ≅ (relocalizePresheafFunctor f).obj (yoneda.obj (Over.mk ψ)) :=
  yoneda.mapIso (relocalizeFactorIso f h) ≪≫ ((relocalizeYonedaIso f).app (Over.mk ψ)).symm

/-- If `ψ ≫ f = W.hom`, the morphism `h_W ⟶ Λ h_ψ` of the section `(ψ, 𝟙)` of `Λ h_ψ` over `W`. -/
noncomputable def relocalizeYonedaFactorHom {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    yoneda.obj W ⟶ (relocalizePresheafFunctor f).obj (yoneda.obj (Over.mk ψ)) :=
  yonedaEquiv.symm ⟨⟨ψ, 𝟙 (Over.mk ψ)⟩, h⟩

/-- The section of `relocalizeYonedaFactorHom` is `(ψ, 𝟙)`. -/
private theorem yonedaEquiv_relocalizeYonedaFactorHom {W : Over U} {ψ : W.left ⟶ V}
    (h : ψ ≫ f = W.hom) :
    yonedaEquiv (relocalizeYonedaFactorHom f h) =
      (⟨⟨ψ, 𝟙 (Over.mk ψ)⟩, h⟩ :
        ((relocalizePresheafFunctor f).obj (yoneda.obj (Over.mk ψ))).obj (op W)) :=
  yonedaEquiv.apply_symm_apply _

/-- The composite `h_W ⟶ Λ h_ψ ⟶ h_{ψ ≫ f}` is the identification of `W` with `ψ ≫ f`. -/
theorem relocalizeYonedaFactorHom_comp {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    relocalizeYonedaFactorHom f h ≫ (relocalizeYonedaHom f).app (Over.mk ψ) =
      yoneda.map (relocalizeFactorIso f h).hom := by
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_relocalizeYonedaFactorHom]
  exact Over.OverMorphism.ext rfl

/-- The isomorphism `h_W ≅ Λ h_ψ` is given by the section `(ψ, 𝟙)`. -/
theorem relocalizeYonedaFactorIso_hom {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    (relocalizeYonedaFactorIso f h).hom = relocalizeYonedaFactorHom f h := by
  have hinv : (relocalizeYonedaHom f).app (Over.mk ψ) ≫
      ((relocalizeYonedaIso f).app (Over.mk ψ)).inv = 𝟙 _ :=
    ((relocalizeYonedaIso f).app (Over.mk ψ)).hom_inv_id
  rw [relocalizeYonedaFactorIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    ← relocalizeYonedaFactorHom_comp f h, Category.assoc, hinv]
  exact Category.comp_id _

/-- For each morphism `h_W ⟶ Λ G` there are `ψ` with `ψ ≫ f = W.hom` and `σ : h_ψ ⟶ G` such that it
is `h_W ≅ Λ h_ψ` followed by `Λ σ`. -/
theorem exists_eq_relocalizeYonedaFactorIso_comp {G : (Over V)ᵒᵖ ⥤ Type v} {W : Over U}
    (g : yoneda.obj W ⟶ (relocalizePresheafFunctor f).obj G) :
    ∃ (ψ : W.left ⟶ V) (h : ψ ≫ f = W.hom) (σ : yoneda.obj (Over.mk ψ) ⟶ G),
      g = (relocalizeYonedaFactorIso f h).hom ≫ (relocalizePresheafFunctor f).map σ := by
  set p := yonedaEquiv g with hp
  refine ⟨p.val.fst, p.2, yonedaEquiv.symm p.val.snd, ?_⟩
  have main : g = relocalizeYonedaFactorHom f p.2 ≫
      (relocalizePresheafFunctor f).map (yonedaEquiv.symm p.val.snd) := by
    refine yonedaEquiv.injective ?_
    have hsigma : (yonedaEquiv.symm p.val.snd).app (op (Over.mk p.val.fst))
          (𝟙 (Over.mk p.val.fst)) = p.val.snd :=
      yonedaEquiv.apply_symm_apply _
    rw [yonedaEquiv_comp, yonedaEquiv_relocalizeYonedaFactorHom, ← hp]
    exact Subtype.ext (congrArg (Sigma.mk p.val.fst) hsigma.symm)
  exact main.trans
    (congrArg (fun t ↦ t ≫ (relocalizePresheafFunctor f).map (yonedaEquiv.symm p.val.snd))
      (relocalizeYonedaFactorIso_hom f p.2).symm)

/-- The inverse of `h_W ≅ Λ h_ψ` is `Λ h_ψ ≅ h_{ψ ≫ f}` followed by the identification of `ψ ≫ f`
with `W`. -/
theorem relocalizeYonedaFactorIso_inv {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) :
    (relocalizeYonedaFactorIso f h).inv =
      (relocalizeYonedaIso f).hom.app (Over.mk ψ) ≫ yoneda.map (relocalizeFactorIso f h).inv := by
  simp [relocalizeYonedaFactorIso]

/-- Let `g : h_W ⟶ Λ B` be `h_W ≅ Λ h_ψ` followed by `Λ σ`. If `h_b` is the base change of `p : A ⟶
B` along `σ`, then the object `b → V → U` represents the base change of `Λ p` along `g`. -/
theorem isPullback_map_relocalize_of_factor {A B : (Over V)ᵒᵖ ⥤ Type v} {p : A ⟶ B}
    {W : Over U} {ψ : W.left ⟶ V} (h : ψ ≫ f = W.hom) {σ : yoneda.obj (Over.mk ψ) ⟶ B}
    {g : yoneda.obj W ⟶ (relocalizePresheafFunctor f).obj B}
    (hg : g = (relocalizeYonedaFactorIso f h).hom ≫ (relocalizePresheafFunctor f).map σ)
    {b : Over V} {snd₀ : b ⟶ Over.mk ψ} {fst₀ : yoneda.obj b ⟶ A}
    (hpb : IsPullback fst₀ (yoneda.map snd₀) p σ) :
    IsPullback (((relocalizeYonedaIso f).app b).inv ≫ (relocalizePresheafFunctor f).map fst₀)
      (yoneda.map ((Over.map f).map snd₀ ≫ (relocalizeFactorIso f h).inv))
      ((relocalizePresheafFunctor f).map p) g := by
  refine (hpb.map (relocalizePresheafFunctor f)).of_iso
    ((relocalizeYonedaIso f).app b) (Iso.refl _) (relocalizeYonedaFactorIso f h).symm
    (Iso.refl _) (by simp) ?_ (by simp) ?_
  · rw [Iso.symm_hom, relocalizeYonedaFactorIso_inv, Functor.map_comp,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (fun t ↦ t ≫ yoneda.map (relocalizeFactorIso f h).inv)
      ((relocalizeYonedaIso f).hom.naturality snd₀)
  · simp [hg]

/-- Let `P₁` and `P₂` be properties of morphisms of `C/V` and `C/U` such that `P₁ k` implies `P₂`
for the image of `k`. If `p` is representable with property `P₁`, then `Λ p` is representable with
property `P₂`. -/
theorem presheaf_map_relocalize {P₁ : MorphismProperty (Over V)} {P₂ : MorphismProperty (Over U)}
    [P₂.RespectsIso] (hP : ∀ {a b : Over V} (k : a ⟶ b), P₁ k → P₂ ((Over.map f).map k))
    {A B : (Over V)ᵒᵖ ⥤ Type v} {p : A ⟶ B} (hp : MorphismProperty.presheaf P₁ p) :
    MorphismProperty.presheaf P₂ ((relocalizePresheafFunctor f).map p) := by
  refine ⟨fun W g ↦ ?_, fun W b' g fst snd hsq ↦ ?_⟩
  · obtain ⟨ψ, h, σ, hg⟩ := exists_eq_relocalizeYonedaFactorIso_comp f g
    obtain ⟨b, snd₀, fst₀, hpb⟩ := hp.rep σ
    exact ⟨(Over.map f).obj b, (Over.map f).map snd₀ ≫ (relocalizeFactorIso f h).inv, _,
      isPullback_map_relocalize_of_factor f h hg hpb⟩
  · obtain ⟨ψ, h, σ, hg⟩ := exists_eq_relocalizeYonedaFactorIso_comp f g
    obtain ⟨b, snd₀, fst₀, hpb⟩ := hp.rep σ
    have hsq₂ := isPullback_map_relocalize_of_factor f h hg hpb
    have hsnd : (yoneda.preimageIso (hsq.isoIsPullback _ _ hsq₂)).hom ≫
        ((Over.map f).map snd₀ ≫ (relocalizeFactorIso f h).inv) = snd := by
      refine yoneda.map_injective ?_
      rw [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage]
      exact hsq.isoIsPullback_hom_snd _ _ hsq₂
    rw [← hsnd, P₂.cancel_left_of_respectsIso, P₂.cancel_right_of_respectsIso]
    exact hP snd₀ (hp.property σ fst₀ snd₀ hpb)

/-- Let `P₁` and `P₂` be properties of morphisms of `C/V` and `C/U` such that `P₂` for the image of
`k` implies `P₁ k`. If `p` is representable and `Λ p` has property `P₂`, then `p` has property `P₁`.
-/
theorem presheaf_of_presheaf_map_relocalize
    {P₁ : MorphismProperty (Over V)} {P₂ : MorphismProperty (Over U)} [P₂.RespectsIso]
    (hP : ∀ {a b : Over V} (k : a ⟶ b), P₂ ((Over.map f).map k) → P₁ k)
    {A B : (Over V)ᵒᵖ ⥤ Type v} {p : A ⟶ B} (hrep : yoneda.relativelyRepresentable p)
    (hp : MorphismProperty.presheaf P₂ ((relocalizePresheafFunctor f).map p)) :
    MorphismProperty.presheaf P₁ p := by
  refine ⟨hrep, fun a b σ fst snd hsq ↦ ?_⟩
  have h : (a.hom : a.left ⟶ V) ≫ f = ((Over.map f).obj a).hom := rfl
  have key := hp.property _ _ _ (isPullback_map_relocalize_of_factor f
    (W := (Over.map f).obj a) (ψ := a.hom) h (σ := σ) (snd₀ := snd) (fst₀ := fst) rfl hsq)
  exact hP snd ((P₂.cancel_right_of_respectsIso _ _).1 key)

/-- The extension of the diagonal of `p` is the diagonal of `Λ p`, under the isomorphism of `Λ` of
the fibre product with the fibre product. -/
theorem relocalize_map_diagonal {A B : (Over V)ᵒᵖ ⥤ Type v} (p : A ⟶ B) :
    (relocalizePresheafFunctor f).map (pullback.diagonal p) ≫
        (PreservesPullback.iso (relocalizePresheafFunctor f) p p).hom =
      pullback.diagonal ((relocalizePresheafFunctor f).map p) := by
  refine pullback.hom_ext ?_ ?_ <;> simp [← Functor.map_comp]

end OverShriek

end CategoryTheory
