/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/CountableCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Localization.Pi
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Localizations and families of objects

Let `Lⱼ : Cⱼ ⥤ Dⱼ` be a family of localization functors, for morphism properties `Wⱼ` that have a
calculus of left fractions.  Then the functor `∏ Cⱼ ⥤ ∏ Dⱼ` is a localization functor.
`CategoryTheory.Functor.IsLocalization.pi` is this for finite families, without the assumption on
`Wⱼ`.

It follows that a localization functor for such a property `W` preserves products, respectively
coproducts, of a given size if `W` is stable under them.

## Main results

* `CategoryTheory.Functor.IsLocalization.pi_of_hasLeftCalculusOfFractions`: a product of
  localization functors is a localization functor.
* `CategoryTheory.Localization.preservesProductsOfShape_of_hasLeftCalculusOfFractions`,
  `CategoryTheory.Localization.preservesCoproductsOfShape_of_hasLeftCalculusOfFractions`: the
  localization functor preserves products and coproducts.
-/

@[expose] public section

namespace CategoryTheory

open Limits

section Pi

variable {J : Type*} {C D : J → Type*} [∀ j, Category* (C j)] [∀ j, Category* (D j)]
  (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j))

/-- A product of morphism properties with a calculus of left fractions has a calculus of left
fractions. -/
instance MorphismProperty.instHasLeftCalculusOfFractionsPi
    [∀ j, (W j).HasLeftCalculusOfFractions] :
    (MorphismProperty.pi W).HasLeftCalculusOfFractions where
  id_mem X j := (W j).id_mem (X j)
  comp_mem f g hf hg j := (W j).comp_mem (f j) (g j) (hf j) (hg j)
  exists_leftFraction _ _ φ := by
    choose ψ hψ using fun j ↦
      (RightFraction.mk (φ.s j) (φ.hs j) (φ.f j)).exists_leftFraction
    exact ⟨.mk (fun j ↦ (ψ j).f) (fun j ↦ (ψ j).s) fun j ↦ (ψ j).hs, funext hψ⟩
  ext _ _ _ f₁ f₂ s hs h := by
    choose Y t ht h' using fun j ↦
      HasLeftCalculusOfFractions.ext (W := W j) (f₁ j) (f₂ j) (s j) (hs j) (congrFun h j)
    exact ⟨Y, t, ht, funext h'⟩

variable {W}

/-- The `j`-th component of a left fraction for a product of morphism properties. -/
abbrev MorphismProperty.LeftFraction.piApply {X Y : ∀ j, C j}
    (φ : (MorphismProperty.pi W).LeftFraction X Y) (j : J) : (W j).LeftFraction (X j) (Y j) :=
  .mk (φ.f j) (φ.s j) (φ.hs j)

/-- The morphism of a left fraction in a product of categories is computed in each component. -/
theorem MorphismProperty.LeftFraction.map_pi_apply
    (hW : ∀ j, (W j).IsInvertedBy (L j)) {X Y : ∀ j, C j}
    (φ : (MorphismProperty.pi W).LeftFraction X Y) (j : J) :
    φ.map (Functor.pi L) (.pi W L hW) j = (φ.piApply j).map (L j) (hW j) := by
  have : IsIso ((L j).map (φ.s j)) := hW j _ (φ.hs j)
  exact (cancel_mono ((L j).map (φ.s j))).1
    ((congrFun (φ.map_comp_map_s (Functor.pi L) (.pi W L hW)) j).trans
      ((φ.piApply j).map_comp_map_s (L j) (hW j)).symm)

end Pi

/-- The functor that a functor `F` inverting `W` induces on the localized category sends the
morphism of a left fraction to the morphism that the fraction defines by `F`. -/
theorem Localization.Construction.lift_map_leftFraction_map {C D : Type*} [Category* C]
    [Category* D] {W : MorphismProperty C} (F : C ⥤ D) (hF : W.IsInvertedBy F) {X Y : C}
    (φ : W.LeftFraction X Y) :
    (lift F hF).map (φ.map W.Q (Localization.inverts W.Q W)) = φ.map F hF := by
  have h {A B : C} (f : A ⟶ B) : (lift F hF).map (W.Q.map f) = F.map f :=
    (Functor.congr_hom (fac F hF) f).trans ((Category.id_comp _).trans (Category.comp_id _))
  have : IsIso (F.map φ.s) := hF φ.s φ.hs
  refine (cancel_mono (F.map φ.s)).1 (Eq.trans ?_ (φ.map_comp_map_s F hF).symm)
  exact (congrArg _ (h φ.s).symm).trans (((lift F hF).map_comp _ _).symm.trans
    ((congrArg _ (φ.map_comp_map_s W.Q _)).trans (h φ.f)))

namespace Functor.IsLocalization

section Pi

variable {J : Type*} {C D : J → Type*} [∀ j, Category* (C j)] [∀ j, Category* (D j)]
  (L : ∀ j, C j ⥤ D j) (W : ∀ j, MorphismProperty (C j)) [∀ j, (L j).IsLocalization (W j)]
  [∀ j, (W j).HasLeftCalculusOfFractions]

omit [∀ j, (W j).HasLeftCalculusOfFractions] in
private lemma isInvertedBy_pi : (MorphismProperty.pi W).IsInvertedBy (Functor.pi L) :=
  .pi W L fun j ↦ Localization.inverts (L j) (W j)

private lemma full_lift_pi :
    (Localization.Construction.lift (Functor.pi L) (isInvertedBy_pi L W)).Full where
  map_surjective {X Y} f := by
    obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi W)).surjective X
    obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi W)).surjective Y
    choose ψ hψ using fun j ↦
      Localization.exists_leftFraction (L j) (W j) (X := A j) (Y := B j) (f j)
    let φ : (MorphismProperty.pi W).LeftFraction A B :=
      .mk (fun j ↦ (ψ j).f) (fun j ↦ (ψ j).s) fun j ↦ (ψ j).hs
    refine ⟨φ.map _ (Localization.inverts (MorphismProperty.pi W).Q _), ?_⟩
    refine (Localization.Construction.lift_map_leftFraction_map _ _ φ).trans (funext fun j ↦ ?_)
    exact (φ.map_pi_apply L (fun j ↦ Localization.inverts (L j) (W j)) j).trans (hψ j).symm

private lemma faithful_lift_pi :
    (Localization.Construction.lift (Functor.pi L) (isInvertedBy_pi L W)).Faithful where
  map_injective {X Y} f g hfg := by
    obtain ⟨A, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi W)).surjective X
    obtain ⟨B, rfl⟩ := (Localization.Construction.objEquiv (MorphismProperty.pi W)).surjective Y
    obtain ⟨φ, rfl⟩ := Localization.exists_leftFraction (MorphismProperty.pi W).Q (.pi W) f
    obtain ⟨ψ, rfl⟩ := Localization.exists_leftFraction (MorphismProperty.pi W).Q (.pi W) g
    have hW (j : J) : (W j).IsInvertedBy (L j) := Localization.inverts (L j) (W j)
    replace hfg : φ.map (Functor.pi L) (.pi W L hW) = ψ.map (Functor.pi L) (.pi W L hW) :=
      (Localization.Construction.lift_map_leftFraction_map _ _ φ).symm.trans
        (hfg.trans (Localization.Construction.lift_map_leftFraction_map _ _ ψ))
    have h (j : J) : MorphismProperty.LeftFractionRel (φ.piApply j) (ψ.piApply j) :=
      (MorphismProperty.LeftFraction.map_eq_iff (L j) (W j) _ _).1
        ((φ.map_pi_apply L hW j).symm.trans ((congrFun hfg j).trans (ψ.map_pi_apply L hW j)))
    choose Z t₁ t₂ hs hf hW using h
    exact (MorphismProperty.LeftFraction.map_eq_iff _ (MorphismProperty.pi W) φ ψ).mpr
      ⟨Z, t₁, t₂, funext hs, funext hf, hW⟩

/-- A product of localization functors for morphism properties with a calculus of left fractions is
a localization functor. -/
theorem pi_of_hasLeftCalculusOfFractions :
    (Functor.pi L).IsLocalization (MorphismProperty.pi W) := by
  have (j : J) := Localization.essSurj (L j) (W j)
  have := full_lift_pi L W
  have := faithful_lift_pi L W
  have : (Localization.Construction.lift (Functor.pi L) (isInvertedBy_pi L W)).EssSurj :=
    ⟨fun Y ↦ ⟨(MorphismProperty.pi W).Q.obj fun j ↦ (L j).objPreimage (Y j),
      ⟨Pi.isoMk fun j ↦ (L j).objObjPreimageIso (Y j)⟩⟩⟩
  exact .mk (isInvertedBy_pi L W) { }

end Pi

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W] [W.HasLeftCalculusOfFractions]

/-- If `L : C ⥤ D` is a localization functor for a morphism property `W` with a calculus of left
fractions, then so is the functor of the categories of families `(Xⱼ)`, for `W` in each
component. -/
theorem whiskeringRight_discrete (J : Type*) :
    ((whiskeringRight (Discrete J) C D).obj L).IsLocalization (W.functorCategory (Discrete J)) := by
  have := pi_of_hasLeftCalculusOfFractions (fun _ : J ↦ L) fun _ ↦ W
  let E := piEquivalenceFunctorDiscrete J C
  let E' := piEquivalenceFunctorDiscrete J D
  have : CatCommSq E.functor (Functor.pi fun _ : J ↦ L) ((whiskeringRight (Discrete J) C D).obj L)
      E'.functor := ⟨NatIso.ofComponents (fun X ↦ Discrete.natIso fun _ ↦ Iso.refl _) (by
        intro X Y f; ext; exact (Category.comp_id _).trans (Category.id_comp _).symm)⟩
  refine .of_equivalences (Functor.pi fun _ : J ↦ L) (.pi fun _ ↦ W) _ _ E E'
    (fun _ _ _ hf ↦ MorphismProperty.le_isoClosure _ _ fun j ↦ hf j.as) fun _ _ f hf ↦ ?_
  have (j : Discrete J) : IsIso ((((whiskeringRight (Discrete J) C D).obj L).map f).app j) :=
    Localization.inverts L W _ (hf j)
  exact NatIso.isIso_of_isIso_app _

end Functor.IsLocalization

namespace Localization

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) (W : MorphismProperty C)
  [L.IsLocalization W]

section

variable (J : Type*) [Category* J]
  [((Functor.whiskeringRight J C D).obj L).IsLocalization (W.functorCategory J)]

/-- Let `L : C ⥤ D` be a localization functor for `W` such that `(J ⥤ C) ⥤ (J ⥤ D)` is a
localization functor for `W` at each object of `J`.  If `W` is stable under limits of shape `J`,
then `L` preserves these limits. -/
theorem preservesLimitsOfShape_of_isLocalization_whiskeringRight [HasLimitsOfShape J C]
    [W.IsStableUnderLimitsOfShape J] : PreservesLimitsOfShape J L where
  preservesLimit {F} := by
    let L' := (Functor.whiskeringRight J C D).obj L
    have h : (W.functorCategory J).IsInvertedBy (lim ⋙ L) :=
      fun _ _ f hf ↦ Localization.inverts L W _ (MorphismProperty.limMap f hf)
    let G : (J ⥤ D) ⥤ D := lift _ h L'
    let e : L' ⋙ G ≅ lim ⋙ L := Localization.fac _ h L'
    let : CatCommSq (Functor.const J) L L' (Functor.const J) := ⟨(Functor.compConstIso _ _).symm⟩
    let : CatCommSq lim L' L G := ⟨e.symm⟩
    let adj := constLimAdj.localization L W L' (W.functorCategory J) (Functor.const J) G
    refine preservesLimit_of_preserves_limit_cone (limit.isLimit F)
      ((isLimitConeOfAdj adj (F ⋙ L)).ofIsoLimit (Cone.ext (e.app F) fun j ↦ ?_))
    have := congr($(constLimAdj.localization_counit_app L W L' (W.functorCategory J)
      (Functor.const J) G F).app j)
    exact this.trans (congrArg (e.hom.app F ≫ ·) (Category.id_comp (L.map (limit.π F j))))

/-- Let `L : C ⥤ D` be a localization functor for `W` such that `(J ⥤ C) ⥤ (J ⥤ D)` is a
localization functor for `W` at each object of `J`.  If `W` is stable under colimits of shape `J`,
then `L` preserves these colimits. -/
theorem preservesColimitsOfShape_of_isLocalization_whiskeringRight [HasColimitsOfShape J C]
    [W.IsStableUnderColimitsOfShape J] : PreservesColimitsOfShape J L where
  preservesColimit {F} := by
    let L' := (Functor.whiskeringRight J C D).obj L
    have h : (W.functorCategory J).IsInvertedBy (colim ⋙ L) :=
      fun _ _ f hf ↦ Localization.inverts L W _ (MorphismProperty.colimMap f hf)
    let G : (J ⥤ D) ⥤ D := lift _ h L'
    let e : L' ⋙ G ≅ colim ⋙ L := Localization.fac _ h L'
    let : CatCommSq (Functor.const J) L L' (Functor.const J) := ⟨(Functor.compConstIso _ _).symm⟩
    let : CatCommSq colim L' L G := ⟨e.symm⟩
    let adj := colimConstAdj.localization L' (W.functorCategory J) L W G (Functor.const J)
    let c : Cocone (F ⋙ L) := { pt := G.obj (F ⋙ L), ι := adj.unit.app (F ⋙ L) }
    have hc : IsColimit c :=
      { desc s := (adj.homEquiv _ _).symm s.ι
        fac s j := congr($((adj.homEquiv _ _).apply_symm_apply s.ι).app j)
        uniq s m hm := (adj.homEquiv _ _).injective (by
          rw [Equiv.apply_symm_apply]; ext j; exact hm j) }
    refine preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F)
      (hc.ofIsoColimit (Cocone.ext (e.app F) fun j ↦ ?_))
    have := congr($(colimConstAdj.localization_unit_app L' (W.functorCategory J) L W G
      (Functor.const J) F).app j)
    exact (congr($this ≫ e.hom.app F)).trans ((Category.assoc _ _ _).trans
      ((congrArg (L.map (colimit.ι F j) ≫ ·) ((congrArg (· ≫ e.hom.app F)
        (Category.id_comp _)).trans (e.inv_hom_id_app F))).trans (Category.comp_id _)))

end

variable (J : Type*) [W.HasLeftCalculusOfFractions]

include W in
/-- A localization functor for a morphism property with a calculus of left fractions preserves
products indexed by `J` if the property is stable under them. -/
theorem preservesProductsOfShape_of_hasLeftCalculusOfFractions [HasProductsOfShape J C]
    [W.IsStableUnderProductsOfShape J] : PreservesLimitsOfShape (Discrete J) L :=
  have := Functor.IsLocalization.whiskeringRight_discrete L W J
  preservesLimitsOfShape_of_isLocalization_whiskeringRight L W (Discrete J)

include W in
/-- A localization functor for a morphism property with a calculus of left fractions preserves
coproducts indexed by `J` if the property is stable under them. -/
theorem preservesCoproductsOfShape_of_hasLeftCalculusOfFractions [HasCoproductsOfShape J C]
    [W.IsStableUnderCoproductsOfShape J] : PreservesColimitsOfShape (Discrete J) L :=
  have := Functor.IsLocalization.whiskeringRight_discrete L W J
  preservesColimitsOfShape_of_isLocalization_whiskeringRight L W (Discrete J)

end Localization

end CategoryTheory
