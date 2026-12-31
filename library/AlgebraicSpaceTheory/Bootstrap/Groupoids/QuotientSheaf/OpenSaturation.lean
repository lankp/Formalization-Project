/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/OpenSaturation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.GroupoidRestriction
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite

/-!
# The quotient sheaf of a restriction with open saturation

Let `(U, R, s, t, c)` be a groupoid scheme over `S` and `g : U' ⟶ U` a morphism.  The *reach map*
`U' ×_{g, U, t} R ⟶ U` sends an arrow to its source, and its range is the saturation of `g`.  If the
saturation is an open subscheme `W` and the reach map is a surjection of fppf sheaves onto `W`, then
`U'/R' ⟶ U/R` is an open immersion, where `R'` is the restriction of `R` to `U'`.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isOpenImmersion_restrictionQuotientMap_of_open_image`
* `AlgebraicGeometry.GroupoidScheme.isOpenImmersion_restrictionQuotientMap_of_isInvariantSet`: the
  case of an invariant open subscheme.

## Implementation notes

The points of `U` that land in `W` are given by a map from `U` to the sheaf of continuous maps to
the Sierpiński space `Prop`.  Since `W` is invariant, it descends to `U/R`, and `U'/R'` is the
subsheaf where the descended map is constantly true.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02WU, 046M
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Groupoids

universe u v w

namespace AlgebraicGeometry

/-! ### The locus of a map to the Sierpiński space -/

section Classifier

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C] (F : C ⥤ Over S)

/-- The map from the points of `U` to the continuous maps to `Prop` that says where a point lands in
the open subscheme `V`. -/
private def classifier {U : Over S} (V : U.left.Opens) :
    points F U ⟶ F.op ⋙ (Over.forget S).op ⋙ continuousMapPresheaf Prop where
  app X := ↾fun a ↦
    ⟨fun x ↦ a.left.base x ∈ V, continuous_Prop.mpr (V.2.preimage a.left.continuous)⟩
  naturality _ _ _ := by ext; rfl

variable {F} {Q : Cᵒᵖ ⥤ Type u} (c : Q ⟶ F.op ⋙ (Over.forget S).op ⋙ continuousMapPresheaf Prop)

/-- The sections at which a map to the continuous maps to `Prop` is constantly true. -/
private def trueLocus : Subfunctor Q where
  obj X := {x | ∀ z : (F.obj X.unop).left, (c.app X x).toFun z}
  map f x hx z := by
    have h := congrArg (fun p : C(_, Prop) ↦ p.toFun z) (c.naturality_apply f x)
    exact (iff_of_eq h).2 (hx _)

private theorem isSheaf_trueLocus (J : GrothendieckTopology C) (hQ : Presieve.IsSheaf J Q)
    (hC : Presieve.IsSheaf J (F.op ⋙ (Over.forget S).op ⋙ continuousMapPresheaf Prop)) :
    Presieve.IsSheaf J (trueLocus c).toFunctor := by
  rw [(trueLocus c).isSheaf_iff hQ]
  intro X x hx
  have h : c.app X x = ContinuousMap.const _ True :=
    (hC.isSeparated _ hx).ext fun Y f hf ↦ ContinuousMap.ext fun z ↦ by
      have h := congrArg (fun p : C(_, Prop) ↦ p.toFun z) (c.naturality_apply f.op x)
      exact propext (iff_of_true ((iff_of_eq h).1 (hf z)) trivial)
  intro z
  rw [h]
  trivial

end Classifier

/-! ### Open subschemes in the site -/

section OpenSiteObject

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private theorem isSheaf_continuousMapPresheaf_prop :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS)
      ((Over.post (X := B.obj hS) B.inclusion).op ⋙ (Over.forget S).op ⋙
        continuousMapPresheaf Prop) := by
  have hF : Over.post (X := B.obj hS) B.inclusion ⋙ Over.forget S = BigFppfOver.toScheme B S hS :=
    Over.post_forget_eq_forget_comp B.inclusion (B.obj hS)
  have : Functor.IsContinuous (Over.post (X := B.obj hS) B.inclusion ⋙ Over.forget S)
      (BigFppfOver.topology B S hS) Scheme.fppfTopology := by
    rw [hF]
    exact Functor.isContinuous_comp (Over.forget (B.obj hS)) B.inclusion
      (B.topology.over (B.obj hS)) B.topology Scheme.fppfTopology
  exact (isSheaf_iff_isSheaf_of_type _ _).2 <|
    (Over.post (X := B.obj hS) B.inclusion ⋙ Over.forget S).op_comp_isSheaf_of_types _
      Scheme.fppfTopology ⟨continuousMapPresheaf Prop,
        (isSheaf_fpqcTopology_continuousMapPresheaf Prop).of_le Scheme.fppfTopology_le_fpqcTopology⟩

variable (T : BigFppfOver B S hS) (V : ((BigFppfOver.toScheme B S hS).obj T).Opens)

private theorem mono_openSiteObjectHom : Mono (Space.openSiteObjectHom B S hS T V) :=
  (BigFppfOver.toScheme B S hS).mono_of_mono_map (inferInstanceAs (Mono V.ι))

/-- A morphism to `T` that lands in the open subscheme `V` factors through `V`. -/
private theorem exists_comp_openSiteObjectHom {X : BigFppfOver B S hS} (x : X ⟶ T)
    (hx : ∀ z, ((BigFppfOver.toScheme B S hS).map x).base z ∈ V) :
    ∃ a, a ≫ Space.openSiteObjectHom B S hS T V = x := by
  have h : Set.range ((BigFppfOver.toScheme B S hS).map x) ⊆ Set.range V.ι := by
    rintro _ ⟨z, rfl⟩
    simpa using hx z
  let l₀ := IsOpenImmersion.lift V.ι ((BigFppfOver.toScheme B S hS).map x) h
  have hl₀ : l₀ ≫ V.ι = (BigFppfOver.toScheme B S hS).map x := IsOpenImmersion.lift_fac V.ι _ h
  let l : X.left ⟶ (Space.openSiteObject B S hS T V).left := ObjectProperty.homMk l₀
  have hl : l ≫ (Space.openSiteObjectHom B S hS T V).left = x.left := ObjectProperty.hom_ext _ hl₀
  refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
  rw [← Over.w (Space.openSiteObjectHom B S hS T V), ← Category.assoc, hl, Over.w]

/-- The inclusion of the locus where a map to the continuous maps to `Prop` is constantly true is an
open immersion. -/
private theorem isOpenImmersion_trueLocus {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (c : Q ⟶ (Over.post (X := B.obj hS) B.inclusion).op ⋙ (Over.forget S).op ⋙
      continuousMapPresheaf Prop) :
    Space.IsOpenImmersion B S hS (trueLocus c).ι := by
  refine MorphismProperty.relative.of_exists fun A f ↦ ?_
  let e : C(((BigFppfOver.toScheme B S hS).obj A), Prop) := c.app (op A) (yonedaEquiv f)
  let V : ((BigFppfOver.toScheme B S hS).obj A).Opens :=
    ⟨{x | e.toFun x}, continuous_Prop.mp e.continuous⟩
  let i := Space.openSiteObjectHom B S hS A V
  have hmem {X : BigFppfOver B S hS} (x : X ⟶ A) : f.app (op X) x ∈ (trueLocus c).obj (op X) ↔
      ∀ z, ((BigFppfOver.toScheme B S hS).map x).base z ∈ V := by
    have h : f.app (op X) x = Q.map x.op (yonedaEquiv f) := by
      rw [yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
    rw [h]
    exact forall_congr' fun z ↦ iff_of_eq <|
      congrArg (fun p : C(_, Prop) ↦ p.toFun z) (c.naturality_apply x.op (yonedaEquiv f))
  have hp : Subfunctor.range (yoneda.map i ≫ f) ≤ trueLocus c := by
    rintro X _ ⟨a, rfl⟩
    exact (hmem (a ≫ i)).2 fun z ↦ (((BigFppfOver.toScheme B S hS).map a).base z).2
  have := mono_openSiteObjectHom A V
  refine ⟨_, Subfunctor.lift _ hp, i, ?_, inferInstanceAs (IsOpenImmersion V.ι)⟩
  refine .of_forall_isPullback_app fun X ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact congrArg (fun m ↦ m.app X) (Subfunctor.lift_ι _ hp)
  · exact fun a b h ↦ (cancel_mono i).1 h.2
  · intro y x h
    obtain ⟨a, rfl⟩ := exists_comp_openSiteObjectHom A V x
      ((hmem x).1 (by have := y.2; rwa [show y.1 = _ from h] at this))
    exact ⟨a, Subtype.ext h.symm, rfl⟩

end OpenSiteObject

/-- A monomorphism of sheaves that is locally surjective onto a subsheaf is an isomorphism onto
it. -/
private theorem isIso_subfunctorLift {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    [HasSheafify J (Type u)] {P Q : Sheaf J (Type u)} (q : P ⟶ Q) [Mono q] {T : Subfunctor Q.obj}
    (hT : Presieve.IsSheaf J T.toFunctor) (h : Subfunctor.range q.hom ≤ T)
    (h' : Presheaf.IsLocallySurjective J (Subfunctor.lift q.hom h)) :
    IsIso (Subfunctor.lift q.hom h) := by
  let l : P ⟶ ⟨T.toFunctor, (isSheaf_iff_isSheaf_of_type J _).2 hT⟩ := ⟨Subfunctor.lift q.hom h⟩
  have : Mono l.hom := mono_of_mono_fac (Subfunctor.lift_ι q.hom h)
  have : Mono l := Sheaf.Hom.mono_of_presheaf_mono J (Type u) l
  have : Epi l := (Sheaf.isLocallySurjective_iff_epi l).1 h'
  have : IsIso l := isIso_of_mono_of_epi l
  exact inferInstanceAs (IsIso ((sheafToPresheaf J (Type u)).map l))

/-- A morphism of `S`-schemes whose range is contained in that of an open immersion factors through
the open immersion. -/
private theorem exists_comp_eq_of_range_subset {S : Scheme.{u}} {U' W V : Over S} (g : U' ⟶ V)
    (i : W ⟶ V) [IsOpenImmersion i.left] (h : Set.range g.left.base ⊆ Set.range i.left.base) :
    ∃ l : U' ⟶ W, l ≫ i = g := by
  have hl := IsOpenImmersion.lift_fac i.left g.left h
  refine ⟨Over.homMk (IsOpenImmersion.lift i.left g.left h) ?_, Over.OverMorphism.ext hl⟩
  rw [← Over.w i, ← Category.assoc, hl, Over.w]

namespace GroupoidScheme

/-! ### The saturation of a morphism -/

section Saturation

variable {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)

/-- The identity arrows give a morphism from `U'` to the source of the reach map. -/
private theorem exists_comp_restrictionReachMap_eq :
    ∃ e : U' ⟶ pullback g G.target, e ≫ restrictionReachMap G g = g :=
  ⟨pullback.lift (𝟙 U') (g ≫ G.identity) (by simp [G.target_identity]), by
    rw [pullback.lift_snd_assoc, Category.assoc, G.source_identity, Category.comp_id]⟩

private theorem range_le_restrictionReachMap :
    Set.range g.left.base ⊆ Set.range (restrictionReachMap G g).left.base := by
  obtain ⟨e, he⟩ := exists_comp_restrictionReachMap_eq G g
  rintro x ⟨y, rfl⟩
  exact ⟨e.left.base y, congrArg (fun f : U' ⟶ G.objects ↦ f.left.base y) he⟩

private theorem range_snd_over {A B C : Over S} (f : A ⟶ C) (g : B ⟶ C) :
    Set.range (pullback.snd f g).left.base = g.left.base ⁻¹' Set.range f.left.base := by
  let e := PreservesPullback.iso (Over.forget S) f g
  have hs : e.hom ≫ pullback.snd f.left g.left = (pullback.snd f g).left :=
    PreservesPullback.iso_hom_snd (Over.forget S) f g
  rw [← hs, ← Scheme.Pullback.range_snd]
  exact (ConcreteCategory.bijective_of_isIso e.hom.base).2.range_comp _

/-- The range of the reach map consists of the sources of the arrows whose target is in the range of
`g`. -/
private theorem range_restrictionReachMap_eq :
    Set.range (restrictionReachMap G g).left.base =
      G.source.left.base '' (G.target.left.base ⁻¹' Set.range g.left.base) := by
  rw [← range_snd_over]
  exact Set.range_comp G.source.left.base (pullback.snd g G.target).left.base

private theorem isInvariantSet_range_restrictionReachMap :
    IsInvariantSet G (Set.range (restrictionReachMap G g).left.base) := by
  have h : G.source.left.base '' (G.target.left.base ⁻¹' Set.range g.left.base) =
      G.target.left.base '' (G.source.left.base ⁻¹' Set.range g.left.base) := by
    ext x
    constructor <;> rintro ⟨r, hr, rfl⟩ <;> refine ⟨G.inverse.left.base r, ?_, ?_⟩
    · rwa [Set.mem_preimage, source_inverse_apply]
    · exact target_inverse_apply G r
    · rwa [Set.mem_preimage, target_inverse_apply]
    · exact source_inverse_apply G r
  rw [range_restrictionReachMap_eq, h]
  exact isInvariantSet_target_image_source_preimage G _

private theorem source_mem_iff_target_mem {W : Set G.objects.left} (hW : IsInvariantSet G W)
    (r : G.arrows.left) : G.source.left.base r ∈ W ↔ G.target.left.base r ∈ W := by
  refine ⟨hW r, fun h ↦ ?_⟩
  rw [← target_inverse_apply]
  exact hW _ (by rwa [source_inverse_apply])

end Saturation

/-! ### The map of quotient sheaves -/

section Quotient

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C] (J : GrothendieckTopology C)
  [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)

/-- The source and the target of an arrow have the same image in the quotient sheaf. -/
private theorem toQuotientSheaf_comp_source {X : Cᵒᵖ} (r : F.obj X.unop ⟶ G.arrows) :
    (toQuotientSheaf J F (groupoidPreRelation G)).app X (r ≫ G.source) =
      (toQuotientSheaf J F (groupoidPreRelation G)).app X (r ≫ G.target) := by
  let π := toQuotientSheaf J F (groupoidPreRelation G)
  have h₁ : (groupoidPreRelation G).source = G.source := prod.lift_snd _ _
  have h₂ : (groupoidPreRelation G).target = G.target := prod.lift_fst _ _
  have h := congrArg (fun k ↦ k.app X r) (sourceMap_toQuotientSheaf J F (groupoidPreRelation G))
  exact (congrArg (fun s ↦ π.app X (r ≫ s)) h₁).symm.trans
    (h.trans (congrArg (fun s ↦ π.app X (r ≫ s)) h₂))

private theorem sourceMap_classifier {W : G.objects.left.Opens} (hW : IsInvariantOpen G W) :
    sourceMap F (groupoidPreRelation G) ≫ classifier F W =
      targetMap F (groupoidPreRelation G) ≫ classifier F W := by
  ext X r
  refine ContinuousMap.ext fun x ↦ propext ?_
  have h₁ : (groupoidPreRelation G).source = G.source := prod.lift_snd _ _
  have h₂ : (groupoidPreRelation G).target = G.target := prod.lift_fst _ _
  change (r ≫ (groupoidPreRelation G).source).left.base x ∈ W ↔
    (r ≫ (groupoidPreRelation G).target).left.base x ∈ W
  rw [h₁, h₂]
  exact source_mem_iff_target_mem G hW (r.left.base x)

variable {G} {U' W : Over S} {g : U' ⟶ G.objects} (H : Restriction G g)

private theorem restrictionQuotientMap_toQuotientSheaf {X : Cᵒᵖ}
    (a : F.obj X.unop ⟶ H.groupoid.objects) :
    (restrictionQuotientMap J F G g H).hom.app X
        ((toQuotientSheaf J F (groupoidPreRelation H.groupoid)).app X a) =
      (toQuotientSheaf J F (groupoidPreRelation G)).app X (a ≫ H.hom.mapObjects) := by
  have h : toQuotientSheaf J F (groupoidPreRelation H.groupoid) ≫
    (restrictionQuotientMap J F G g H).hom =
      F.op.whiskerLeft (yoneda.map H.hom.mapObjects) ≫ toQuotientSheaf J F
        (groupoidPreRelation G) :=
    toQuotientSheaf_comp_quotientSheafMap J F _ _ _ _ _ _
  exact congrArg (fun k ↦ k.app X a) h

variable {T : Subfunctor (quotientSheaf J F (groupoidPreRelation G)).obj} (i : W ⟶ G.objects)
  (hT : ∀ (X : Cᵒᵖ) (a : F.obj X.unop ⟶ G.objects),
    (toQuotientSheaf J F (groupoidPreRelation G)).app X a ∈ T.obj X ↔
      Set.range a.left.base ⊆ Set.range i.left.base)

include hT

/-- If a subsheaf `T` of `U/R` contains exactly the points of `W` and `g` lands in `W`, then `T`
contains the image of `U'/R'`. -/
private theorem range_restrictionQuotientMap_le (hTs : Presieve.IsSheaf J T.toFunctor)
    (hg : Set.range g.left.base ⊆ Set.range i.left.base) :
    Subfunctor.range (restrictionQuotientMap J F G g H).hom ≤ T := by
  rintro X _ ⟨y, rfl⟩
  have hQ := (isSheaf_iff_isSheaf_of_type J _).1 (quotientSheaf J F
    (groupoidPreRelation G)).property
  have := isLocallySurjective_toQuotientSheaf J F (groupoidPreRelation H.groupoid)
  refine (T.isSheaf_iff hQ).1 hTs _ _ (J.superset_covering ?_ (Presheaf.imageSieve_mem J
    (toQuotientSheaf J F (groupoidPreRelation H.groupoid)) y))
  rintro Y f ⟨a, ha⟩
  change (quotientSheaf J F (groupoidPreRelation G)).obj.map f.op _ ∈ _
  rw [← NatTrans.naturality_apply, ← ha, restrictionQuotientMap_toQuotientSheaf, hT,
    H.mapObjects_eq]
  rintro _ ⟨z, rfl⟩
  exact hg ⟨(a ≫ eqToHom H.objects_eq).left.base z, rfl⟩

/-- If moreover the reach map is locally surjective onto `W`, then `U'/R'` is locally surjective
onto `T`. -/
private theorem isLocallySurjective_lift_restrictionQuotientMap [IsOpenImmersion i.left]
    {k : pullback g G.target ⟶ W} (hk : k ≫ i = restrictionReachMap G g)
    (hsurj : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map k)))
    (h : Subfunctor.range (restrictionQuotientMap J F G g H).hom ≤ T) :
    Presheaf.IsLocallySurjective J (Subfunctor.lift _ h) := by
  let π := toQuotientSheaf J F (groupoidPreRelation G)
  have hW : Subfunctor.range (F.op.whiskerLeft (yoneda.map i) ≫ π) ≤ T := by
    rintro X _ ⟨a, rfl⟩
    refine (hT X (a ≫ i)).2 ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨a.left.base z, rfl⟩
  have hsW : Presheaf.IsLocallySurjective J (Subfunctor.lift _ hW) := ⟨fun {X} t ↦ by
    have := isLocallySurjective_toQuotientSheaf J F (groupoidPreRelation G)
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J π t.1)
    rintro Y f ⟨a, ha⟩
    obtain ⟨b, rfl⟩ := exists_comp_eq_of_range_subset a i
      ((hT _ a).1 (ha ▸ T.map f.op t.2))
    exact ⟨b, Subtype.ext ha⟩⟩
  let ρ : points F (pullback g G.target) ⟶ (quotientSheaf J F
    (groupoidPreRelation H.groupoid)).obj :=
    F.op.whiskerLeft (yoneda.map (pullback.fst g G.target ≫ eqToHom H.objects_eq.symm)) ≫
      toQuotientSheaf J F (groupoidPreRelation H.groupoid)
  refine Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (f₁ := ρ)
    (f₃ := F.op.whiskerLeft (yoneda.map k) ≫ Subfunctor.lift _ hW) ?_
  ext X x
  refine Subtype.ext ?_
  refine (restrictionQuotientMap_toQuotientSheaf J F H _).trans ?_
  have hx : (x ≫ pullback.fst g G.target ≫ eqToHom H.objects_eq.symm) ≫ H.hom.mapObjects =
      (x ≫ pullback.snd g G.target) ≫ G.target := by
    simp [H.mapObjects_eq, pullback.condition]
  change π.app X ((x ≫ pullback.fst g G.target ≫ eqToHom H.objects_eq.symm) ≫ H.hom.mapObjects) =
    π.app X ((x ≫ k) ≫ i)
  rw [hx, Category.assoc x k, hk, ← toQuotientSheaf_comp_source, Category.assoc]

end Quotient

/-- **Stacks 046M.** Let `G` be a groupoid scheme over `S` and `g : U' ⟶ U` a morphism to its scheme
of objects whose saturation is the range of an open immersion `i : W ⟶ U`.  If the reach map is
`k ≫ i`, where `k` induces a surjection of fppf sheaves, then the map of quotient sheaves
`U'/R' ⟶ U/R` is an open immersion. -/
@[stacks 046M]
theorem isOpenImmersion_restrictionQuotientMap_of_open_image
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : GroupoidScheme S) {U' W : Over S}
    (g : U' ⟶ G.objects) (i : W ⟶ G.objects)
    [IsOpenImmersion i.left]
    (k : pullback g G.target ⟶ W)
    (hk : k ≫ i = restrictionReachMap G g)
    (himage : Set.range i.left.base =
      Set.range (restrictionReachMap G g).left.base)
    (hsurj : Sheaf.IsLocallySurjective
      ((presheafToSheaf (BigFppfOver.topology B S hS) (Type u)).map
        ((Over.post B.inclusion).op.whiskerLeft (yoneda.map k)))) :
    Space.IsOpenImmersion B S hS
      (restrictionQuotientMap (BigFppfOver.topology B S hS) (Over.post B.inclusion) G g
        (restrict G g)).1 := by
  let J := BigFppfOver.topology B S hS
  let F : BigFppfOver B S hS ⥤ Over S := Over.post (X := B.obj hS) B.inclusion
  have hW : IsInvariantOpen G i.left.opensRange := by
    change IsInvariantSet G (Set.range i.left.base)
    exact himage ▸ isInvariantSet_range_restrictionReachMap G g
  let D : Sheaf J (Type u) := ⟨_, isSheaf_continuousMapPresheaf_prop⟩
  let c := quotientSheafDesc J F (groupoidPreRelation G) D _ (sourceMap_classifier F G hW)
  have hT (X : (BigFppfOver B S hS)ᵒᵖ) (a : F.obj X.unop ⟶ G.objects) :
      (toQuotientSheaf J F (groupoidPreRelation G)).app X a ∈ (trueLocus c.hom).obj X ↔
        Set.range a.left.base ⊆ Set.range i.left.base := by
    have h := congrArg (fun k ↦ k.app X a)
      (toQuotientSheaf_quotientSheafDesc J F (groupoidPreRelation G) D _
        (sourceMap_classifier F G hW))
    exact (forall_congr' fun z ↦ iff_of_eq
      (congrArg (fun p : C(_, Prop) ↦ p.toFun z) h)).trans Set.range_subset_iff.symm
  have hTs := isSheaf_trueLocus c.hom J ((isSheaf_iff_isSheaf_of_type J _).1
    (quotientSheaf J F (groupoidPreRelation G)).property)
      ((isSheaf_iff_isSheaf_of_type J _).1 D.property)
  have hle := range_restrictionQuotientMap_le J F (restrict G g) i hT hTs
    (himage ▸ range_le_restrictionReachMap G g)
  have := mono_restrictionQuotientMap J F G g (restrict G g)
  have := isIso_subfunctorLift _ hTs hle (isLocallySurjective_lift_restrictionQuotientMap J F
    (restrict G g) i hT hk ((Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).1 hsurj) hle)
  have h := MorphismProperty.RespectsIso.precomp _ (Subfunctor.lift _ hle) _
    (isOpenImmersion_trueLocus c.hom)
  exact Subfunctor.lift_ι _ hle ▸ h

/-! ### Restriction to an invariant open -/

/-- If the range of `i` is invariant, it is the range of the reach map of `i`. -/
theorem range_restrictionReachMap_eq_of_isInvariantSet {S : Scheme.{u}} (G : GroupoidScheme S)
    {W : Over S} (i : W ⟶ G.objects)
    (hi : IsInvariantSet G (Set.range i.left.base)) :
    Set.range (restrictionReachMap G i).left.base = Set.range i.left.base := by
  refine Set.Subset.antisymm ?_ (range_le_restrictionReachMap G i)
  rw [range_restrictionReachMap_eq]
  rintro x ⟨r, hr, rfl⟩
  exact (source_mem_iff_target_mem G hi r).2 hr

/-- Let `i : W ⟶ U` be an open immersion to the objects of a groupoid scheme `(U, R, s, t, c)` whose
range is invariant.  Then the map of quotient sheaves `W/R|_W ⟶ U/R` is an open immersion.  See also
[Stacks, Tag 02WU]. -/
theorem isOpenImmersion_restrictionQuotientMap_of_isInvariantSet
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : GroupoidScheme S) {W : Over S} (i : W ⟶ G.objects) [IsOpenImmersion i.left]
    (hi : IsInvariantSet G (Set.range i.left.base)) :
    Space.IsOpenImmersion B S hS
      (restrictionQuotientMap (BigFppfOver.topology B S hS) (Over.post B.inclusion) G i
        (restrict G i)).1 := by
  have hr := range_restrictionReachMap_eq_of_isInvariantSet G i hi
  obtain ⟨k, hk⟩ := exists_comp_eq_of_range_subset (restrictionReachMap G i) i hr.le
  refine isOpenImmersion_restrictionQuotientMap_of_open_image B S hS G i i k hk hr.symm ?_
  obtain ⟨e, he⟩ := exists_comp_restrictionReachMap_eq G i
  have : Mono i := (Over.forget S).mono_of_mono_map (inferInstanceAs (Mono i.left))
  have hek : e ≫ k = 𝟙 _ := (cancel_mono i).1 (by rw [Category.assoc, hk, he, Category.id_comp])
  let Φ := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj (Over.post (X := B.obj hS) B.inclusion).op ⋙
    presheafToSheaf (BigFppfOver.topology B S hS) (Type u)
  have : IsSplitEpi (Φ.map k) := .mk' ⟨Φ.map e, by rw [← Φ.map_comp, hek, Φ.map_id]⟩
  exact (Sheaf.isLocallySurjective_iff_epi (Φ.map k)).2 inferInstance

end GroupoidScheme

end AlgebraicGeometry

end
