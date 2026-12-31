/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RestrictSmallerBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of an algebraic space along a change of base scheme

Let `g : S ⟶ S'` be a morphism of a big fppf site.  Restriction along `g` is precomposition with
`Over.map g`, from presheaves on the big fppf site of `S'` to presheaves on that of `S`.  It
preserves representable morphisms and their properties, it sends the presheaf of a scheme `X'` over
`S'` to that of `S ×_{S'} X'`, and it carries algebraic spaces over `S'` to algebraic spaces over
`S`.

## Main definitions

* `CategoryTheory.OverShriek.restrictYonedaIso`: the restriction of a representable presheaf.
* `AlgebraicGeometry.baseChangePresentation`: the restriction of a presentation.

## Main results

* `CategoryTheory.OverShriek.isPullback_restrictReindex`: a representable base change over `Y` gives
  one over `X`, by the same morphism.
* `CategoryTheory.OverShriek.relative_relocalizeRestrict_map`: restriction preserves properties of
  representable morphisms.
* `AlgebraicGeometry.isAlgebraicSpace_relocalizeRestrict`: the restriction of an algebraic space is
  an algebraic space.

## References

* [Stacks Project, Tag 03I4](https://stacks.math.columbia.edu/tag/03I4)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.OverShriek

universe v u

variable {C : Type u} [Category.{v} C] {X Y : C} (g : X ⟶ Y)

/-- Morphisms from the presheaf of `V` over `X` to the restriction of `G` are morphisms to `G` from
the presheaf of `V` over `Y`. -/
@[sga "3 I 1.6.1"]
def restrictYonedaEquiv (V : Over X) (G : (Over Y)ᵒᵖ ⥤ Type v) :
    (yoneda.obj V ⟶ (relocalizeRestrict g).obj G) ≃
      (yoneda.obj ((Over.map g).obj V) ⟶ G) :=
  (yonedaEquiv (X := V) (F := (relocalizeRestrict g).obj G)).trans
    (yonedaEquiv (X := (Over.map g).obj V) (F := G)).symm

/-- The morphism to the restriction of `G` that corresponds to `α` sends `k` to the value of `α` at
`k` over `Y`. -/
theorem restrictYonedaEquiv_symm_app_apply {V : Over X} {G : (Over Y)ᵒᵖ ⥤ Type v}
    (α : yoneda.obj ((Over.map g).obj V) ⟶ G) (T : Over X) (k : T ⟶ V) :
    ((restrictYonedaEquiv g V G).symm α).app (op T) k =
      α.app (op ((Over.map g).obj T)) ((Over.map g).map k) := by
  change G.map ((Over.map g).map k).op (yonedaEquiv α) = _
  rw [yonedaEquiv_naturality]
  simp [yonedaEquiv]

/-- `CategoryTheory.OverShriek.restrictYonedaEquiv` is natural in the presheaf. -/
theorem restrictYonedaEquiv_symm_comp {V : Over X} {G H : (Over Y)ᵒᵖ ⥤ Type v}
    (α : yoneda.obj ((Over.map g).obj V) ⟶ G) (β : G ⟶ H) :
    (restrictYonedaEquiv g V H).symm (α ≫ β) =
      (restrictYonedaEquiv g V G).symm α ≫ (relocalizeRestrict g).map β := by
  ext T k
  exact (restrictYonedaEquiv_symm_app_apply g (α ≫ β) (unop T) k).trans
    (congrArg (β.app (op ((Over.map g).obj (unop T))))
      (restrictYonedaEquiv_symm_app_apply g α (unop T) k).symm)

/-- `CategoryTheory.OverShriek.restrictYonedaEquiv` is natural in the object. -/
theorem restrictYonedaEquiv_symm_yoneda_map_comp {V W : Over X} {G : (Over Y)ᵒᵖ ⥤ Type v}
    (k : W ⟶ V) (α : yoneda.obj ((Over.map g).obj V) ⟶ G) :
    (restrictYonedaEquiv g W G).symm (yoneda.map ((Over.map g).map k) ≫ α) =
      yoneda.map k ≫ (restrictYonedaEquiv g V G).symm α := by
  ext T l
  refine (restrictYonedaEquiv_symm_app_apply g _ (unop T) l).trans
    (Eq.trans ?_ (restrictYonedaEquiv_symm_app_apply g α (unop T) (l ≫ k)).symm)
  exact congrArg (α.app _) ((Over.map g).map_comp l k).symm

section Reindex

variable {V : Over X} {b : Over Y} (s : b ⟶ (Over.map g).obj V)

/-- An object `b` over `Y` with a morphism `s` to `V` over `Y`, as an object over `X`. -/
def restrictReindex : Over X := Over.mk (s.left ≫ V.hom)

/-- The morphism `s : b ⟶ V` over `Y`, as a morphism over `X`. -/
def restrictReindexSnd : restrictReindex g s ⟶ V := Over.homMk s.left rfl

/-- An object `b` over `Y` with a morphism to `V`, viewed over `X` and then over `Y`, is `b`. -/
def restrictReindexIso : (Over.map g).obj (restrictReindex g s) ≅ b :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans
    ((Over.w s).symm.trans (Category.assoc _ _ _).symm))

/-- The morphism `CategoryTheory.OverShriek.restrictReindexSnd` is `s` on underlying objects. -/
@[simp]
theorem restrictReindexSnd_left : (restrictReindexSnd g s).left = s.left := rfl

/-- The isomorphism `CategoryTheory.OverShriek.restrictReindexIso` is the identity on underlying
objects. -/
@[simp]
theorem restrictReindexIso_hom_left : (restrictReindexIso g s).hom.left = 𝟙 b.left := rfl

/-- The isomorphism `CategoryTheory.OverShriek.restrictReindexIso` identifies `s` with
`CategoryTheory.OverShriek.restrictReindexSnd`. -/
theorem restrictReindexIso_hom_comp :
    (restrictReindexIso g s).hom ≫ s = (Over.map g).map (restrictReindexSnd g s) :=
  Over.OverMorphism.ext (Category.id_comp s.left)

/-- The object `b`, viewed over `X`, represents the fibre product of `V` and the restriction of
the presheaf of `b` over the restriction of the presheaf of `V` over `Y`. -/
private theorem isPullback_restrictReindex_yoneda :
    IsPullback ((restrictYonedaEquiv g (restrictReindex g s) _).symm
        (yoneda.map (restrictReindexIso g s).hom))
      (yoneda.map (restrictReindexSnd g s)) ((relocalizeRestrict g).map (yoneda.map s))
      ((restrictYonedaEquiv g V _).symm (𝟙 _)) := by
  have w : (restrictYonedaEquiv g (restrictReindex g s) _).symm
        (yoneda.map (restrictReindexIso g s).hom) ≫ (relocalizeRestrict g).map (yoneda.map s) =
      yoneda.map (restrictReindexSnd g s) ≫ (restrictYonedaEquiv g V _).symm (𝟙 _) := by
    rw [← restrictYonedaEquiv_symm_comp, ← restrictYonedaEquiv_symm_yoneda_map_comp,
      ← yoneda.map_comp, restrictReindexIso_hom_comp, Category.comp_id]
  refine .of_forall_isPullback_app fun T ↦ (Types.isPullback_iff _ _ _ _).2
    ⟨NatTrans.congr_app w T, fun k k' h ↦ ?_, fun n m h ↦ ?_⟩
  · rw [restrictYonedaEquiv_symm_app_apply, restrictYonedaEquiv_symm_app_apply] at h
    have hk : (Over.map g).map k = (Over.map g).map k' :=
      (cancel_mono (restrictReindexIso g s).hom).1 h.1
    exact Over.OverMorphism.ext (congrArg (fun l : (Over.map g).obj (unop T) ⟶
      (Over.map g).obj (restrictReindex g s) ↦ Over.Hom.left l) hk)
  · rw [restrictYonedaEquiv_symm_app_apply] at h
    have hl : n.left ≫ s.left = m.left := by simpa using congrArg Over.Hom.left h
    refine ⟨Over.homMk n.left ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ V.hom) hl).trans (Over.w m))), ?_, Over.OverMorphism.ext hl⟩
    rw [restrictYonedaEquiv_symm_app_apply]
    exact Over.OverMorphism.ext (Category.comp_id n.left)

/-- A morphism `t` to the restriction of `G` factors through the restriction of the morphism to `G`
that corresponds to `t`. -/
theorem eq_restrictYonedaUnit_comp {V : Over X} {G : (Over Y)ᵒᵖ ⥤ Type v}
    (t : yoneda.obj V ⟶ (relocalizeRestrict g).obj G) :
    t = (restrictYonedaEquiv g V (yoneda.obj ((Over.map g).obj V))).symm
        (𝟙 (yoneda.obj ((Over.map g).obj V))) ≫
      (relocalizeRestrict g).map (restrictYonedaEquiv g V G t) := by
  rw [← restrictYonedaEquiv_symm_comp, Category.id_comp, Equiv.symm_apply_apply]

/-- If `b`, with the morphism `s` to `V`, represents the base change of `h : A ⟶ G` along the
morphism to `G` that corresponds to `t`, then `b`, viewed over `X`, represents the base change of
the restriction of `h` along `t`. -/
theorem isPullback_restrictReindex {A G : (Over Y)ᵒᵖ ⥤ Type v} (h : A ⟶ G)
    (t : yoneda.obj V ⟶ (relocalizeRestrict g).obj G) {fs : yoneda.obj b ⟶ A}
    (hpb : IsPullback fs (yoneda.map s) h (restrictYonedaEquiv g V G t)) :
    IsPullback ((restrictYonedaEquiv g (restrictReindex g s) A).symm
        (yoneda.map (restrictReindexIso g s).hom ≫ fs))
      (yoneda.map (restrictReindexSnd g s))
      ((relocalizeRestrict g).map h) t := by
  have := (isPullback_restrictReindex_yoneda g s).paste_horiz (hpb.map (relocalizeRestrict g))
  rwa [← restrictYonedaEquiv_symm_comp, ← eq_restrictYonedaUnit_comp] at this

end Reindex

/-- Restriction preserves representable morphisms of presheaves. -/
theorem relativelyRepresentable_relocalizeRestrict_map
    {A G : (Over Y)ᵒᵖ ⥤ Type v} {h : A ⟶ G} (hh : yoneda.relativelyRepresentable h) :
    yoneda.relativelyRepresentable ((relocalizeRestrict g).map h) := by
  intro V t
  obtain ⟨b, s, fs, hpb⟩ := hh (restrictYonedaEquiv g V G t)
  exact ⟨_, _, _, isPullback_restrictReindex g s h t hpb⟩

/-- Restriction carries a representable morphism with property `P'` to one with property `P`, if a
morphism to `V` with `P'` over `Y` has `P` over `X`. -/
theorem relative_relocalizeRestrict_map
    {P : MorphismProperty (Over X)} {P' : MorphismProperty (Over Y)} [P.RespectsIso]
    (hPP' : ∀ {V : Over X} {b : Over Y} (s : b ⟶ (Over.map g).obj V),
      P' s → P (restrictReindexSnd g s))
    {A G : (Over Y)ᵒᵖ ⥤ Type v} {h : A ⟶ G} (hh : P'.presheaf h) :
    P.presheaf ((relocalizeRestrict g).map h) := by
  refine MorphismProperty.relative.of_exists fun V t ↦ ?_
  obtain ⟨b, s, fs, hpb⟩ := hh.1 (restrictYonedaEquiv g V G t)
  exact ⟨_, _, _, isPullback_restrictReindex g s h t hpb, hPP' s (hh.2 _ _ _ hpb)⟩

section Representable

variable [Limits.HasPullbacks C]

/-- The restriction of the presheaf of `X'` over `Y` is represented by the base change of `X'` along
`g`. See also [SGA, 3 I 1.6.1]. -/
noncomputable def restrictYonedaRepresentableBy (X' : Over Y) :
    ((relocalizeRestrict g).obj (yoneda.obj X')).RepresentableBy
      ((Over.pullback g).obj X') where
  homEquiv {T} := ((Over.mapPullbackAdj g).homEquiv T X').symm
  homEquiv_comp f k := (Over.mapPullbackAdj g).homEquiv_naturality_left_symm f k

/-- The restriction of the presheaf of `X'` over `Y` is the presheaf of the base change of `X'`
along `g`. -/
noncomputable def restrictYonedaIso (X' : Over Y) :
    yoneda.obj ((Over.pullback g).obj X') ≅ (relocalizeRestrict g).obj (yoneda.obj X') :=
  Functor.representableByEquiv (restrictYonedaRepresentableBy g X')

/-- The isomorphism `CategoryTheory.OverShriek.restrictYonedaIso` corresponds to the projection from
the base change of `X'` to `X'`. -/
theorem restrictYonedaIso_hom (X' : Over Y) :
    (restrictYonedaIso g X').hom = (restrictYonedaEquiv g _ _).symm
      (yoneda.map ((Over.mapPullbackAdj g).counit.app X')) := by
  ext T k
  exact ((Over.mapPullbackAdj g).homEquiv_counit _ _ _).trans
    (restrictYonedaEquiv_symm_app_apply g (yoneda.map ((Over.mapPullbackAdj g).counit.app X'))
      (unop T) k).symm

/-- The morphism from the presheaf of `V` to the restriction of the presheaf of `V` over `Y` is the
unit of the adjunction between `Over.map g` and the base change along `g`. -/
theorem restrictYonedaUnit_eq (V : Over X) :
    (restrictYonedaEquiv g V (yoneda.obj ((Over.map g).obj V))).symm
        (𝟙 (yoneda.obj ((Over.map g).obj V))) =
      yoneda.map ((Over.mapPullbackAdj g).unit.app V) ≫
        (restrictYonedaIso g ((Over.map g).obj V)).hom := by
  have h := restrictYonedaEquiv_symm_yoneda_map_comp g ((Over.mapPullbackAdj g).unit.app V)
    (yoneda.map ((Over.mapPullbackAdj g).counit.app ((Over.map g).obj V)))
  have h₁ : yoneda.map ((Over.map g).map ((Over.mapPullbackAdj g).unit.app V)) ≫
      yoneda.map ((Over.mapPullbackAdj g).counit.app ((Over.map g).obj V)) = 𝟙 _ :=
    (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map
      ((Over.mapPullbackAdj g).left_triangle_components V)).trans (yoneda.map_id _))
  exact (congrArg (restrictYonedaEquiv g V _).symm h₁).symm.trans <|
    h.trans (congrArg (_ ≫ ·) (restrictYonedaIso_hom g _).symm)

/-- `CategoryTheory.OverShriek.restrictYonedaIso` is natural in the object. -/
theorem restrictYonedaIso_naturality {X' Y' : Over Y} (k : X' ⟶ Y') :
    yoneda.map ((Over.pullback g).map k) ≫ (restrictYonedaIso g Y').hom =
      (restrictYonedaIso g X').hom ≫ (relocalizeRestrict g).map (yoneda.map k) := by
  rw [restrictYonedaIso_hom, restrictYonedaIso_hom, ← restrictYonedaEquiv_symm_yoneda_map_comp,
    ← restrictYonedaEquiv_symm_comp, ← yoneda.map_comp, ← yoneda.map_comp]
  exact congrArg (fun l ↦ (restrictYonedaEquiv g _ _).symm (yoneda.map l))
    ((Over.mapPullbackAdj g).counit.naturality k)

/-- For a morphism `k` over `Y`, the morphism underlying the base change of `k` along `g` is the
base change of the morphism underlying `k`. -/
theorem isPullback_pullback_map {g₁ g₂ : Over Y} (k : g₁ ⟶ g₂) :
    IsPullback ((Over.pullback g).map k).left (pullback.fst g₁.hom g)
      (pullback.fst g₂.hom g) k.left :=
  .of_right (by simpa using (IsPullback.of_hasPullback g₁.hom g).flip) (by simp)
    (IsPullback.of_hasPullback g₂.hom g).flip

end Representable

end CategoryTheory.OverShriek

namespace AlgebraicGeometry

universe w

variable (B : BigFppfSite.{w}) (S S' : Scheme.{w}) (hS : B.Contains S) (hS' : B.Contains S')
  (g : B.obj hS ⟶ B.obj hS')

/-- Restriction along `g` carries sheaves on the big fppf site of `S'` to sheaves on that of `S`. -/
theorem isSheaf_relocalizeRestrict (F' : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type w)
    (hF' : Presheaf.IsSheaf (BigFppfOver.topology B S' hS') F') :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS)
      ((OverShriek.relocalizeRestrict g).obj F') :=
  (((Over.map g).sheafPushforwardContinuous (Type w)
    (BigFppfOver.topology B S hS) (BigFppfOver.topology B S' hS')).obj ⟨F', hF'⟩).property

/-- A property of the morphism of schemes `s : b ⟶ V` over `S'` holds for `s` over `S`. -/
theorem inverseImage_restrictReindexSnd (Q : MorphismProperty Scheme.{w})
    {V : BigFppfOver B S hS} {b : BigFppfOver B S' hS'} (s : b ⟶ (Over.map g).obj V)
    (hs : MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S' hS') s) :
    MorphismProperty.inverseImage Q (BigFppfOver.toScheme B S hS)
      (OverShriek.restrictReindexSnd g s) := hs

/-- The restriction of a chart `q` of `F'`, a chart of the restriction of `F'`, has every property
of morphisms of schemes that `q` has. -/
private theorem presheaf_restrictYonedaIso_hom_comp
    (Q : MorphismProperty Scheme.{w}) [Q.RespectsIso]
    {F' : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type w} {U : BigFppfOver B S' hS'} {q : yoneda.obj U ⟶ F'}
    (hq : (Q.inverseImage (BigFppfOver.toScheme B S' hS')).presheaf q) :
    (Q.inverseImage (BigFppfOver.toScheme B S hS)).presheaf
      ((OverShriek.restrictYonedaIso g U).hom ≫ (OverShriek.relocalizeRestrict g).map q) :=
  have := MorphismProperty.RespectsIso.inverseImage Q (BigFppfOver.toScheme B S hS)
  MorphismProperty.RespectsIso.precomp _ _ _
    (OverShriek.relative_relocalizeRestrict_map g
      (inverseImage_restrictReindexSnd B S S' hS hS' g Q) hq)

/-- **Part (1) of [Stacks, Tag 03I5].** The restriction of an algebraic space over `S'` along a
morphism `g : S ⟶ S'` of a big fppf site is an algebraic space over `S`. -/
@[stacks 03I5 "part (1), algebraicity"]
theorem isAlgebraicSpace_relocalizeRestrict
    (F' : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type w) (hF' : IsAlgebraicSpace B S' hS' F') :
    IsAlgebraicSpace B S hS ((OverShriek.relocalizeRestrict g).obj F') where
  isSheaf := isSheaf_relocalizeRestrict B S S' hS hS' g F' hF'.isSheaf
  diagonal_representable := by
    refine Functor.relativelyRepresentable.diag_of_map_from_obj fun V e ↦ ?_
    rw [OverShriek.eq_restrictYonedaUnit_comp g e, OverShriek.restrictYonedaUnit_eq]
    refine MorphismProperty.comp_mem _ _ _ ?_
      (OverShriek.relativelyRepresentable_relocalizeRestrict_map g
        (Functor.relativelyRepresentable.of_diag hF'.diagonal_representable _))
    exact MorphismProperty.RespectsIso.postcomp _ _ _
      (Functor.relativelyRepresentable.map yoneda _)
  exists_atlas := by
    obtain ⟨U, q, hqS, hqE⟩ := hF'.exists_atlas
    have : MorphismProperty.RespectsIso (@Etale.{w}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact ⟨(Over.pullback g).obj U, _,
      presheaf_restrictYonedaIso_hom_comp B S S' hS hS' g _ hqS,
      presheaf_restrictYonedaIso_hom_comp B S S' hS hS' g _ hqE⟩

add_to_stacks 03I4 "restriction_algebraic_space, algebraicity"
  isAlgebraicSpace_relocalizeRestrict

/-- The base change along `g` of an étale morphism over `S'` is étale. -/
private theorem etale_pullback_map {U R : BigFppfOver B S' hS'} (k : R ⟶ U)
    (hk : Etale ((Over.post B.inclusion).map k).left) :
    Etale ((Over.post B.inclusion).map ((Over.pullback g).map k)).left :=
  MorphismProperty.of_isPullback (P := @Etale.{w})
    ((OverShriek.isPullback_pullback_map g k).map B.inclusion).flip hk

/-- **Part (6) of [Stacks, Tag 03I4].** The restriction along `g : S ⟶ S'` of a presentation
`U'/R'` of an algebraic space over `S'`: the presentation of the restricted space by the base
changes of `U'` and `R'` along `g`. -/
@[stacks 03I4 "part (6): restriction of a presentation"]
noncomputable def baseChangePresentation
    {F' : (BigFppfOver B S' hS')ᵒᵖ ⥤ Type w} {hF' : IsAlgebraicSpace B S' hS' F'}
    (P' : Space.Presentation B S' hS' F' hF') :
    Space.Presentation B S hS ((OverShriek.relocalizeRestrict g).obj F')
      (isAlgebraicSpace_relocalizeRestrict B S S' hS hS' g F' hF') :=
  have hetale : MorphismProperty.RespectsIso (@Etale.{w}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hpb := (P'.isPullback.map (OverShriek.relocalizeRestrict g)).of_iso'
    (OverShriek.restrictYonedaIso g P'.R) (OverShriek.restrictYonedaIso g P'.U)
    (OverShriek.restrictYonedaIso g P'.U) (Iso.refl _)
    (OverShriek.restrictYonedaIso_naturality g P'.target).symm
    (OverShriek.restrictYonedaIso_naturality g P'.source).symm
    (by simp) (by simp)
  { U := (Over.pullback g).obj P'.U
    R := (Over.pullback g).obj P'.R
    target := (Over.pullback g).map P'.target
    source := (Over.pullback g).map P'.source
    isEtaleEquivalenceRelation :=
      { isEquivalenceRelation := by
          simpa only [DCAG.Groupoids.PreRelation.target, DCAG.Groupoids.PreRelation.source,
            prod.lift_fst, prod.lift_snd] using
            Space.isEquivalenceRelation_of_isPullback B S hS _ _ _ hpb
        etale_source := by
          have h := P'.isEtaleEquivalenceRelation.etale_source
          simp only [DCAG.Groupoids.PreRelation.source, prod.lift_snd] at h ⊢
          exact etale_pullback_map B S S' hS hS' g P'.source h
        etale_target := by
          have h := P'.isEtaleEquivalenceRelation.etale_target
          simp only [DCAG.Groupoids.PreRelation.target, prod.lift_fst] at h ⊢
          exact etale_pullback_map B S S' hS hS' g P'.target h }
    toSpace := (OverShriek.restrictYonedaIso g P'.U).hom ≫
      (OverShriek.relocalizeRestrict g).map P'.toSpace
    surjective := by exact presheaf_restrictYonedaIso_hom_comp B S S' hS hS' g _ P'.surjective
    etale := by exact presheaf_restrictYonedaIso_hom_comp B S S' hS hS' g _ P'.etale
    isPullback := hpb }

end AlgebraicGeometry
