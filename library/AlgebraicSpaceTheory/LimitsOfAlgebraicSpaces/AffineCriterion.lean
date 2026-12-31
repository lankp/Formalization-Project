/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/AffineCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Flatness.Flattening.LimitPreserving

/-!
# The affine-limit criterion for relatively limit preserving transformations

## Main results

* `AlgebraicGeometry.relativelyLimitPreserving_iff_affineLimit_isPullback`: a transformation
  `F ⟶ G` is relatively limit preserving if and only if `colim F(T_i) = F(T) ×_{G(T)} colim G(T_i)`
  for each cofiltered limit `T = lim T_i` of affine schemes.

## Implementation notes

The values are lifted to a universe in which the colimits exist.

## References

* [Stacks Project, Tag 06BC](https://stacks.math.columbia.edu/tag/06BC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w w' z z'

namespace AlgebraicGeometry

/-- The cone over `i` of a limit cone of schemes is a limit cone. -/
private noncomputable def isLimitMapOverPost
    {C : Type z} [Category.{z'} C]
    {I : Type w} [Category.{w'} I] [IsCofiltered I]
    (T : C ⥤ Scheme.{u}) (D : I ⥤ C) (c : Cone D)
    (hc : IsLimit (T.mapCone c)) (i : I) :
    IsLimit ((Over.forget (D.obj i) ⋙ T).mapCone (c.overPost i)) :=
  (Functor.Initial.isLimitWhiskerEquiv (Over.forget i) (T.mapCone c)).symm hc

/-- The criterion for one cofiltered cone `c`: a lift of a section at a stage over the vertex comes
from a lift at a later stage, and two lifts at a stage that agree at the vertex agree at a later
stage. -/
private structure LiftsFromStages {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v} (a : F ⟶ G) {I : Type w} [Category.{w'} I]
    {D : I ⥤ BigFppfOver B S hS} (c : Cone D) : Prop where
  /-- A lift over the vertex comes from a later stage. -/
  exists_lift (i : I) (y : G.obj (op (D.obj i))) (x : F.obj (op c.pt))
    (h : a.app _ x = G.map (c.π.app i).op y) :
    ∃ (j : I) (m : j ⟶ i) (x' : F.obj (op (D.obj j))),
      a.app _ x' = G.map (D.map m).op y ∧ F.map (c.π.app j).op x' = x
  /-- Two lifts of one section that agree at the vertex agree at a later stage. -/
  exists_map_eq (i : I) (x x' : F.obj (op (D.obj i))) (h : a.app _ x = a.app _ x')
    (hc : F.map (c.π.app i).op x = F.map (c.π.app i).op x') :
    ∃ (j : I) (m : j ⟶ i), F.map (D.map m).op x = F.map (D.map m).op x'

section Criterion

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v} {a : F ⟶ G}

/-- The presheaf of lifts of `y` sends a cone over `X` to a colimit if lifts come from stages. -/
private theorem LiftsFromStages.isColimit_sectionFiber {X : BigFppfOver B S hS}
    (y : G.obj (op X)) {I : Type w} [Category.{w'} I] [IsCofiltered I] {D : I ⥤ Over X}
    {c : Cone D} (h : LiftsFromStages a ((Over.forget X).mapCone c)) :
    Nonempty (IsColimit ((sectionFiber B S hS a X y).mapCocone c.op)) := by
  have hG {Y Z : Over X} (f : Y ⟶ Z) : G.map f.left.op (G.map Z.hom.op y) = G.map Y.hom.op y := by
    rw [← Functor.map_comp_apply, ← op_comp, Over.w f]
  refine isColimit_mapCocone_of_exists_of_eventually_eq _ D c (fun x ↦ ?_) fun i x x' hx ↦ ?_
  · obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
    obtain ⟨j, m, x', hx', hc⟩ := h.exists_lift i (G.map (D.obj i).hom.op y) x.1
      (x.2.trans (hG (c.π.app i)).symm)
    exact ⟨j, ⟨x', hx'.trans (hG (D.map m))⟩, Subtype.ext hc⟩
  · obtain ⟨j, m, hm⟩ := h.exists_map_eq i x.1 x'.1 (x.2.trans x'.2.symm) (congrArg Subtype.val hx)
    exact ⟨j, m, Subtype.ext hm⟩

/-- Lifts come from stages if the presheaf of lifts of each section at a stage `i` sends the cone
over `i` to a colimit. -/
private theorem liftsFromStages_of_isColimit {I : Type w} [Category.{w'} I] [IsCofiltered I]
    {D : I ⥤ BigFppfOver B S hS} {c : Cone D}
    (h : ∀ (i : I) (y : G.obj (op (D.obj i))),
      Nonempty (IsColimit ((sectionFiber B S hS a (D.obj i) y).mapCocone (c.overPost i).op))) :
    LiftsFromStages a c where
  exists_lift i y x hx := by
    obtain ⟨t, x', hx'⟩ := Types.jointly_surjective_of_isColimit (h i y).some ⟨x, hx⟩
    exact ⟨t.unop.left, t.unop.hom, x'.1, x'.2, congrArg Subtype.val hx'⟩
  exists_map_eq i x x' hx hc := by
    let p (z : F.obj (op (D.obj i))) (hz : a.app _ z = a.app _ x) :
        (sectionFiber B S hS a (D.obj i) (a.app _ x)).obj
          (op ((Over.post D).obj (Over.mk (𝟙 i)))) := ⟨z, by
      dsimp
      rwa [D.map_id, op_id, G.map_id]⟩
    obtain ⟨t, m, hm⟩ := (Types.FilteredColimit.isColimit_eq_iff' (h i (a.app _ x)).some
      (p x rfl) (p x' hx.symm)).mp (Subtype.ext hc)
    exact ⟨t.unop.left, m.unop.left, congrArg Subtype.val hm⟩

variable {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I] {D : I ⥤ BigFppfOver B S hS}

/-- The square of a cone in the affine-limit criterion. -/
private abbrev AffineLimitSquare (a : F ⟶ G) (c : Cone D) : Prop :=
  let U := CategoryTheory.uliftFunctor.{max w w', v}
  IsPullback
    (colimit.desc (D.op ⋙ F ⋙ U) ((F ⋙ U).mapCocone c.op))
    (colimMap (Functor.whiskerLeft D.op (Functor.whiskerRight a U)))
    (U.map (a.app (op c.pt)))
    (colimit.desc (D.op ⋙ G ⋙ U) ((G ⋙ U).mapCocone c.op))

omit [IsCofiltered I] in
/-- The left vertical map of the square on the class of a section at a stage. -/
private theorem colimMap_ι_apply (i : Iᵒᵖ) (x : F.obj (op (D.obj i.unop))) :
    colimMap (Functor.whiskerLeft D.op (Functor.whiskerRight a uliftFunctor.{max w w', v}))
        (colimit.ι (D.op ⋙ F ⋙ uliftFunctor.{max w w', v}) i ⟨x⟩) =
      colimit.ι (D.op ⋙ G ⋙ uliftFunctor.{max w w', v}) i ⟨a.app _ x⟩ :=
  ConcreteCategory.congr_hom (ι_colimMap
    (Functor.whiskerLeft D.op (Functor.whiskerRight a uliftFunctor.{max w w', v})) i) ⟨x⟩

omit [IsCofiltered I] in
/-- The horizontal maps of the square on the class of a section at a stage. -/
private theorem colimit_desc_ι_apply (H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v) (c : Cone D)
    (i : Iᵒᵖ) (x : H.obj (op (D.obj i.unop))) :
    colimit.desc (D.op ⋙ H ⋙ uliftFunctor.{max w w', v}) ((H ⋙ uliftFunctor).mapCocone c.op)
        (colimit.ι (D.op ⋙ H ⋙ uliftFunctor.{max w w', v}) i ⟨x⟩) =
      ⟨H.map (c.π.app i.unop).op x⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc ((H ⋙ uliftFunctor).mapCocone c.op) i) ⟨x⟩

omit [IsCofiltered I] in
/-- The square of a cone commutes. -/
private theorem affineLimitSquare_comm (a : F ⟶ G) (c : Cone D) :
    colimit.desc (D.op ⋙ F ⋙ uliftFunctor.{max w w', v}) ((F ⋙ uliftFunctor).mapCocone c.op) ≫
        uliftFunctor.{max w w', v}.map (a.app (op c.pt)) =
      colimMap (Functor.whiskerLeft D.op (Functor.whiskerRight a uliftFunctor.{max w w', v})) ≫
        colimit.desc (D.op ⋙ G ⋙ uliftFunctor.{max w w', v})
          ((G ⋙ uliftFunctor).mapCocone c.op) := by
  refine colimit.hom_ext fun i ↦ ?_
  ext ⟨x⟩
  refine (congrArg (uliftFunctor.{max w w', v}.map (a.app (op c.pt)))
    (colimit_desc_ι_apply F c i x)).trans (Eq.trans ?_ (congrArg
      (colimit.desc (D.op ⋙ G ⋙ uliftFunctor.{max w w', v}) ((G ⋙ uliftFunctor).mapCocone c.op))
      (colimMap_ι_apply i x)).symm)
  exact (congrArg ULift.up (NatTrans.naturality_apply a (c.π.app i.unop).op x)).trans
    (colimit_desc_ι_apply G c i _).symm

/-- If the square of a cone is cartesian, then lifts come from stages. -/
private theorem AffineLimitSquare.liftsFromStages {c : Cone D}
    (h : AffineLimitSquare.{u, v, w, w'} a c) : LiftsFromStages a c := by
  obtain ⟨-, hinj, hsurj⟩ := (Types.isPullback_iff _ _ _ _).mp h
  refine ⟨fun i y x hx ↦ ?_, fun i x x' hx hc ↦ ?_⟩
  · obtain ⟨z, hz, hz'⟩ := hsurj ⟨x⟩ (colimit.ι (D.op ⋙ G ⋙ uliftFunctor) (op i) ⟨y⟩)
      ((congrArg ULift.up hx).trans (colimit_desc_ι_apply G c (op i) y).symm)
    obtain ⟨j, ⟨x₁⟩, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) z
    obtain ⟨k, f, g, hk⟩ :=
      (Types.FilteredColimit.colimit_eq_iff _).mp ((colimMap_ι_apply j x₁).symm.trans hz')
    have hk' : G.map (D.map f.unop).op (a.app _ x₁) = G.map (D.map g.unop).op y :=
      congrArg ULift.down hk
    refine ⟨k.unop, g.unop, F.map (D.map f.unop).op x₁,
      (NatTrans.naturality_apply a _ x₁).trans hk', ?_⟩
    rw [← Functor.map_comp_apply, ← op_comp, c.w f.unop]
    exact congrArg ULift.down ((colimit_desc_ι_apply F c j x₁).symm.trans hz)
  · obtain ⟨j, f, hj⟩ := (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit _)
      (i := op i) (ULift.up x) (ULift.up x')).mp <| hinj _ _
        ⟨(colimit_desc_ι_apply F c (op i) x).trans ((congrArg ULift.up hc).trans
          (colimit_desc_ι_apply F c (op i) x').symm),
        (colimMap_ι_apply (op i) x).trans ((congrArg (fun y ↦ colimit.ι
          (D.op ⋙ G ⋙ uliftFunctor) (op i) (ULift.up y)) hx).trans
            (colimMap_ι_apply (op i) x').symm)⟩
    exact ⟨j.unop, f.unop, congrArg ULift.down hj⟩

/-- If lifts come from stages, then the square of the cone is cartesian. -/
private theorem LiftsFromStages.affineLimitSquare {c : Cone D} (h : LiftsFromStages a c) :
    AffineLimitSquare.{u, v, w, w'} a c := by
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨affineLimitSquare_comm a c,
    fun z z' ⟨hz, hz'⟩ ↦ ?_, fun ⟨x⟩ z hx ↦ ?_⟩
  · obtain ⟨i, ⟨x⟩, ⟨x'⟩, rfl, rfl⟩ :=
      Types.FilteredColimit.jointly_surjective_of_isColimit₂ (colimit.isColimit _) z z'
    obtain ⟨k, f, hk⟩ := (Types.FilteredColimit.isColimit_eq_iff'
      (colimit.isColimit (D.op ⋙ G ⋙ uliftFunctor.{max w w', v})) (ULift.up (a.app _ x))
        (ULift.up (a.app _ x'))).mp
          ((colimMap_ι_apply i x).symm.trans (hz'.trans (colimMap_ι_apply i x')))
    have hc := congrArg ULift.down
      ((colimit_desc_ι_apply F c i x).symm.trans (hz.trans (colimit_desc_ι_apply F c i x')))
    have hk' : G.map (D.map f.unop).op (a.app _ x) = G.map (D.map f.unop).op (a.app _ x') :=
      congrArg ULift.down hk
    obtain ⟨j, m, hm⟩ := h.exists_map_eq k.unop (F.map (D.map f.unop).op x)
      (F.map (D.map f.unop).op x')
      ((NatTrans.naturality_apply a _ x).trans (hk'.trans (NatTrans.naturality_apply a _ x').symm))
      (by simpa only [← Functor.map_comp_apply, ← op_comp, c.w f.unop] using hc)
    refine (Types.FilteredColimit.isColimit_eq_iff' (colimit.isColimit _) _ _).mpr
      ⟨op j, f ≫ m.op, congrArg ULift.up (?_ : F.map (D.map (m ≫ f.unop)).op x =
        F.map (D.map (m ≫ f.unop)).op x')⟩
    simpa only [← Functor.map_comp_apply, ← op_comp, ← D.map_comp] using hm
  · obtain ⟨i, ⟨y⟩, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit _) z
    obtain ⟨j, m, x', hx', hc⟩ := h.exists_lift i.unop y x
      (congrArg ULift.down (hx.trans (colimit_desc_ι_apply G c i y)))
    refine ⟨colimit.ι (D.op ⋙ F ⋙ uliftFunctor) (op j) ⟨x'⟩,
      (colimit_desc_ι_apply F c (op j) x').trans (congrArg ULift.up hc), ?_⟩
    refine (colimMap_ι_apply (op j) x').trans ((congrArg (fun y ↦ colimit.ι
      (D.op ⋙ G ⋙ uliftFunctor) (op j) (ULift.up y)) hx').trans ?_)
    exact colimit.w_apply (D.op ⋙ G ⋙ uliftFunctor.{max w w', v}) m.op ⟨y⟩

end Criterion

/-- A transformation of presheaves is relatively limit preserving if and only if, for each
cofiltered limit of affine schemes, the square of the colimits of its values and the values at the
limit is cartesian. -/
@[stacks 06BC]
theorem relativelyLimitPreserving_iff_affineLimit_isPullback
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}
    (a : F ⟶ G) :
    RelativelyLimitPreserving.{u, v, max w w', w'} B S hS a ↔
      ∀ (I : Type (max w w')) [Category.{w'} I] [IsCofiltered I]
        (D : I ⥤ BigFppfOver B S hS) (c : Cone D),
        IsLimit ((BigFppfOver.toScheme B S hS).mapCone c) →
        (∀ i, IsAffine ((BigFppfOver.toScheme B S hS).obj (D.obj i))) →
        IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt) →
          let U := CategoryTheory.uliftFunctor.{max w w', v}
          let F' := F ⋙ U
          let G' := G ⋙ U
          IsPullback
            (colimit.desc (D.op ⋙ F') (F'.mapCocone c.op))
            (colimMap (Functor.whiskerLeft D.op (Functor.whiskerRight a U)))
            (U.map (a.app (op c.pt)))
            (colimit.desc (D.op ⋙ G') (G'.mapCocone c.op)) := by
  refine ⟨fun h I _ _ D c hc hD hC ↦ ?_, fun h X y I _ _ D c hc hD hC ↦ ?_⟩
  · refine (liftsFromStages_of_isColimit fun i y ↦ ?_).affineLimitSquare
    exact h (D.obj i) y (Over i) (Over.post D) (c.overPost i)
      (isLimitMapOverPost (BigFppfOver.toScheme B S hS) D c hc i) (fun t ↦ hD t.left) hC
  · exact (AffineLimitSquare.liftsFromStages (h I (D ⋙ Over.forget X) ((Over.forget X).mapCone c)
      (hc.ofIsoLimit (Functor.mapConeMapCone c).symm) hD hC)).isColimit_sectionFiber y

end AlgebraicGeometry
