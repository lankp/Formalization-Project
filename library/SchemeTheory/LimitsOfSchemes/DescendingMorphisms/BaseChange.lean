/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Preserves.Over
public import Mathlib.CategoryTheory.Presentable.Directed
public import Preliminaries.Categories.Comma.Over.EssentiallySmall
public import SchemeTheory.LimitsOfSchemes.OverPullback

/-!
# Base change along a cofiltered inverse system of schemes

Let `D : I ⥤ Scheme` be a cofiltered diagram with affine transition morphisms and limit cone `c`,
and fix a stage `i` and a scheme `X` over `D.obj i`. Pulling `X` back along the transition morphisms
`D.map g` for `g : j ⟶ i` produces a diagram `baseChangeDiagram D i X` indexed by `Over i`, whose
limit is the base change of `X` to `c.pt`.

## Main definitions

* `AlgebraicGeometry.baseChangeDiagram`, `AlgebraicGeometry.baseChangeCone` and
  `AlgebraicGeometry.baseChangeConeIsLimit`: the diagram of base changes of a scheme over a stage,
  its canonical cone and the proof that the cone is a limit.
* `AlgebraicGeometry.baseChangeMap`: the morphism `T ×_S X ⟶ T ×_S Y` induced by a morphism `X ⟶ Y`
  over `S`, with the base-change parameter in the first factor.
* `AlgebraicGeometry.baseChangeTransition`: the morphism `T' ×_S X ⟶ T ×_S X` induced by a morphism
  `T' ⟶ T` over `S`.
* `AlgebraicGeometry.baseChangeDiagramMap`: the natural transformation between the base-change
  diagrams of two schemes over a stage.
* `AlgebraicGeometry.baseChangeMapOpenCover`: the open cover of `T ×_S X` obtained from an open
  cover of `X` by base change.

## Main results

* `AlgebraicGeometry.baseChangeMap_isPullback` and
  `AlgebraicGeometry.baseChangeTransition_isPullback`: the two comparison morphisms sit in pullback
  squares, so every property stable under base change transfers along them.
* `AlgebraicGeometry.baseChangeMap_prop_iff` and `AlgebraicGeometry.overPullback_map_isPullback`
  identify `baseChangeMap` with the morphism `CategoryTheory.Over.pullback` produces.
* `AlgebraicGeometry.overPullback_map_comp` and `AlgebraicGeometry.overPullback_map_comp_iff`: base
  change along a composite agrees with iterated base change.
* `AlgebraicGeometry.exists_finite_affine_charts`: a morphism with quasi-compact source admits
  finitely many affine source charts, each mapping into an affine chart of the target.
* `AlgebraicGeometry.prop_overPullback_chart` and
  `AlgebraicGeometry.prop_overPullback_map_of_charts`: a property local at the source holds for a
  base change exactly when it holds for the base change of every chart.
* `AlgebraicGeometry.exists_prop_overPullback_of_affine`: a property local at the source descends to
  a stage if it does so for morphisms of affine schemes.
* `AlgebraicGeometry.exists_prop_overPullback_of_isAffineHom`: the same for affine morphisms and a
  property local at the target.
* `AlgebraicGeometry.common_stage_of_finite`: finitely many properties, each holding at some stage
  and inherited by later stages, hold simultaneously at one stage.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry

/-! ### Comparison morphisms between base changes -/

section Comparison

variable {S T T' : Scheme.{u}}

/-- The morphism `T ×_S X ⟶ T ×_S Y` induced by a morphism `f : X ⟶ Y` of schemes over `S`. The
base-change parameter is the first pullback factor. -/
noncomputable def baseChangeMap (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) :
    pullback g X.hom ⟶ pullback g Y.hom :=
  pullback.lift (pullback.fst g X.hom) (pullback.snd g X.hom ≫ f.left) (by
    rw [Category.assoc, f.w]
    exact pullback.condition)

/-- `AlgebraicGeometry.baseChangeMap` commutes with the projections to `T`. -/
@[simp, reassoc (attr := simp)]
lemma baseChangeMap_fst (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) :
    baseChangeMap g X Y f ≫ pullback.fst g Y.hom = pullback.fst g X.hom :=
  pullback.lift_fst _ _ _

/-- `AlgebraicGeometry.baseChangeMap` lies over `f` on the second pullback factor. -/
@[simp, reassoc (attr := simp)]
lemma baseChangeMap_snd (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) :
    baseChangeMap g X Y f ≫ pullback.snd g Y.hom = pullback.snd g X.hom ≫ f.left :=
  pullback.lift_snd _ _ _

/-- `AlgebraicGeometry.baseChangeMap` is the base change of `f` along the second projection. -/
lemma baseChangeMap_isPullback (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) :
    IsPullback (baseChangeMap g X Y f) (pullback.snd g X.hom) (pullback.snd g Y.hom) f.left := by
  refine ⟨⟨baseChangeMap_snd g X Y f⟩, ⟨PullbackCone.IsLimit.mk _ ?_ ?_ ?_ ?_⟩⟩
  · intro s
    exact pullback.lift (s.fst ≫ pullback.fst g Y.hom) s.snd (by
      calc
        (s.fst ≫ pullback.fst g Y.hom) ≫ g = s.fst ≫ pullback.snd g Y.hom ≫ Y.hom := by
          simp [Category.assoc, pullback.condition]
        _ = (s.snd ≫ f.left) ≫ Y.hom := by rw [← Category.assoc, s.condition]
        _ = s.snd ≫ X.hom := by simp [Category.assoc, f.w])
  · intro s
    apply pullback.hom_ext
    · simp only [Category.assoc, baseChangeMap, pullback.lift_fst]
    · simp only [Category.assoc, baseChangeMap, pullback.lift_snd]
      simpa only [← Category.assoc, pullback.lift_snd] using s.condition.symm
  · intro s
    exact pullback.lift_snd _ _ _
  · intro s m hm₁ hm₂
    apply pullback.hom_ext
    · simpa only [Category.assoc, baseChangeMap, pullback.lift_fst] using
        congrArg (· ≫ pullback.fst g Y.hom) hm₁
    · simpa only [pullback.lift_snd] using hm₂

/-- `AlgebraicGeometry.baseChangeMap` is compatible with composition of morphisms over `S`. -/
lemma baseChangeMap_comp (g : T ⟶ S) (X Y Z : Over S) (p : X ⟶ Y) (q : Y ⟶ Z) :
    baseChangeMap g X Z (p ≫ q) = baseChangeMap g X Y p ≫ baseChangeMap g Y Z q := by
  apply pullback.hom_ext <;> simp [Category.assoc]

/-- Swapping the two pullback factors identifies the morphism of `CategoryTheory.Over.pullback` with
`AlgebraicGeometry.baseChangeMap`. -/
noncomputable def baseChangeMapArrowIso (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) :
    Arrow.mk ((Over.pullback g).map f).left ≅ Arrow.mk (baseChangeMap g X Y f) :=
  Arrow.isoMk (pullbackSymmetry X.hom g) (pullbackSymmetry Y.hom g) (by
    apply pullback.hom_ext
    · simp only [Arrow.mk_hom, Category.assoc, baseChangeMap_fst,
        pullbackSymmetry_hom_comp_fst, Over.pullback_map_left, pullback.lift_snd]
    · simp only [Arrow.mk_hom, Category.assoc, baseChangeMap_snd,
        pullbackSymmetry_hom_comp_snd_assoc, pullbackSymmetry_hom_comp_snd,
        Over.pullback_map_left, pullback.lift_fst])

/-- A property of morphisms of schemes which respects isomorphisms holds for
`AlgebraicGeometry.baseChangeMap` exactly when it holds for the morphism of
`CategoryTheory.Over.pullback`. -/
lemma baseChangeMap_prop_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (g : T ⟶ S)
    (X Y : Over S) (f : X ⟶ Y) :
    P (baseChangeMap g X Y f) ↔ P ((Over.pullback g).map f).left :=
  (MorphismProperty.arrow_mk_iso_iff P (baseChangeMapArrowIso g X Y f)).symm

/-- The morphism `T' ×_S X ⟶ T ×_S X` induced by a morphism `h : T' ⟶ T` over `S`. -/
noncomputable def baseChangeTransition (g : T ⟶ S) (g' : T' ⟶ S) (h : T' ⟶ T)
    (hg : h ≫ g = g') (X : Over S) : pullback g' X.hom ⟶ pullback g X.hom :=
  pullback.lift (pullback.fst g' X.hom ≫ h) (pullback.snd g' X.hom) (by
    rw [Category.assoc, hg]
    exact pullback.condition)

/-- `AlgebraicGeometry.baseChangeTransition` lies over `h` on the first pullback factor. -/
@[simp, reassoc (attr := simp)]
lemma baseChangeTransition_fst (g : T ⟶ S) (g' : T' ⟶ S) (h : T' ⟶ T) (hg : h ≫ g = g')
    (X : Over S) :
    baseChangeTransition g g' h hg X ≫ pullback.fst g X.hom = pullback.fst g' X.hom ≫ h :=
  pullback.lift_fst _ _ _

/-- `AlgebraicGeometry.baseChangeTransition` commutes with the projections to `X`. -/
@[simp, reassoc (attr := simp)]
lemma baseChangeTransition_snd (g : T ⟶ S) (g' : T' ⟶ S) (h : T' ⟶ T) (hg : h ≫ g = g')
    (X : Over S) :
    baseChangeTransition g g' h hg X ≫ pullback.snd g X.hom = pullback.snd g' X.hom :=
  pullback.lift_snd _ _ _

/-- The square comparing the base changes of a morphism to two different stages is a pullback
square. -/
lemma baseChangeTransition_isPullback (g : T ⟶ S) (g' : T' ⟶ S) (h : T' ⟶ T) (hg : h ≫ g = g')
    (X Y : Over S) (f : X ⟶ Y) :
    IsPullback (baseChangeMap g' X Y f) (baseChangeTransition g g' h hg X)
      (baseChangeTransition g g' h hg Y) (baseChangeMap g X Y f) := by
  have hbig : IsPullback (baseChangeMap g' X Y f)
      (baseChangeTransition g g' h hg X ≫ pullback.snd g X.hom)
      (baseChangeTransition g g' h hg Y ≫ pullback.snd g Y.hom) f.left := by
    simpa only [baseChangeTransition_snd] using baseChangeMap_isPullback g' X Y f
  have hcomm : baseChangeMap g' X Y f ≫ baseChangeTransition g g' h hg Y =
      baseChangeTransition g g' h hg X ≫ baseChangeMap g X Y f := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  exact IsPullback.of_bot hbig hcomm (baseChangeMap_isPullback g X Y f)

end Comparison

/-! ### The diagram of base changes over a stage -/

section Diagram

variable {I : Type v} [Category.{w} I]

/-- The diagram of base changes of a scheme `X` over the stage `D.obj i` along the transition
morphisms of the inverse system: it sends a later stage `j ⟶ i` to `D.obj j ×_{D.obj i} X`. -/
@[sga "3 VIB 10.0"]
noncomputable abbrev baseChangeDiagram (D : I ⥤ Scheme.{u}) (i : I) (X : Over (D.obj i)) :
    Over i ⥤ Scheme.{u} :=
  Over.post D ⋙ Over.pullback X.hom ⋙ Over.forget X.left

/-- The cone on `AlgebraicGeometry.baseChangeDiagram` whose point is the base change of `X` to the
limit of the inverse system. -/
noncomputable abbrev baseChangeCone (D : I ⥤ Scheme.{u}) (c : Cone D) (i : I)
    (X : Over (D.obj i)) : Cone (baseChangeDiagram D i X) :=
  (Over.pullback X.hom ⋙ Over.forget X.left).mapCone ((Over.conePost D i).obj c)

/-- The base change of a scheme over a stage to the limit of the inverse system is the limit of its
base changes to the later stages. -/
noncomputable def baseChangeConeIsLimit [IsCofiltered I] (D : I ⥤ Scheme.{u}) {c : Cone D}
    (hc : IsLimit c) (i : I) (X : Over (D.obj i)) : IsLimit (baseChangeCone D c i X) :=
  isLimitOfPreserves (Over.pullback X.hom ⋙ Over.forget X.left) (Over.isLimitConePost i hc)

variable (D : I ⥤ Scheme.{u}) (i : I) (X : Over (D.obj i))

/-- The stage of the base-change diagram at `a` is `D.obj a.left ×_{D.obj i} X`. -/
@[simp]
lemma baseChangeDiagram_obj (a : Over i) :
    (baseChangeDiagram D i X).obj a = pullback (D.map a.hom) X.hom :=
  rfl

/-- The transition morphisms of the base-change diagram are the transition morphisms of the inverse
system, base changed to `X`. -/
lemma baseChangeDiagram_map {a b : Over i} (g : a ⟶ b) :
    (baseChangeDiagram D i X).map g =
      baseChangeTransition (D.map b.hom) (D.map a.hom) (D.map g.left)
        (by rw [← D.map_comp, g.w]) X :=
  rfl

/-- The legs of the base-change cone are the transition morphisms from the limit. -/
lemma baseChangeCone_π_app (c : Cone D) (a : Over i) :
    (baseChangeCone D c i X).π.app a =
      baseChangeTransition (D.map a.hom) (c.π.app i) (c.π.app a.left)
        (by simp) X :=
  rfl

/-- The structure morphism of the base-change diagram: on a later stage `a` it is the composite
`D.obj a.left ×_{D.obj i} X ⟶ X ⟶ D.obj i`. -/
noncomputable def baseChangeStructureMap :
    baseChangeDiagram D i X ⟶ (Functor.const (Over i)).obj (D.obj i) where
  app a := ((Over.post D ⋙ Over.pullback X.hom).obj a).hom ≫ X.hom
  naturality a b g := by
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
    rw [← Category.assoc]
    exact congrArg (· ≫ X.hom) (Over.w ((Over.post D ⋙ Over.pullback X.hom).map g))

/-- The component of `AlgebraicGeometry.baseChangeStructureMap` at `a` is the second projection
followed by the structure morphism of `X`. -/
@[simp]
lemma baseChangeStructureMap_app (a : Over i) :
    (baseChangeStructureMap D i X).app a = pullback.snd (D.map a.hom) X.hom ≫ X.hom :=
  rfl

variable [∀ {a b : I} (g : a ⟶ b), IsAffineHom (D.map g)]

/-- The projection from a stage of the base-change diagram to `X` is affine. -/
lemma isAffineHom_baseChangeDiagram_snd (a : Over i) :
    IsAffineHom (pullback.snd (D.map a.hom) X.hom) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (D.map a.hom) X.hom) inferInstance

/-- The transition morphisms of the base-change diagram are affine, being base changes of the
transition morphisms of the inverse system. -/
lemma isAffineHom_baseChangeDiagram_map {a b : Over i} (g : a ⟶ b) :
    IsAffineHom ((baseChangeDiagram D i X).map g) := by
  have : IsAffineHom ((Over.post D).map g).left := by
    change IsAffineHom (D.map g.left)
    infer_instance
  exact MorphismProperty.overPullbackMap (P := @IsAffineHom) X.hom ((Over.post D).map g)
    inferInstance

/-- Every stage of the base-change diagram of an affine scheme is affine. -/
lemma isAffine_baseChangeDiagram_obj [IsAffine X.left] (a : Over i) :
    IsAffine ((baseChangeDiagram D i X).obj a) :=
  IsAffine.of_isPullback (IsPullback.of_hasPullback (D.map a.hom) X.hom).flip

/-- The projection from a stage of the base-change diagram to `X` is quasi-compact. -/
lemma quasiCompact_baseChangeDiagram_snd (a : Over i) :
    QuasiCompact (pullback.snd (D.map a.hom) X.hom) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (D.map a.hom) X.hom) inferInstance

/-- The projection from a stage of the base-change diagram to `X` is quasi-separated. -/
lemma quasiSeparated_baseChangeDiagram_snd (a : Over i) :
    QuasiSeparated (pullback.snd (D.map a.hom) X.hom) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (IsPullback.of_hasPullback (D.map a.hom) X.hom) inferInstance

/-- Every stage of the base-change diagram of a quasi-compact scheme is quasi-compact. -/
lemma compactSpace_baseChangeDiagram_obj [CompactSpace X.left] (a : Over i) :
    CompactSpace ((baseChangeDiagram D i X).obj a) :=
  @QuasiCompact.compactSpace_of_compactSpace _ _ _ (quasiCompact_baseChangeDiagram_snd D i X a)
    inferInstance

/-- Every stage of the base-change diagram of a quasi-separated scheme is quasi-separated. -/
lemma quasiSeparatedSpace_baseChangeDiagram_obj [QuasiSeparatedSpace X.left] (a : Over i) :
    QuasiSeparatedSpace ((baseChangeDiagram D i X).obj a) :=
  @quasiSeparatedSpace_of_quasiSeparated _ _ _ inferInstance
    (quasiSeparated_baseChangeDiagram_snd D i X a)

end Diagram

/-! ### The induced morphism of base-change diagrams -/

section DiagramMap

variable {I : Type v} [Category.{w} I] (D : I ⥤ Scheme.{u}) (i : I) {X Y : Over (D.obj i)}
  (f : X ⟶ Y)

/-- A morphism of schemes over a stage induces a morphism of the diagrams of base changes. -/
noncomputable def baseChangeDiagramMap : baseChangeDiagram D i X ⟶ baseChangeDiagram D i Y where
  app a := baseChangeMap (D.map a.hom) X Y f
  naturality a b g := by
    rw [baseChangeDiagram_map, baseChangeDiagram_map]
    exact (baseChangeTransition_isPullback (D.map b.hom) (D.map a.hom) (D.map g.left)
      (by rw [← D.map_comp, g.w]) X Y f).w.symm

/-- The component of `AlgebraicGeometry.baseChangeDiagramMap` at `a` is the base change of `f` along
`D.map a.hom`. -/
@[simp]
lemma baseChangeDiagramMap_app (a : Over i) :
    (baseChangeDiagramMap D i f).app a = baseChangeMap (D.map a.hom) X Y f :=
  rfl

/-- The morphism of base-change diagrams is compatible with the limit cones: every square over a leg
of the cone is a pullback square. -/
lemma baseChangeCone_π_isPullback (c : Cone D) (a : Over i) :
    IsPullback ((baseChangeCone D c i X).π.app a) (baseChangeMap (c.π.app i) X Y f)
      ((baseChangeDiagramMap D i f).app a) ((baseChangeCone D c i Y).π.app a) := by
  rw [baseChangeCone_π_app, baseChangeCone_π_app]
  exact (baseChangeTransition_isPullback (D.map a.hom) (c.π.app i) (c.π.app a.left)
    (by simp) X Y f).flip

end DiagramMap

/-! ### Base change along a composite -/

section Comp

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] {S T U : Scheme.{u}}
  (g : T ⟶ S) (h : U ⟶ T) {X Y : Over S} (f : X ⟶ Y)

/-- Base change along a composite agrees with iterated base change. -/
noncomputable def overPullbackCompArrowIso :
    Arrow.mk ((Over.pullback (h ≫ g)).map f).left ≅
      Arrow.mk ((Over.pullback h).map ((Over.pullback g).map f)).left :=
  Arrow.isoMk ((Over.forget _).mapIso ((Over.pullbackComp h g).app X))
    ((Over.forget _).mapIso ((Over.pullbackComp h g).app Y))
    (congrArg (fun z ↦ z.left) ((Over.pullbackComp h g).hom.naturality f)).symm

/-- A property of morphisms of schemes stable under base change holds for the base change along a
composite exactly when it holds for the iterated base change. -/
lemma overPullback_map_comp_iff :
    P ((Over.pullback (h ≫ g)).map f).left ↔
      P ((Over.pullback h).map ((Over.pullback g).map f)).left := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact MorphismProperty.arrow_mk_iso_iff P (overPullbackCompArrowIso g h f)

/-- A property of morphisms of schemes stable under base change, once it holds at a stage, holds at
every later stage. -/
lemma overPullback_map_comp (hf : P ((Over.pullback g).map f).left) :
    P ((Over.pullback (h ≫ g)).map f).left :=
  (overPullback_map_comp_iff P g h f).2 (MorphismProperty.overPullbackMap h _ hf)

end Comp

/-! ### Moving finitely many stages to a common stage -/

section CommonStage

variable {I : Type v} [Category.{w} I] [IsCofiltered I]

/-- Finitely many properties of the later stages over a fixed stage, each true at some stage and
inherited by later stages, hold together at one stage. -/
lemma common_stage_of_finite (i : I) {J : Type*} [Finite J] (P : Over i → J → Prop)
    (hP : ∀ {a b : Over i} (_ : a ⟶ b) (j : J), P b j → P a j)
    (h : ∀ j : J, ∃ a : Over i, P a j) :
    ∃ a : Over i, ∀ j : J, P a j := by
  classical
  have : Fintype J := Fintype.ofFinite J
  have aux (s : Finset J) : ∃ a : Over i, ∀ j ∈ s, P a j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Over.mk (𝟙 i), by simp⟩
    | @insert j s hj ih =>
        obtain ⟨a, ha⟩ := ih
        obtain ⟨b, hb⟩ := h j
        refine ⟨IsCofiltered.min a b, ?_⟩
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hP (IsCofiltered.minToRight a b) k hb
        · exact hP (IsCofiltered.minToLeft a b) k (ha k hk)
  obtain ⟨a, ha⟩ := aux Finset.univ
  exact ⟨a, fun j ↦ ha j (Finset.mem_univ j)⟩

/-- For a property of morphisms of schemes stable under base change and finitely many morphisms over
a fixed stage, each having the property at some later stage, there is one stage at which all have
it. -/
lemma common_stage_of_finite_prop (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (D : I ⥤ Scheme.{u}) (i : I) {J : Type*} [Finite J] (X Y : J → Over (D.obj i))
    (f : ∀ j, X j ⟶ Y j)
    (h : ∀ j, ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map (f j)).left) :
    ∃ (k : I) (g : k ⟶ i), ∀ j, P ((Over.pullback (D.map g)).map (f j)).left := by
  obtain ⟨a, ha⟩ := common_stage_of_finite i
    (fun a j ↦ P ((Over.pullback (D.map a.hom)).map (f j)).left)
    (by
      intro a b g j hg
      have hc := overPullback_map_comp P (D.map b.hom) (D.map g.left) (f j) hg
      rwa [← D.map_comp, g.w] at hc)
    (fun j ↦ by
      obtain ⟨k, g, hg⟩ := h j
      exact ⟨Over.mk g, hg⟩)
  exact ⟨a.left, a.hom, ha⟩

/-- A cofiltered essentially small category admits a directed cofinal reindexing of the opposite of
each of its over categories, in the scheme universe. -/
lemma exists_directed_cofinal_over [EssentiallySmall.{u} I] (i : I) :
    ∃ (α : Type u) (_ : PartialOrder α) (_ : IsDirected α (· ≤ ·)) (_ : Nonempty α)
      (e : α ⥤ (Over i)ᵒᵖ), e.Final := by
  let E := equivSmallModel.{u} (Over i)
  have : IsCofiltered (SmallModel.{u} (Over i)) := IsCofiltered.of_equivalence E
  obtain ⟨α, _, _, _, e, he⟩ := IsFiltered.exists_directed ((SmallModel.{u} (Over i))ᵒᵖ)
  exact ⟨α, inferInstance, inferInstance, inferInstance, e ⋙ E.inverse.op, inferInstance⟩

end CommonStage

/-! ### Reduction to affine charts -/

section Charts

/-- A morphism with quasi-compact source admits finitely many affine source charts, each mapping
into an affine chart of its target. -/
lemma exists_finite_affine_charts {X Y : Scheme.{u}} [CompactSpace X] (f : X ⟶ Y) :
    ∃ C : Scheme.OpenCover.{u, u} X, Finite C.I₀ ∧ (∀ j, IsAffine (C.X j)) ∧
      ∃ (V : C.I₀ → Scheme.{u}) (b : ∀ j, V j ⟶ Y) (p : ∀ j, C.X j ⟶ V j),
        (∀ j, IsAffine (V j)) ∧ (∀ j, IsOpenImmersion (b j)) ∧ ∀ j, p j ≫ b j = C.f j ≫ f := by
  classical
  let V := Y.affineCover
  let C := V.pullback₁ f
  let U := (Scheme.OpenCover.affineRefinement C).openCover
  let Ufin := Scheme.OpenCover.finiteSubcover U
  let k (j : Ufin.I₀) : U.I₀ := U.idx j.1
  let t (j : Ufin.I₀) : V.I₀ := (Scheme.OpenCover.fromAffineRefinement C).s₀ (k j)
  let p (j : Ufin.I₀) : Ufin.X j ⟶ V.X (t j) :=
    (Scheme.OpenCover.fromAffineRefinement C).h₀ (k j) ≫ V.pullbackHom f (t j)
  have (q : U.I₀) : IsAffine (U.X q) := by
    change IsAffine ((Scheme.OpenCover.affineRefinement C).openCover.X q)
    exact Scheme.isAffine_affineOpenCover _ _ q
  refine ⟨Ufin, inferInstance, ?_, fun j ↦ V.X (t j), fun j ↦ V.f (t j), p, ?_, ?_, ?_⟩
  · intro j
    change IsAffine (U.X (k j))
    infer_instance
  · intro j
    infer_instance
  · intro j
    exact V.map_prop (t j)
  · intro j
    change (((Scheme.OpenCover.fromAffineRefinement C).h₀ (k j) ≫
      V.pullbackHom f (t j)) ≫ V.f (t j)) = U.f (k j) ≫ f
    simp only [Category.assoc, Scheme.Cover.pullbackHom_map]
    rw [← Category.assoc, (Scheme.OpenCover.fromAffineRefinement C).w₀]

variable (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange] [IsZariskiLocalAtSource P]

omit [P.IsStableUnderBaseChange] in
/-- If a property local at the source holds for the base change of a morphism, it holds for the base
change of its restriction to a chart of the source mapping into a chart of the target. -/
lemma prop_overPullback_chart [P.HasOfPostcompProperty @IsOpenImmersion] {S T : Scheme.{u}}
    (g : T ⟶ S) (X Y U V : Over S) (f : X ⟶ Y) (a : U ⟶ X) (b : V ⟶ Y) (p : U ⟶ V)
    (hp : p ≫ b = a ≫ f) [IsOpenImmersion a.left] [IsOpenImmersion b.left]
    (hf : P ((Over.pullback g).map f).left) : P ((Over.pullback g).map p).left := by
  have hmap {A B : Over S} (q : A ⟶ B) [IsOpenImmersion q.left] :
      IsOpenImmersion ((Over.pullback g).map q).left :=
    MorphismProperty.overPullbackMap (P := @IsOpenImmersion) g q inferInstance
  have ha := hmap a
  have hcomp : P (((Over.pullback g).map p).left ≫ ((Over.pullback g).map b).left) := by
    rw [← Over.comp_left, ← Functor.map_comp, hp, Functor.map_comp, Over.comp_left]
    exact IsZariskiLocalAtSource.comp hf _
  exact MorphismProperty.HasOfPostcompProperty.of_postcomp ((Over.pullback g).map p).left
    ((Over.pullback g).map b).left (hmap b) hcomp

/-- An open cover of a scheme over `S` induces an open cover of its base change to `T`. -/
noncomputable def baseChangeMapOpenCover {S T : Scheme.{u}} (g : T ⟶ S) (X : Over S)
    {J : Type*} (U : J → Over S) (a : ∀ j, U j ⟶ X) [∀ j, IsOpenImmersion (a j).left]
    (hcover : ∀ x : X.left, ∃ j y, (a j).left y = x) : (pullback g X.hom).OpenCover :=
  Scheme.Cover.mkOfCovers J (fun j ↦ pullback g (U j).hom)
    (fun j ↦ baseChangeMap g (U j) X (a j))
    (by
      intro x
      obtain ⟨j, y, hy⟩ := hcover ((pullback.snd g X.hom) x)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
        (baseChangeMap_isPullback g (U j) X (a j)) x y hy.symm
      exact ⟨j, z, hz⟩)
    (by
      intro j
      have : IsOpenImmersion (a j).left := ‹∀ j, IsOpenImmersion (a j).left› j
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (baseChangeMap_isPullback g (U j) X (a j)).flip inferInstance)

/-- A property local at the source, stable under composition and true for identities, holds for the
base change of a morphism if it holds for the base change of each of its charts. -/
lemma prop_overPullback_map_of_charts [P.IsMultiplicative] {S T : Scheme.{u}}
    (g : T ⟶ S) (X Y : Over S) (f : X ⟶ Y) {J : Type*} (U V : J → Over S) (a : ∀ j, U j ⟶ X)
    (b : ∀ j, V j ⟶ Y) (p : ∀ j, U j ⟶ V j) (hp : ∀ j, p j ≫ b j = a j ≫ f)
    [∀ j, IsOpenImmersion (a j).left] [∀ j, IsOpenImmersion (b j).left]
    (hcover : ∀ x : X.left, ∃ j y, (a j).left y = x)
    (hchart : ∀ j, P ((Over.pullback g).map (p j)).left) :
    P ((Over.pullback g).map f).left := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  have hglobal : P (baseChangeMap g X Y f) := by
    apply IsZariskiLocalAtSource.of_openCover (𝒰 := baseChangeMapOpenCover g X U a hcover)
    intro j
    change P (baseChangeMap g (U j) X (a j) ≫ baseChangeMap g X Y f)
    have hbj : IsOpenImmersion (b j).left := ‹∀ j, IsOpenImmersion (b j).left› j
    have hob : IsOpenImmersion (baseChangeMap g (V j) Y (b j)) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (baseChangeMap_isPullback g (V j) Y (b j)).flip inferInstance
    have heq : baseChangeMap g (U j) X (a j) ≫ baseChangeMap g X Y f =
        baseChangeMap g (U j) (V j) (p j) ≫ baseChangeMap g (V j) Y (b j) := by
      rw [← baseChangeMap_comp, ← baseChangeMap_comp, hp j]
    rw [heq]
    exact MorphismProperty.comp_mem P _ _
      ((baseChangeMap_prop_iff P g (U j) (V j) (p j)).2 (hchart j))
        (IsZariskiLocalAtSource.of_isOpenImmersion _)
  exact (baseChangeMap_prop_iff P g X Y f).1 hglobal

/-- A property `P` of morphisms local at the source descends from the limit of a cofiltered inverse
system to a stage, for morphisms with quasi-compact source and with a property `Q` local at the
source, if it does so for morphisms of affine schemes. -/
lemma exists_prop_overPullback_of_affine [P.IsMultiplicative]
    [P.HasOfPostcompProperty @IsOpenImmersion] (Q : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtSource Q] [Q.HasOfPostcompProperty @IsOpenImmersion]
    {I : Type v} [Category.{w} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D) (i : I)
    (h : ∀ (X Y : Over (D.obj i)) (f : X ⟶ Y), IsAffine X.left → IsAffine Y.left → Q f.left →
      P ((Over.pullback (c.π.app i)).map f).left →
        ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map f).left)
    {X Y : Over (D.obj i)} [CompactSpace X.left] (f : X ⟶ Y) (hQ : Q f.left)
    (hf : P ((Over.pullback (c.π.app i)).map f).left) :
    ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map f).left := by
  obtain ⟨C, _, hC, V, b, p, hV, hb, hp⟩ := exists_finite_affine_charts f.left
  let UX (j : C.I₀) : Over (D.obj i) := Over.mk (C.f j ≫ X.hom)
  let VY (j : C.I₀) : Over (D.obj i) := Over.mk (b j ≫ Y.hom)
  let a (j : C.I₀) : UX j ⟶ X := Over.homMk (C.f j)
  let b' (j : C.I₀) : VY j ⟶ Y := Over.homMk (b j)
  let p' (j : C.I₀) : UX j ⟶ VY j := Over.homMk (p j) (by
    change p j ≫ b j ≫ Y.hom = C.f j ≫ X.hom
    rw [← Category.assoc, hp, Category.assoc, Over.w])
  have (j : C.I₀) : IsOpenImmersion (a j).left := C.map_prop j
  have (j : C.I₀) : IsOpenImmersion (b' j).left := hb j
  have hp' (j : C.I₀) : p' j ≫ b' j = a j ≫ f := by
    ext
    exact hp j
  have hQp (j : C.I₀) : Q (p' j).left :=
    MorphismProperty.HasOfPostcompProperty.of_postcomp (W' := @IsOpenImmersion) (p j) (b j) (hb j)
      (hp j ▸ IsZariskiLocalAtSource.comp hQ (C.f j))
  obtain ⟨k, g, hg⟩ := common_stage_of_finite_prop P D i UX VY p' fun j ↦
    h _ _ (p' j) (hC j) (hV j) (hQp j)
      (prop_overPullback_chart P _ X Y (UX j) (VY j) f (a j) (b' j) (p' j) (hp' j) hf)
  exact ⟨k, g, prop_overPullback_map_of_charts P (D.map g) X Y f UX VY a b' p' hp' C.exists_eq hg⟩

omit [IsZariskiLocalAtSource P] [P.IsStableUnderBaseChange] in
/-- A property local at the target holds for the base change of a morphism if it holds for the base
change of its restriction to each member of an open cover of the target. -/
private lemma prop_overPullback_of_cover [IsZariskiLocalAtTarget P] {S T : Scheme.{u}} (g : T ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) (U : Y.left.OpenCover) (XU : U.I₀ → Over S)
    (fU : ∀ k, XU k ⟶ Over.mk (U.f k ≫ Y.hom)) (vX : ∀ k, XU k ⟶ X)
    (hpb : ∀ k, IsPullback (vX k) (fU k) f (Over.homMk (U.f k)))
    (h : ∀ k, P ((Over.pullback g).map (fU k)).left) : P ((Over.pullback g).map f).left := by
  let vY (k) : Over.mk (U.f k ≫ Y.hom) ⟶ Y := Over.homMk (U.f k)
  let V : ((Over.pullback g).obj Y).left.OpenCover :=
    { I₀ := U.I₀
      X := fun k ↦ ((Over.pullback g).obj (Over.mk (U.f k ≫ Y.hom))).left
      f := fun k ↦ ((Over.pullback g).map (vY k)).left
      mem₀ := Precoverage.mem_coverings_of_isPullback U.f U.mem₀ (pullback.fst Y.hom g)
        (fun k ↦ ((Over.pullback g).map (vY k)).left)
        (fun k ↦ pullback.fst (U.f k ≫ Y.hom) g)
        (fun k ↦ (overPullback_map_isPullback g (vY k)).flip) }
  refine IsZariskiLocalAtTarget.of_openCover (P := P) V fun k ↦ ?_
  have hp : IsPullback ((Over.pullback g).map (vX k)).left ((Over.pullback g).map (fU k)).left
      ((Over.pullback g).map f).left ((Over.pullback g).map (vY k)).left :=
    (hpb k).map (Over.pullback g ⋙ Over.forget _)
  change P (pullback.snd ((Over.pullback g).map f).left ((Over.pullback g).map (vY k)).left)
  rw [← hp.isoPullback_inv_snd]
  exact (P.cancel_left_of_respectsIso _ _).2 (h k)

omit [IsZariskiLocalAtSource P] in
/-- A property `P` local at the target descends from the limit of a cofiltered inverse system to a
stage, for affine morphisms with quasi-compact target and with a property `Q` stable under base
change, if it does so for morphisms of affine schemes. -/
lemma exists_prop_overPullback_of_isAffineHom [IsZariskiLocalAtTarget P]
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    {I : Type v} [Category.{w} I] [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D) (i : I)
    (h : ∀ (X Y : Over (D.obj i)) (f : X ⟶ Y), IsAffine X.left → IsAffine Y.left → Q f.left →
      P ((Over.pullback (c.π.app i)).map f).left →
        ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map f).left)
    {X Y : Over (D.obj i)} [CompactSpace Y.left] (f : X ⟶ Y) [IsAffineHom f.left] (hQ : Q f.left)
    (hf : P ((Over.pullback (c.π.app i)).map f).left) :
    ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map f).left := by
  let U := Y.left.affineCover.finiteSubcover
  let XU (k : U.I₀) : Over (D.obj i) := Over.mk (pullback.fst f.left (U.f k) ≫ X.hom)
  let YU (k : U.I₀) : Over (D.obj i) := Over.mk (U.f k ≫ Y.hom)
  let fU (k : U.I₀) : XU k ⟶ YU k := Over.homMk (pullback.snd f.left (U.f k)) (by
    dsimp [XU, YU]
    rw [← Category.assoc, ← pullback.condition, Category.assoc, f.w])
  let vX (k : U.I₀) : XU k ⟶ X := Over.homMk (pullback.fst f.left (U.f k))
  have hU (k : U.I₀) : IsAffine (U.X k) := by
    dsimp [U, Scheme.OpenCover.finiteSubcover]
    infer_instance
  have hpb (k : U.I₀) : IsPullback (vX k) (fU k) f (Over.homMk (U.f k)) :=
    IsPullback.of_map_of_faithful (Over.forget _) (IsPullback.of_hasPullback f.left (U.f k))
  obtain ⟨k, g, hg⟩ := common_stage_of_finite_prop P D i XU YU fU fun k ↦
    have : IsAffineHom (pullback.snd f.left (U.f k)) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback f.left (U.f k)) ‹_›
    h _ _ (fU k) (isAffine_of_isAffineHom (pullback.snd f.left (U.f k))) (hU k)
      (Q.pullback_snd f.left (U.f k) hQ)
      (P.of_isPullback ((hpb k).map (Over.pullback (c.π.app i) ⋙ Over.forget _)) hf)
  exact ⟨k, g, prop_overPullback_of_cover P (D.map g) f U XU fU vX hpb hg⟩

end Charts

end AlgebraicGeometry
