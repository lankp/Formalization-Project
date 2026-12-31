/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit

/-!
# Affine morphisms descend to a finite stage

Let a scheme be the limit of a cofiltered diagram of quasi-compact and quasi-separated schemes with
affine transition morphisms. If a morphism between two such schemes over one stage becomes affine
after base change to the limit, then it is already affine after base change to some later stage.

## Main results

* `AlgebraicGeometry.exists_isAffineHom_of_isLimit` descends affineness of a morphism from the
  inverse limit to a finite stage.

## References

* [Stacks Project, Tag 01ZN](https://stacks.math.columbia.edu/tag/01ZN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local simp] AlgebraicGeometry.Scheme.Hom.resLE_comp_resLE

universe w v u

namespace AlgebraicGeometry

/-! ### Descending affineness -/

/-- If the inverse image in the limit of a quasi-compact open of one stage is affine, then its
inverse image at some later stage is already affine. -/
private lemma exists_isAffine_preimage {J : Type v} [Category.{w} J] [IsCofiltered J]
    [EssentiallySmall.{u} J] (E : J ⥤ Scheme.{u}) (d : Cone E) (hd : IsLimit d)
    [∀ {j k : J} (g : j ⟶ k), IsAffineHom (E.map g)]
    [∀ j, CompactSpace (E.obj j)] [∀ j, QuasiSeparatedSpace (E.obj j)]
    (j₀ : J) (U : (E.obj j₀).Opens) (hU : IsCompact (U : Set (E.obj j₀)))
    (hlim : IsAffineOpen (d.π.app j₀ ⁻¹ᵁ U)) :
    ∃ (j : J) (h : j ⟶ j₀), IsAffineOpen (E.map h ⁻¹ᵁ U) := by
  have : InitiallySmall.{u} (Over j₀) := initiallySmall_of_essentiallySmall _
  have (j : Over j₀) : CompactSpace ((EventualLimit.preimageDiagram E j₀ U).obj j) :=
    isCompact_iff_compactSpace.mp ((E.map j.hom).isCompact_preimage hU)
  have (j : Over j₀) : QuasiSeparatedSpace ((EventualLimit.preimageDiagram E j₀ U).obj j) :=
    (isQuasiSeparated_iff_quasiSeparatedSpace _ (E.map j.hom ⁻¹ᵁ U).2).mp
      (.of_quasiSeparatedSpace _)
  have : IsAffine (EventualLimit.preimageCone E d j₀ U).pt := hlim
  obtain ⟨j, hj⟩ := Scheme.exists_isAffine_of_isLimit_of_initiallySmall _ _
    (EventualLimit.isLimitPreimageCone E d hd j₀ U)
  exact ⟨j.left, j.hom, hj⟩

/-- For an affine base change, the base change of `f` is affine if and only if the inverse images of
the members of an affine open cover of the target of `f` are. -/
private lemma isAffineHom_baseChangeMap_iff {S T : Scheme.{u}} (g : T ⟶ S) [IsAffineHom g]
    {X Y : Over S} (f : X ⟶ Y) {J : Type*} (V : J → Y.left.Opens)
    (hV : ∀ j, IsAffineOpen (V j)) (hcover : ∀ y, ∃ j, y ∈ V j) :
    IsAffineHom (baseChangeMap g X Y f) ↔
      ∀ j, IsAffineOpen (pullback.snd g X.hom ⁻¹ᵁ f.left ⁻¹ᵁ V j) := by
  have heq (j : J) : pullback.snd g X.hom ⁻¹ᵁ f.left ⁻¹ᵁ V j =
      baseChangeMap g X Y f ⁻¹ᵁ pullback.snd g Y.hom ⁻¹ᵁ V j := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, baseChangeMap_snd]
  have : IsAffineHom (pullback.snd g Y.hom) :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback g Y.hom) ‹_›
  refine ⟨fun _ j ↦ heq j ▸ ((hV j).preimage _).preimage _, fun h ↦ ?_⟩
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun z ↦ ?_
  obtain ⟨j, hj⟩ := hcover (pullback.snd g Y.hom z)
  exact ⟨_, hj, (hV j).preimage _, heq j ▸ h j⟩

/-- If the inverse image of a quasi-compact open `W` in the base change to the limit is affine, so
is the one in the base change to some stage. -/
private lemma exists_isAffineOpen_snd_preimage {I : Type v} [Category.{w} I] [IsCofiltered I]
    [EssentiallySmall.{u} I] (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I) (X₀ : Over (D.obj i₀))
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left] (W : X₀.left.Opens)
    (hW : IsCompact (W : Set X₀.left))
    (h : IsAffineOpen (pullback.snd (c.π.app i₀) X₀.hom ⁻¹ᵁ W)) :
    ∃ A : Over i₀, IsAffineOpen (pullback.snd (D.map A.hom) X₀.hom ⁻¹ᵁ W) := by
  have : ∀ {A B : Over i₀} (g : A ⟶ B), IsAffineHom ((baseChangeDiagram D i₀ X₀).map g) :=
    fun g ↦ isAffineHom_baseChangeDiagram_map D i₀ X₀ g
  have := compactSpace_baseChangeDiagram_obj D i₀ X₀
  have := quasiSeparatedSpace_baseChangeDiagram_obj D i₀ X₀
  obtain ⟨A, _, hA⟩ := exists_isAffine_preimage (baseChangeDiagram D i₀ X₀)
    (baseChangeCone D c i₀ X₀) (baseChangeConeIsLimit D hc i₀ X₀) (Over.mk (𝟙 i₀))
    (pullback.snd (D.map (𝟙 i₀)) X₀.hom ⁻¹ᵁ W)
    ((pullback.snd (D.map (𝟙 i₀)) X₀.hom).isCompact_preimage hW) (by
      rw [← Scheme.Hom.comp_preimage, baseChangeCone_π_app]
      exact (congrArg (fun q ↦ IsAffineOpen (q ⁻¹ᵁ W)) (baseChangeTransition_snd _ _ _ _ _)).mpr h)
  rw [← Scheme.Hom.comp_preimage, baseChangeDiagram_map] at hA
  exact ⟨A, (congrArg (fun q ↦ IsAffineOpen (q ⁻¹ᵁ W)) (baseChangeTransition_snd _ _ _ _ _)).mp hA⟩

/-- If a morphism over one stage of a cofiltered inverse system becomes affine after base change to
the limit, it becomes affine at some later stage. -/
@[stacks 01ZN]
theorem exists_isAffineHom_of_isLimit
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u})
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    [IsAffineHom ((Over.pullback (c.π.app i₀)).map f₀).left] :
    ∃ (i : I) (hi : i ⟶ i₀),
      IsAffineHom ((Over.pullback (D.map hi)).map f₀).left := by
  have : ∀ {A B : Over i₀} (g : A ⟶ B), IsAffineHom ((baseChangeDiagram D i₀ X₀).map g) :=
    fun g ↦ isAffineHom_baseChangeDiagram_map D i₀ X₀ g
  have : QuasiCompact f₀.left := .of_comp f₀.left Y₀.hom
  have : IsAffineHom (c.π.app i₀) := EventualLimit.isAffineHom_π_app D c hc i₀
  have : MorphismProperty.RespectsIso (@IsAffineHom : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let C := Y₀.left.affineCover.finiteSubcover
  let V (j : C.I₀) : Y₀.left.Opens := (C.f j).opensRange
  have hV (j : C.I₀) : IsAffineOpen (V j) := isAffineOpen_opensRange (C.f j)
  have hcover (y : Y₀.left) : ∃ j, y ∈ V j := ⟨C.idx y, C.covers y⟩
  obtain ⟨A, hA⟩ := common_stage_of_finite i₀
    (fun a j ↦ IsAffineOpen (pullback.snd (D.map a.hom) X₀.hom ⁻¹ᵁ f₀.left ⁻¹ᵁ V j))
    (fun {a b} g j h ↦ by
      have := h.preimage ((baseChangeDiagram D i₀ X₀).map g)
      rwa [← Scheme.Hom.comp_preimage, baseChangeDiagram_map, baseChangeTransition_snd] at this)
    (fun j ↦ exists_isAffineOpen_snd_preimage D c hc i₀ X₀ _
      (f₀.left.isCompact_preimage (hV j).isCompact)
      ((isAffineHom_baseChangeMap_iff _ f₀ V hV hcover).1
        ((baseChangeMap_prop_iff @IsAffineHom _ X₀ Y₀ f₀).2 inferInstance) j))
  exact ⟨A.left, A.hom, (baseChangeMap_prop_iff @IsAffineHom _ X₀ Y₀ f₀).1
    ((isAffineHom_baseChangeMap_iff _ f₀ V hV hcover).2 hA)⟩

/-- Let `P` be a property of affine morphisms, local at the target, and `Q` a property stable under
base change. If `P` descends from the limit to a stage for morphisms of affine schemes with `Q`, it
does so for morphisms of quasi-compact quasi-separated schemes with `Q`. -/
theorem exists_prop_overPullback_of_le_isAffineHom (P Q : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P] [Q.IsStableUnderBaseChange]
    (hP : P ≤ @IsAffineHom)
    {I : Type v} [Category.{w} I] [IsCofiltered I] [EssentiallySmall.{u} I]
    (D : I ⥤ Scheme.{u}) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)]
    (c : Cone D) (hc : IsLimit c)
    (h : ∀ (i : I) (X Y : Over (D.obj i)) (f : X ⟶ Y), IsAffine X.left → IsAffine Y.left →
      Q f.left → P ((Over.pullback (c.π.app i)).map f).left →
        ∃ (k : I) (g : k ⟶ i), P ((Over.pullback (D.map g)).map f).left)
    (i₀ : I) (X₀ Y₀ : Over (D.obj i₀)) (f₀ : X₀ ⟶ Y₀)
    [CompactSpace (D.obj i₀)] [QuasiSeparatedSpace (D.obj i₀)]
    [CompactSpace X₀.left] [QuasiSeparatedSpace X₀.left]
    [CompactSpace Y₀.left] [QuasiSeparatedSpace Y₀.left]
    (hQ : Q f₀.left) (hf : P ((Over.pullback (c.π.app i₀)).map f₀).left) :
    ∃ (i : I) (g : i ⟶ i₀), P ((Over.pullback (D.map g)).map f₀).left := by
  have : IsAffineHom ((Over.pullback (c.π.app i₀)).map f₀).left := hP _ hf
  obtain ⟨i, g, _⟩ := exists_isAffineHom_of_isLimit D c hc i₀ X₀ Y₀ f₀
  have : CompactSpace ((Over.pullback (D.map g)).obj Y₀).left :=
    inferInstanceAs (CompactSpace ↥(pullback Y₀.hom (D.map g)))
  obtain ⟨k, e, hk⟩ := exists_prop_overPullback_of_isAffineHom P Q D c i (h i)
    ((Over.pullback (D.map g)).map f₀) (MorphismProperty.overPullbackMap (D.map g) f₀ hQ)
    ((overPullback_map_comp_iff P (D.map g) (c.π.app i) f₀).1 (by rwa [c.w g]))
  exact ⟨k, e ≫ g, by
    rw [D.map_comp]
    exact (overPullback_map_comp_iff P (D.map g) (D.map e) f₀).2 hk⟩

/-! ### Global sections of a cofiltered limit -/

/-- Global sections of the diagram of base changes of an affine scheme over a stage form a filtered
colimit, whose colimit is the sections of the base change to the limit. -/
lemma nonempty_isColimit_sections_baseChange {I : Type v} [Category.{w} I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) (i₀ : I)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] (X₀ : Over (D.obj i₀))
    [IsAffine X₀.left] :
    Nonempty (IsColimit (Scheme.Γ.mapCocone (baseChangeCone D c i₀ X₀).op)) := by
  have : ∀ {A B : Over i₀} (g : A ⟶ B), IsAffineHom ((baseChangeDiagram D i₀ X₀).map g) :=
    fun g ↦ isAffineHom_baseChangeDiagram_map D i₀ X₀ g
  have (A : Over i₀) : IsAffine ((baseChangeDiagram D i₀ X₀).obj A) :=
    isAffine_baseChangeDiagram_obj D i₀ X₀ A
  have : ∀ A : (Over i₀)ᵒᵖ, IsAffine ((baseChangeDiagram D i₀ X₀).op.obj A).unop :=
    fun A ↦ isAffine_baseChangeDiagram_obj D i₀ X₀ A.unop
  exact ⟨isColimitOfPreserves Scheme.Γ (baseChangeConeIsLimit D hc i₀ X₀).op⟩

/-- Global sections of the base changes of an affine scheme over a stage have those of the base
change to the limit as colimit, along any final functor. -/
lemma nonempty_isColimit_whisker_sections_baseChange {I : Type v} [Category.{w} I]
    [IsCofiltered I] (D : I ⥤ Scheme.{u}) (c : Cone D) (hc : IsLimit c) (i₀ : I)
    [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] (X : Over (D.obj i₀)) [IsAffine X.left]
    {α : Type*} [Category* α] (e : α ⥤ (Over i₀)ᵒᵖ) [e.Final] :
    Nonempty (IsColimit ((Scheme.Γ.mapCocone (baseChangeCone D c i₀ X).op).whisker e)) :=
  (nonempty_isColimit_sections_baseChange D c hc i₀ X).map
    (Functor.Final.isColimitWhiskerEquiv e _).symm

/-- The base change of a morphism locally of finite type, along a map making both base changes
affine, induces a ring map of finite type on global sections. -/
lemma finiteType_appTop_baseChangeMap {S T : Scheme.{u}} (g : T ⟶ S) {X Y : Over S}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    [IsAffine (pullback g X.hom)] [IsAffine (pullback g Y.hom)] :
    (baseChangeMap g X Y f).appTop.hom.FiniteType := by
  have : LocallyOfFiniteType (baseChangeMap g X Y f) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (baseChangeMap_isPullback g X Y f).flip inferInstance
  simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
    (baseChangeMap g X Y f).finiteType_appLE (isAffineOpen_top _) (isAffineOpen_top _) (by simp)

/-- For a morphism `f` of affine schemes over a stage, the global sections of the base changes of
`f` to two later stages form a pushout square. -/
lemma isPushout_sections_baseChangeDiagramMap {I : Type v} [Category.{w} I] (D : I ⥤ Scheme.{u})
    (i₀ : I) [∀ {i j : I} (g : i ⟶ j), IsAffineHom (D.map g)] {X Y : Over (D.obj i₀)}
    [IsAffine X.left] [IsAffine Y.left] (f : X ⟶ Y) {a b : (Over i₀)ᵒᵖ} (h : a ⟶ b) :
    IsPushout (Scheme.Γ.map ((baseChangeDiagram D i₀ Y).op.map h))
      ((baseChangeDiagramMap D i₀ f).app a.unop).appTop
      ((baseChangeDiagramMap D i₀ f).app b.unop).appTop
      (Scheme.Γ.map ((baseChangeDiagram D i₀ X).op.map h)) := by
  have (Z : Over (D.obj i₀)) [IsAffine Z.left] (a : (Over i₀)ᵒᵖ) :
      IsAffine ((baseChangeDiagram D i₀ Z).op.obj a).unop :=
    isAffine_baseChangeDiagram_obj D i₀ Z a.unop
  have (Z : Over (D.obj i₀)) [IsAffine Z.left] (a : (Over i₀)ᵒᵖ) :
      IsAffine ((baseChangeDiagram D i₀ Z).obj a.unop) :=
    isAffine_baseChangeDiagram_obj D i₀ Z a.unop
  exact isPushout_appTop_of_isPullback (baseChangeTransition_isPullback (D.map a.unop.hom)
    (D.map b.unop.hom) (D.map h.unop.left) (by rw [← D.map_comp, h.unop.w]) X Y f)

/-- Elements of a filtered colimit of rings come from a stage. -/
lemma ring_colimit_surjective {ι : Type v} [PartialOrder ι] [Nonempty ι]
    [IsDirected ι (· ≤ ·)] (F : ι ⥤ CommRingCat.{u})
    [PreservesColimit F (forget CommRingCat)] (c : Cocone F) (hc : IsColimit c) :
    ∀ r : c.pt, ∃ i, ∃ x : F.obj i, (c.ι.app i).hom x = r := fun r ↦
  Types.jointly_surjective _ (isColimitOfPreserves (forget CommRingCat) hc) r

/-- An element that vanishes in a filtered colimit of rings vanishes at a later stage. -/
lemma ring_colimit_eventually_zero {ι : Type v} [PartialOrder ι] [Nonempty ι]
    [IsDirected ι (· ≤ ·)] (F : ι ⥤ CommRingCat.{u})
    [PreservesColimit F (forget CommRingCat)] (c : Cocone F) (hc : IsColimit c) :
    ∀ i (x : F.obj i), (c.ι.app i).hom x = 0 →
      ∃ j, ∃ h : i ≤ j, (F.map (homOfLE h)).hom x = 0 := by
  intro i x hx
  have hc' := isColimitOfPreserves (forget CommRingCat) hc
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc' x 0).mp (by simpa using hx)
  refine ⟨j, leOfHom f, ?_⟩
  change (F.map f).hom x = (F.map f).hom 0 at hf
  have hfe : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
  simpa only [← hfe, map_zero] using hf

/-- In a pushout square of commutative rings, a finite generating set of the left algebra maps to a
generating set of the right one. -/
lemma adjoin_image_eq_top_of_isPushout {R A B X : CommRingCat.{u}} {f : R ⟶ A}
    {g : R ⟶ B} {a : A ⟶ X} {b : B ⟶ X} (H : IsPushout f g a b) (s : Finset A)
    (hs : letI := f.hom.toAlgebra; Algebra.adjoin R (s : Set A) = ⊤) :
    letI := b.hom.toAlgebra
    Algebra.adjoin B (a.hom '' (s : Set A)) = ⊤ := by
  classical
  let : Algebra R A := f.hom.toAlgebra
  let : Algebra R B := g.hom.toAlgebra
  let : Algebra R X := (a.hom.comp f.hom).toAlgebra
  let : Algebra B X := b.hom.toAlgebra
  have hcomm : a.hom.comp f.hom = b.hom.comp g.hom := congrArg (fun h : R ⟶ X ↦ h.hom) H.w
  let : IsScalarTower R B X := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (a.hom.comp f.hom) r = (b.hom.comp g.hom) r
    exact DFunLike.congr_fun hcomm r
  let C := Algebra.adjoin B (a.hom '' (s : Set A))
  have ha : Set.range a.hom ⊆ C := by
    rintro x ⟨y, rfl⟩
    have hy : y ∈ Algebra.adjoin R (s : Set A) := hs ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin ⟨y, hy, rfl⟩
    | algebraMap r =>
        change (a.hom.comp f.hom) r ∈ C
        rw [hcomm]
        exact C.algebraMap_mem (g.hom r)
    | add x y hx hy ihx ihy => simpa only [map_add, SetLike.mem_coe] using C.add_mem ihx ihy
    | mul x y hx hy ihx ihy => simpa only [map_mul, SetLike.mem_coe] using C.mul_mem ihx ihy
  have hb : Set.range b.hom ⊆ C := Set.range_subset_iff.2 C.algebraMap_mem
  have hle : Subring.closure (Set.range a.hom ∪ Set.range b.hom) ≤ C.toSubring :=
    Subring.closure_le.2 (Set.union_subset ha hb)
  rw [CommRingCat.closure_range_union_range_eq_top_of_isPushout H] at hle
  exact top_le_iff.mp hle

end AlgebraicGeometry
