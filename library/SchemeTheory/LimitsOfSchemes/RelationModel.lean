/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/RelationModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteTypeClosedInFinitePresentation.Basic

/-!
# Models of a relation of finite presentation over a stage of a limit

Let `S` be a cofiltered limit of quasi-compact quasi-separated schemes with affine transition
morphisms, and let `s, t : R ⟶ W` be morphisms between schemes of finite presentation over `S`. They
have a model over a stage, and properties of `s`, `t`, `(s, t)` and `W` hold for the model over a
later stage.

## Main definitions

* `AlgebraicGeometry.RelationModel`: a model of `(W, R, s, t)` over a stage.
* `AlgebraicGeometry.RelationModel.restrict`: its base change to a later stage.
* `AlgebraicGeometry.IsGroupoidRelation`: a reflexive, symmetric and transitive pair of morphisms.

## Main results

* `AlgebraicGeometry.RelationModel.exists_model`: a model exists.
* `AlgebraicGeometry.RelationModel.exists_etaleEquivalenceRelation`: a model with all the properties
  at once.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-! ### Groupoid witnesses -/

section Groupoid

variable {C : Type*} [Category* C] [HasPullbacks C]

/-- The pair of morphisms `s, t : R ⟶ W`, with source `s` and target `t`, is reflexive, symmetric
and transitive, with composition defined on `R ×_{t, W, s} R`. -/
def IsGroupoidRelation {R W : C} (s t : R ⟶ W) : Prop :=
  ∃ (refl : W ⟶ R) (symm : R ⟶ R) (comp : pullback t s ⟶ R),
    refl ≫ s = 𝟙 W ∧ refl ≫ t = 𝟙 W ∧ symm ≫ s = t ∧ symm ≫ t = s ∧
      comp ≫ s = pullback.fst t s ≫ s ∧ comp ≫ t = pullback.snd t s ≫ t

/-- A functor preserving `R ×_{t, W, s} R` sends `s` and `t` to a groupoid relation if morphisms are
given whose images satisfy the defining equations. -/
theorem IsGroupoidRelation.of_map_eq {D : Type*} [Category* D] [HasPullbacks D] (G : C ⥤ D)
    {R W : C} {s t : R ⟶ W} [PreservesLimit (cospan t s) G] (refl : W ⟶ R) (symm : R ⟶ R)
    (comp : pullback t s ⟶ R) (h₁ : G.map (refl ≫ s) = G.map (𝟙 W))
    (h₂ : G.map (refl ≫ t) = G.map (𝟙 W)) (h₃ : G.map (symm ≫ s) = G.map t)
    (h₄ : G.map (symm ≫ t) = G.map s) (h₅ : G.map (comp ≫ s) = G.map (pullback.fst t s ≫ s))
    (h₆ : G.map (comp ≫ t) = G.map (pullback.snd t s ≫ t)) :
    IsGroupoidRelation (G.map s) (G.map t) := by
  refine ⟨G.map refl, G.map symm, (PreservesPullback.iso G t s).inv ≫ G.map comp, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [← G.map_comp, h₁, G.map_id]
  · rw [← G.map_comp, h₂, G.map_id]
  · rw [← G.map_comp, h₃]
  · rw [← G.map_comp, h₄]
  · rw [Category.assoc, ← G.map_comp, h₅, G.map_comp, PreservesPullback.iso_inv_fst_assoc]
  · rw [Category.assoc, ← G.map_comp, h₆, G.map_comp, PreservesPullback.iso_inv_snd_assoc]

/-- A functor preserving the fibre product `R ×_{t, W, s} R` preserves groupoid relations. -/
theorem IsGroupoidRelation.map {D : Type*} [Category* D] [HasPullbacks D] (G : C ⥤ D)
    {R W : C} {s t : R ⟶ W} [PreservesLimit (cospan t s) G] (h : IsGroupoidRelation s t) :
    IsGroupoidRelation (G.map s) (G.map t) := by
  obtain ⟨refl, symm, comp, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  exact IsGroupoidRelation.of_map_eq G refl symm comp (by rw [h₁]) (by rw [h₂]) (by rw [h₃])
    (by rw [h₄]) (by rw [h₅]) (by rw [h₆])

/-- An equivalence relation in a category is a groupoid relation. -/
theorem IsGroupoidRelation.of_isEquivalenceRelation {R W : C} {s t : R ⟶ W}
    (h : IsEquivalenceRelation s t) : IsGroupoidRelation s t := by
  obtain ⟨e⟩ := h.nonempty_equivalenceRelation
  refine ⟨e.r, e.s, e.isLimit.lift (pullback.cone t s) ≫ e.t, e.reflexivity₁, e.reflexivity₂,
    e.symmetry₁, e.symmetry₂, ?_, ?_⟩
  · rw [Category.assoc, e.transitivity₁, ← Category.assoc,
      e.isLimit.fac (pullback.cone t s) WalkingCospan.left]
    rfl
  · rw [Category.assoc, e.transitivity₂, ← Category.assoc,
      e.isLimit.fac (pullback.cone t s) WalkingCospan.right]
    rfl

/-- A fully faithful functor preserving the fibre product `R ×_{t, W, s} R` reflects groupoid
relations. -/
theorem IsGroupoidRelation.of_map {D : Type*} [Category* D] [HasPullbacks D] {G : C ⥤ D}
    (hG : G.FullyFaithful) {R W : C} {s t : R ⟶ W} [PreservesLimit (cospan t s) G]
    (h : IsGroupoidRelation (G.map s) (G.map t)) : IsGroupoidRelation s t := by
  obtain ⟨refl, symm, comp, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  refine ⟨hG.preimage refl, hG.preimage symm,
    hG.preimage ((PreservesPullback.iso G t s).hom ≫ comp), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply hG.map_injective
  · rw [G.map_comp, hG.map_preimage, h₁, G.map_id]
  · rw [G.map_comp, hG.map_preimage, h₂, G.map_id]
  · rw [G.map_comp, hG.map_preimage, h₃]
  · rw [G.map_comp, hG.map_preimage, h₄]
  · rw [G.map_comp, G.map_comp, hG.map_preimage, Category.assoc, h₅,
      PreservesPullback.iso_hom_fst_assoc]
  · rw [G.map_comp, G.map_comp, hG.map_preimage, Category.assoc, h₆,
      PreservesPullback.iso_hom_snd_assoc]

end Groupoid

/-! ### Base change of morphisms of schemes over a base -/

section BaseChange

variable {S T : Scheme.{u}}

/-- A morphism between two schemes of finite presentation over `S` is locally of finite
presentation. -/
@[sga "3 VIB 10.8" "special case", sga "3 X 3.5" "special case"]
theorem locallyOfFinitePresentation_left_of_finitePresentation {X Y : Over S} (f : X ⟶ Y)
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom) :
    LocallyOfFinitePresentation f.left := by
  have : LocallyOfFinitePresentation X.hom := hX.1
  have : LocallyOfFinitePresentation Y.hom := hY.1
  have : LocallyOfFinitePresentation (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
  exact locallyOfFinitePresentation_of_comp f.left Y.hom

/-- The binary product of two schemes of finite presentation over `S` is of finite presentation over
`S`. -/
theorem finitePresentation_prod_hom {X Y : Over S} (hX : FinitePresentation X.hom)
    (hY : FinitePresentation Y.hom) : FinitePresentation (X ⨯ Y).hom := by
  have h : (Over.prodLeftIsoPullback X Y).hom ≫ pullback.snd X.hom Y.hom ≫ Y.hom =
      (X ⨯ Y).hom := by
    rw [Over.prodLeftIsoPullback_hom_snd_assoc, Over.w]
  rw [← h]
  have h₁ : FinitePresentation (pullback.snd X.hom Y.hom) :=
    FinitePresentation.of_isPullback (IsPullback.of_hasPullback X.hom Y.hom) hX
  have h₂ := FinitePresentation.comp h₁ hY
  have := h₂.1; have := h₂.2.1; have := h₂.2.2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Two morphisms over a base whose base changes along `p` agree have equal base changes along every
`q ≫ p`. -/
lemma overPullback_map_eq_comp {T T' T'' : Scheme.{u}} (p : T' ⟶ T) (q : T'' ⟶ T')
    {X Y : Over T} {f g : X ⟶ Y} (h : (Over.pullback p).map f = (Over.pullback p).map g) :
    (Over.pullback (q ≫ p)).map f = (Over.pullback (q ≫ p)).map g := by
  rw [← cancel_mono ((Over.pullbackComp q p).hom.app Y), (Over.pullbackComp q p).hom.naturality,
    (Over.pullbackComp q p).hom.naturality, Functor.comp_map, Functor.comp_map, h]

/-- The fibre product of two schemes of finite presentation over a third, all of finite presentation
over a base, is of finite presentation over the base. -/
lemma finitePresentation_pullback_hom {T : Scheme.{u}} {X Y Z : Over T} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom)
    (hZ : FinitePresentation Z.hom) : FinitePresentation (pullback f g).hom := by
  have : QuasiSeparated Z.hom := hZ.2.2
  have : LocallyOfFinitePresentation Z.hom := hZ.1
  have hg : FinitePresentation g.left :=
    finitePresentation_of_comp g.left Z.hom (by rw [Over.w g]; exact hY)
  have hpb : IsPullback (pullback.fst f g).left (pullback.snd f g).left f.left g.left :=
    (IsPullback.of_hasPullback f g).map (Over.forget T)
  have hfst : FinitePresentation (pullback.fst f g).left :=
    FinitePresentation.of_isPullback hpb.flip hg
  rw [← Over.w (pullback.fst f g)]
  exact FinitePresentation.comp hfst hX

/-- A property of morphisms of schemes invariant under isomorphism holds for a morphism over a base
if and only if it holds for an isomorphic morphism. -/
lemma prop_left_iff_of_comm (P : MorphismProperty Scheme.{u}) [P.RespectsIso] {T : Scheme.{u}}
    {X Y X' Y' : Over T} (f : X ⟶ Y) (f' : X' ⟶ Y') (eX : X ≅ X') (eY : Y ≅ Y')
    (h : f ≫ eY.hom = eX.hom ≫ f') : P f.left ↔ P f'.left :=
  MorphismProperty.arrow_mk_iso_iff P (Arrow.isoMk ((Over.forget T).mapIso eX)
    ((Over.forget T).mapIso eY) (by
      simpa only [Functor.mapIso_hom, Over.forget_map, Arrow.mk_hom, Over.comp_left] using
        (congrArg CommaMorphism.left h).symm))

/-- For a functor preserving binary products, a property of morphisms of schemes invariant under
isomorphism holds for the pairing of the images of two morphisms if and only if it holds for the
image of their pairing. -/
lemma prop_prodLift_map_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {C : Type*} [Category* C] [HasBinaryProducts C] {T' : Scheme.{u}} (G : C ⥤ Over T')
    [PreservesLimitsOfShape (Discrete WalkingPair) G] {X Y : C} (f g : X ⟶ Y) :
    P (prod.lift (G.map f) (G.map g)).left ↔ P (G.map (prod.lift f g)).left := by
  have h : prod.lift (G.map f) (G.map g) = G.map (prod.lift f g) ≫ prodComparison G Y Y := by
    ext <;> simp [← G.map_comp]
  rw [h, Over.comp_left]
  have : IsIso (prodComparison G Y Y).left := (Over.forget _).map_isIso _
  exact MorphismProperty.cancel_right_of_respectsIso P _ _

/-- A property stable under base change holds for the base change of the structure morphism of `X`
as a morphism to the terminal object, if it holds for the structure morphism of an object isomorphic
to the base change of `X`. -/
private lemma prop_map_homMk_of_iso (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {T T' : Scheme.{u}} (p : T' ⟶ T) {X : Over T} {X' : Over T'}
    (e : X' ≅ (Over.pullback p).obj X) (h : P X'.hom) :
    P ((Over.pullback p).map (Over.homMk X.hom (Category.comp_id _) : X ⟶ Over.mk (𝟙 T))).left :=
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  (overPullback_map_terminal_iff P p X).2 (prop_of_overIso P e h)

/-- A property stable under base change holds for the base change of `X` if it holds for the base
change of its structure morphism as a morphism to the terminal object. -/
private lemma prop_of_map_homMk (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {T T' : Scheme.{u}} (p : T' ⟶ T) {X : Over T}
    (h : P ((Over.pullback p).map
      (Over.homMk X.hom (Category.comp_id _) : X ⟶ Over.mk (𝟙 T))).left) :
    P ((Over.pullback p).obj X).hom :=
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  (overPullback_map_terminal_iff P p X).1 h

end BaseChange

/-! ### Models of a relation over a stage -/

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {D : I ⥤ Scheme.{u}} {c : Cone D}
  [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)]

variable (c) in
/-- A model of a relation `s, t : R ⟶ W` over the limit at a stage of the system: schemes of finite
presentation over the stage, two morphisms between them, and the identification of the base change
of this data to the limit with `(W, R, s, t)`. -/
structure RelationModel {W R : Over c.pt} (s t : R ⟶ W) where
  /-- The stage the model is defined over. -/
  stage : I
  /-- The model of `W`. -/
  W₀ : Over (D.obj stage)
  /-- The model of `R`. -/
  R₀ : Over (D.obj stage)
  /-- The model of `s`. -/
  s₀ : R₀ ⟶ W₀
  /-- The model of `t`. -/
  t₀ : R₀ ⟶ W₀
  /-- The model of `W` is of finite presentation over the stage. -/
  finitePresentation_W₀ : FinitePresentation W₀.hom
  /-- The model of `R` is of finite presentation over the stage. -/
  finitePresentation_R₀ : FinitePresentation R₀.hom
  /-- The base change of the model of `W` is `W`. -/
  eW : (Over.pullback (c.π.app stage)).obj W₀ ≅ W
  /-- The base change of the model of `R` is `R`. -/
  eR : (Over.pullback (c.π.app stage)).obj R₀ ≅ R
  /-- The base change of the model of `s` is `s`. -/
  hs : (Over.pullback (c.π.app stage)).map s₀ ≫ eW.hom = eR.hom ≫ s
  /-- The base change of the model of `t` is `t`. -/
  ht : (Over.pullback (c.π.app stage)).map t₀ ≫ eW.hom = eR.hom ≫ t

namespace RelationModel

variable {W R : Over c.pt} {s t : R ⟶ W} (M : RelationModel c s t)

/-- The model over a later stage obtained by base change along a transition morphism. -/
abbrev restrict {k : I} (a : k ⟶ M.stage) : RelationModel c s t where
  stage := k
  W₀ := (Over.pullback (D.map a)).obj M.W₀
  R₀ := (Over.pullback (D.map a)).obj M.R₀
  s₀ := (Over.pullback (D.map a)).map M.s₀
  t₀ := (Over.pullback (D.map a)).map M.t₀
  finitePresentation_W₀ := finitePresentation_overPullbackObj _ _ M.finitePresentation_W₀
  finitePresentation_R₀ := finitePresentation_overPullbackObj _ _ M.finitePresentation_R₀
  eW := overPullbackCompIso (D.map a) (c.π.app k) (c.π.app M.stage) (c.w a) M.W₀ ≪≫ M.eW
  eR := overPullbackCompIso (D.map a) (c.π.app k) (c.π.app M.stage) (c.w a) M.R₀ ≪≫ M.eR
  hs := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
      ← overPullbackCompIso_naturality, Category.assoc, M.hs, Category.assoc]
  ht := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc,
      ← overPullbackCompIso_naturality, Category.assoc, M.ht, Category.assoc]

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- The base change of the model of `s` is `s`, conjugated by the identifications. -/
lemma map_s₀ : (Over.pullback (c.π.app M.stage)).map M.s₀ = M.eR.hom ≫ s ≫ M.eW.inv := by
  rw [← reassoc_of% M.hs, Iso.hom_inv_id, Category.comp_id]

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- The base change of the model of `t` is `t`, conjugated by the identifications. -/
lemma map_t₀ : (Over.pullback (c.π.app M.stage)).map M.t₀ = M.eR.hom ≫ t ≫ M.eW.inv := by
  rw [← reassoc_of% M.ht, Iso.hom_inv_id, Category.comp_id]

/-- The model of `W` is quasi-compact. -/
instance compactSpace_W₀ : CompactSpace M.W₀.left :=
  have : QuasiCompact M.W₀.hom := M.finitePresentation_W₀.2.1
  QuasiCompact.compactSpace_of_compactSpace M.W₀.hom

/-- The model of `R` is quasi-compact. -/
instance compactSpace_R₀ : CompactSpace M.R₀.left :=
  have : QuasiCompact M.R₀.hom := M.finitePresentation_R₀.2.1
  QuasiCompact.compactSpace_of_compactSpace M.R₀.hom

/-- The model of `W` is quasi-separated. -/
instance quasiSeparatedSpace_W₀ : QuasiSeparatedSpace M.W₀.left :=
  have : QuasiSeparated M.W₀.hom := M.finitePresentation_W₀.2.2
  quasiSeparatedSpace_of_quasiSeparated M.W₀.hom

/-- The model of `R` is quasi-separated. -/
instance quasiSeparatedSpace_R₀ : QuasiSeparatedSpace M.R₀.left :=
  have : QuasiSeparated M.R₀.hom := M.finitePresentation_R₀.2.2
  quasiSeparatedSpace_of_quasiSeparated M.R₀.hom

/-- The model of `s` is locally of finite presentation. -/
instance locallyOfFinitePresentation_s₀ : LocallyOfFinitePresentation M.s₀.left :=
  locallyOfFinitePresentation_left_of_finitePresentation _ M.finitePresentation_R₀
    M.finitePresentation_W₀

/-- The model of `t` is locally of finite presentation. -/
instance locallyOfFinitePresentation_t₀ : LocallyOfFinitePresentation M.t₀.left :=
  locallyOfFinitePresentation_left_of_finitePresentation _ M.finitePresentation_R₀
    M.finitePresentation_W₀

/-! ### Existence of a model -/

/-- A morphism between two schemes over the limit with models of finite presentation over a stage
comes from a morphism over a later stage. -/
theorem exists_hom_model (hc : IsLimit c) {j : I} (X Y : Over (D.obj j))
    (hX : FinitePresentation X.hom) (hY : FinitePresentation Y.hom) {X' Y' : Over c.pt}
    (eX : (Over.pullback (c.π.app j)).obj X ≅ X') (eY : (Over.pullback (c.π.app j)).obj Y ≅ Y')
    (f : X' ⟶ Y') :
    ∃ (k : I) (a : k ⟶ j) (g : (Over.pullback (D.map a)).obj X ⟶ (Over.pullback (D.map a)).obj Y),
      (Over.pullback (c.π.app k)).map g ≫
          (overPullbackCompIso (D.map a) (c.π.app k) (c.π.app j) (c.w a) Y ≪≫ eY).hom =
        (overPullbackCompIso (D.map a) (c.π.app k) (c.π.app j) (c.w a) X ≪≫ eX).hom ≫ f := by
  obtain ⟨k, a, g, α, β, hα, hβ, hg⟩ :=
    exists_morphism_after_baseChange D c hc j X Y hX hY (eX.hom ≫ f ≫ eY.inv)
  rw [iso_eq_overPullbackCompIso _ _ _ (c.w a) X α hα,
    iso_eq_overPullbackCompIso _ _ _ (c.w a) Y β hβ] at hg
  refine ⟨k, a, g, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, ← reassoc_of% hg]
  simp

private lemma exists_objects_model (hc : IsLimit c) (hW : FinitePresentation W.hom)
    (hR : FinitePresentation R.hom) :
    ∃ (k : I) (W₂ R₂ : Over (D.obj k)), FinitePresentation W₂.hom ∧ FinitePresentation R₂.hom ∧
      Nonempty ((Over.pullback (c.π.app k)).obj W₂ ≅ W) ∧
      Nonempty ((Over.pullback (c.π.app k)).obj R₂ ≅ R) := by
  obtain ⟨i₁, W₁, hW₁, ⟨eW₁⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc W hW
  obtain ⟨i₂, R₁, hR₁, ⟨eR₁⟩⟩ :=
    LimitFPObjectDescent.exists_model_of_finitePresentation D c hc R hR
  let a₁ := IsCofiltered.minToLeft i₁ i₂
  let a₂ := IsCofiltered.minToRight i₁ i₂
  exact ⟨IsCofiltered.min i₁ i₂, (Over.pullback (D.map a₁)).obj W₁,
    (Over.pullback (D.map a₂)).obj R₁, finitePresentation_overPullbackObj _ _ hW₁,
    finitePresentation_overPullbackObj _ _ hR₁,
    ⟨overPullbackCompIso (D.map a₁) _ (c.π.app i₁) (c.w a₁) W₁ ≪≫ eW₁.symm⟩,
    ⟨overPullbackCompIso (D.map a₂) _ (c.π.app i₂) (c.w a₂) R₁ ≪≫ eR₁.symm⟩⟩

/-- A relation of finite presentation over the limit has a model over a stage. -/
theorem exists_model (hc : IsLimit c) (hW : FinitePresentation W.hom)
    (hR : FinitePresentation R.hom) : Nonempty (RelationModel c s t) := by
  obtain ⟨k, W₂, R₂, hW₂, hR₂, ⟨eW₂⟩, ⟨eR₂⟩⟩ := exists_objects_model hc hW hR
  obtain ⟨k₁, b₁, s₁, hs₁⟩ := exists_hom_model hc R₂ W₂ hR₂ hW₂ eR₂ eW₂ s
  let W₃ := (Over.pullback (D.map b₁)).obj W₂
  let R₃ := (Over.pullback (D.map b₁)).obj R₂
  have hW₃ : FinitePresentation W₃.hom := finitePresentation_overPullbackObj _ _ hW₂
  have hR₃ : FinitePresentation R₃.hom := finitePresentation_overPullbackObj _ _ hR₂
  let eW₃ := overPullbackCompIso (D.map b₁) (c.π.app k₁) (c.π.app k) (c.w b₁) W₂ ≪≫ eW₂
  let eR₃ := overPullbackCompIso (D.map b₁) (c.π.app k₁) (c.π.app k) (c.w b₁) R₂ ≪≫ eR₂
  obtain ⟨k₂, b₂, t₂, ht₂⟩ := exists_hom_model hc R₃ W₃ hR₃ hW₃ eR₃ eW₃ t
  let M₁ : RelationModel c s t :=
    { stage := k₂
      W₀ := (Over.pullback (D.map b₂)).obj W₃
      R₀ := (Over.pullback (D.map b₂)).obj R₃
      s₀ := (Over.pullback (D.map b₂)).map s₁
      t₀ := t₂
      finitePresentation_W₀ := finitePresentation_overPullbackObj _ _ hW₃
      finitePresentation_R₀ := finitePresentation_overPullbackObj _ _ hR₃
      eW := overPullbackCompIso (D.map b₂) (c.π.app k₂) (c.π.app k₁) (c.w b₂) W₃ ≪≫ eW₃
      eR := overPullbackCompIso (D.map b₂) (c.π.app k₂) (c.π.app k₁) (c.w b₂) R₃ ≪≫ eR₃
      hs := by
        simp only [eW₃, eR₃, Iso.trans_hom, Category.assoc] at hs₁ ⊢
        rw [← reassoc_of% (overPullbackCompIso_naturality (D.map b₂) (c.π.app k₂)
          (c.π.app k₁) (c.w b₂) s₁), hs₁]
      ht := ht₂ }
  exact ⟨M₁⟩

/-! ### Étaleness -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- If the model of `s` is étale, so is its restriction to a later stage. -/
lemma etale_restrict_s₀ {k : I} (a : k ⟶ M.stage) (h : Etale M.s₀.left) :
    Etale (M.restrict a).s₀.left :=
  MorphismProperty.overPullbackMap (P := @Etale) _ _ h

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- If the model of `t` is étale, so is its restriction to a later stage. -/
lemma etale_restrict_t₀ {k : I} (a : k ⟶ M.stage) (h : Etale M.t₀.left) :
    Etale (M.restrict a).t₀.left :=
  MorphismProperty.overPullbackMap (P := @Etale) _ _ h

/-- If `g` is étale and the base change of `f` is `g` up to the identifications, then `f` is étale
over a later stage. -/
private theorem exists_restrict_etale (hc : IsLimit c) (f : M.R₀ ⟶ M.W₀) (g : R ⟶ W)
    [Etale g.left] [LocallyOfFinitePresentation f.left]
    (h : (Over.pullback (c.π.app M.stage)).map f = M.eR.hom ≫ g ≫ M.eW.inv) :
    ∃ (k : I) (a : k ⟶ M.stage), Etale ((Over.pullback (D.map a)).map f).left := by
  have : Etale ((Over.pullback (c.π.app M.stage)).map f).left := by
    have : IsIso M.eR.hom.left := (Over.forget _).map_isIso M.eR.hom
    have : IsIso M.eW.inv.left := (Over.forget _).map_isIso M.eW.inv
    rw [h, Over.comp_left, Over.comp_left]
    infer_instance
  obtain ⟨i, hi⟩ := exists_etale_pullback_of_isLimit D c hc M.stage M.R₀ M.W₀ f
  exact ⟨i.left, i.hom, hi⟩

/-- If `s` is étale, the model of `s` is étale over a later stage. -/
theorem exists_restrict_etale_s₀ (hc : IsLimit c) [Etale s.left] :
    ∃ (k : I) (a : k ⟶ M.stage), Etale (M.restrict a).s₀.left :=
  exists_restrict_etale M hc M.s₀ s M.map_s₀

/-- If `t` is étale, the model of `t` is étale over a later stage. -/
theorem exists_restrict_etale_t₀ (hc : IsLimit c) [Etale t.left] :
    ∃ (k : I) (a : k ⟶ M.stage), Etale (M.restrict a).t₀.left :=
  exists_restrict_etale M hc M.t₀ t M.map_t₀

/-! ### Restriction of identifications, and eventual equality -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- A morphism over a stage compatible with the identifications over the limit stays so after
restriction to a later stage. -/
lemma isModel_restrict {j k : I} (a : k ⟶ j) {X Y : Over (D.obj j)} {X' Y' : Over c.pt}
    (eX : (Over.pullback (c.π.app j)).obj X ≅ X') (eY : (Over.pullback (c.π.app j)).obj Y ≅ Y')
    {g : X ⟶ Y} {f : X' ⟶ Y'} (h : (Over.pullback (c.π.app j)).map g ≫ eY.hom = eX.hom ≫ f) :
    (Over.pullback (c.π.app k)).map ((Over.pullback (D.map a)).map g) ≫
        (overPullbackCompIso (D.map a) (c.π.app k) (c.π.app j) (c.w a) Y ≪≫ eY).hom =
      (overPullbackCompIso (D.map a) (c.π.app k) (c.π.app j) (c.w a) X ≪≫ eX).hom ≫ f := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ← overPullbackCompIso_naturality,
    Category.assoc, h, Category.assoc]

variable (I) in
/-- A property of the morphisms into an object `j` of a category holds eventually if it holds for
every morphism that factors through some fixed one. -/
def EventuallyBelow (j : I) (P : ∀ ⦃k : I⦄, (k ⟶ j) → Prop) : Prop :=
  ∃ (k : I) (a : k ⟶ j), ∀ ⦃k' : I⦄ (b : k' ⟶ k), P (b ≫ a)

omit [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)] [∀ i, CompactSpace (D.obj i)]
  [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- Two properties that hold eventually hold eventually together. -/
lemma EventuallyBelow.and {j : I} {P Q : ∀ ⦃k : I⦄, (k ⟶ j) → Prop}
    (hP : EventuallyBelow I j P) (hQ : EventuallyBelow I j Q) :
    EventuallyBelow I j fun _ a ↦ P a ∧ Q a := by
  obtain ⟨k₁, a₁, h₁⟩ := hP
  obtain ⟨k₂, a₂, h₂⟩ := hQ
  obtain ⟨k, b₁, b₂, hb⟩ := IsCofiltered.cospan a₁ a₂
  refine ⟨k, b₁ ≫ a₁, fun k' b ↦ ⟨?_, ?_⟩⟩
  · simpa only [Category.assoc] using h₁ (b ≫ b₁)
  · rw [hb]
    simpa only [Category.assoc] using h₂ (b ≫ b₂)

omit [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- Two morphisms of schemes of finite presentation over a stage which agree after base change to
the limit agree after base change along every sufficiently late transition morphism. -/
lemma eventuallyBelow_map_eq [∀ i, CompactSpace (D.obj i)]
    (hc : IsLimit c) {j : I} {X Y : Over (D.obj j)} (hX : FinitePresentation X.hom)
    (hY : FinitePresentation Y.hom) {f g : X ⟶ Y}
    (h : (Over.pullback (c.π.app j)).map f = (Over.pullback (c.π.app j)).map g) :
    EventuallyBelow I j fun _ a ↦
      (Over.pullback (D.map a)).map f = (Over.pullback (D.map a)).map g := by
  obtain ⟨k, a, ha⟩ := eventually_eq_of_baseChange_eq D c hc j X Y hX hY f g h
  refine ⟨k, a, fun k' b ↦ ?_⟩
  dsimp only
  rw [D.map_comp]
  exact overPullback_map_eq_comp _ _ ha

/-! ### Transferring properties of morphisms along identifications -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- The base change of the pairing `(s₀, t₀)` of the model is the pairing `(s, t)`, up to the
identifications. -/
lemma map_prodLift_comm :
    (Over.pullback (c.π.app M.stage)).map (prod.lift M.s₀ M.t₀) ≫
        (PreservesLimitPair.iso (Over.pullback (c.π.app M.stage)) M.W₀ M.W₀ ≪≫
          prod.mapIso M.eW M.eW).hom =
      M.eR.hom ≫ prod.lift s t := by
  ext
  · simp [← Functor.map_comp_assoc, M.hs]
  · simp [← Functor.map_comp_assoc, M.ht]

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- A property of morphisms of schemes invariant under isomorphism holds for the base change of
`(s₀, t₀)` to the limit if and only if it holds for `(s, t)`. -/
lemma prop_map_prodLift_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso] :
    P ((Over.pullback (c.π.app M.stage)).map (prod.lift M.s₀ M.t₀)).left ↔
      P (prod.lift s t).left :=
  prop_left_iff_of_comm P _ _ M.eR _ M.map_prodLift_comm

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- A property of morphisms of schemes stable under base change that holds for `(s₀, t₀)` holds for
the pairing of every restriction of the model. -/
lemma prop_prodLift_restrict (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P (prod.lift M.s₀ M.t₀).left) {k : I} (a : k ⟶ M.stage) :
    P (prod.lift (M.restrict a).s₀ (M.restrict a).t₀).left := by
  have : P.RespectsIso := MorphismProperty.IsStableUnderBaseChange.respectsIso
  exact (prop_prodLift_map_iff P (Over.pullback (D.map a)) M.s₀ M.t₀).2
    (MorphismProperty.overPullbackMap _ _ h)

/-! ### Monomorphisms and closed immersions -/

/-- The pairing `(s₀, t₀)` of the model is locally of finite type. -/
instance locallyOfFiniteType_prodLift :
    LocallyOfFiniteType (prod.lift M.s₀ M.t₀).left := by
  have := locallyOfFinitePresentation_left_of_finitePresentation (prod.lift M.s₀ M.t₀)
    M.finitePresentation_R₀ (finitePresentation_prod_hom M.finitePresentation_W₀
      M.finitePresentation_W₀)
  infer_instance

/-- The product of the model of `W` with itself is quasi-compact. -/
instance compactSpace_prod : CompactSpace (M.W₀ ⨯ M.W₀).left :=
  have : QuasiCompact (M.W₀ ⨯ M.W₀).hom :=
    (finitePresentation_prod_hom M.finitePresentation_W₀ M.finitePresentation_W₀).2.1
  QuasiCompact.compactSpace_of_compactSpace (M.W₀ ⨯ M.W₀).hom

/-- The product of the model of `W` with itself is quasi-separated. -/
instance quasiSeparatedSpace_prod : QuasiSeparatedSpace (M.W₀ ⨯ M.W₀).left :=
  have : QuasiSeparated (M.W₀ ⨯ M.W₀).hom :=
    (finitePresentation_prod_hom M.finitePresentation_W₀ M.finitePresentation_W₀).2.2
  quasiSeparatedSpace_of_quasiSeparated (M.W₀ ⨯ M.W₀).hom

/-- If `(s, t) : R ⟶ W ×_S W` is a monomorphism, so is the model of it over a later stage. -/
theorem exists_restrict_mono_prodLift (hc : IsLimit c) [Mono (prod.lift s t).left] :
    ∃ (k : I) (a : k ⟶ M.stage), Mono (prod.lift (M.restrict a).s₀ (M.restrict a).t₀).left := by
  have : MorphismProperty.RespectsIso (MorphismProperty.monomorphisms Scheme.{u}) :=
    inferInstance
  have : Mono ((Over.pullback (c.π.app M.stage)).map (prod.lift M.s₀ M.t₀)).left :=
    (M.prop_map_prodLift_iff (MorphismProperty.monomorphisms Scheme.{u})).2
      (inferInstanceAs (Mono (prod.lift s t).left))
  obtain ⟨k, a, ha⟩ := exists_mono_baseChange_of_mono_limitBaseChange D c hc M.stage M.R₀
    (M.W₀ ⨯ M.W₀) (prod.lift M.s₀ M.t₀)
  exact ⟨k, a, (prop_prodLift_map_iff (MorphismProperty.monomorphisms Scheme.{u})
    (Over.pullback (D.map a)) M.s₀ M.t₀).2 ha⟩

/-- If `(s, t) : R ⟶ W ×_S W` is a closed immersion, so is the model of it over a later stage. -/
theorem exists_restrict_isClosedImmersion_prodLift (hc : IsLimit c)
    [IsClosedImmersion (prod.lift s t).left] :
    ∃ (k : I) (a : k ⟶ M.stage),
      IsClosedImmersion (prod.lift (M.restrict a).s₀ (M.restrict a).t₀).left := by
  have : IsClosedImmersion
      ((Over.pullback (c.π.app M.stage)).map (prod.lift M.s₀ M.t₀)).left :=
    (M.prop_map_prodLift_iff @IsClosedImmersion).2 inferInstance
  obtain ⟨k, a, ha⟩ := exists_isClosedImmersion_baseChange_of_isLimit D c hc M.stage M.R₀
    (M.W₀ ⨯ M.W₀) (prod.lift M.s₀ M.t₀)
  exact ⟨k, a, (prop_prodLift_map_iff @IsClosedImmersion (Over.pullback (D.map a)) M.s₀ M.t₀).2
    ha⟩

/-! ### Properties of the model of `W` -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- A property of morphisms of schemes stable under base change that holds for the structure
morphism of the model of `W` holds for every restriction of the model. -/
lemma prop_W₀_restrict (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P M.W₀.hom) {k : I} (a : k ⟶ M.stage) : P (M.restrict a).W₀.hom :=
  P.of_isPullback (IsPullback.of_hasPullback M.W₀.hom (D.map a)) h

/-- The structure morphism of the model of `W`, as a morphism to the terminal object over the
stage. -/
private abbrev toTerminalW₀ : M.W₀ ⟶ Over.mk (𝟙 (D.obj M.stage)) :=
  Over.homMk M.W₀.hom (Category.comp_id _)

/-- The terminal object over a quasi-compact stage is quasi-compact. -/
private instance compactSpace_mk_id (X : Scheme.{u}) [CompactSpace X] :
    CompactSpace (Over.mk (𝟙 X)).left := ‹CompactSpace X›

/-- The terminal object over a quasi-separated stage is quasi-separated. -/
private instance quasiSeparatedSpace_mk_id (X : Scheme.{u}) [QuasiSeparatedSpace X] :
    QuasiSeparatedSpace (Over.mk (𝟙 X)).left := ‹QuasiSeparatedSpace X›

/-- If `W` is affine over the limit, the model of `W` is affine over a later stage. -/
theorem exists_restrict_isAffineHom_W₀ (hc : IsLimit c) [IsAffineHom W.hom] :
    ∃ (k : I) (a : k ⟶ M.stage), IsAffineHom (M.restrict a).W₀.hom := by
  have := prop_map_homMk_of_iso @IsAffineHom (c.π.app M.stage) M.eW.symm
    (inferInstanceAs (IsAffineHom W.hom))
  obtain ⟨k, a, ha⟩ := exists_isAffineHom_of_isLimit D c hc M.stage M.W₀ _ M.toTerminalW₀
  exact ⟨k, a, prop_of_map_homMk @IsAffineHom _ ha⟩

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- If `W` is flat over the limit, the model of `W` is flat over a later stage. -/
theorem exists_restrict_flat_W₀ (hc : IsLimit c) [Flat W.hom] :
    ∃ (k : I) (a : k ⟶ M.stage), Flat (M.restrict a).W₀.hom := by
  have := prop_map_homMk_of_iso @Flat (c.π.app M.stage) M.eW.symm (inferInstanceAs (Flat W.hom))
  have : LocallyOfFinitePresentation M.toTerminalW₀.left := M.finitePresentation_W₀.1
  obtain ⟨k, a, ha⟩ := exists_flat_baseChange_of_limitBaseChange D c M.stage M.W₀ _
    M.toTerminalW₀ hc
  exact ⟨k, a, prop_of_map_homMk @Flat _ ha⟩

/-! ### Groupoid witnesses -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- If the model is a groupoid relation, so is every restriction. -/
lemma isGroupoidRelation_restrict (h : IsGroupoidRelation M.s₀ M.t₀) {k : I}
    (a : k ⟶ M.stage) : IsGroupoidRelation (M.restrict a).s₀ (M.restrict a).t₀ :=
  h.map (Over.pullback (D.map a))

/-- The base change to the limit of the fibre product `R₀ ×_{t₀, W₀, s₀} R₀` is
`R ×_{t, W, s} R`. -/
private noncomputable def ePullback :
    (Over.pullback (c.π.app M.stage)).obj (pullback M.t₀ M.s₀) ≅ pullback t s :=
  (((IsPullback.of_hasPullback M.t₀ M.s₀).map (Over.pullback (c.π.app M.stage))).of_iso
    (Iso.refl _) M.eR M.eR M.eW (Category.id_comp _).symm (Category.id_comp _).symm
      M.ht M.hs).isoPullback

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
private lemma ePullback_hom_fst : M.ePullback.hom ≫ pullback.fst t s =
    (Over.pullback (c.π.app M.stage)).map (pullback.fst M.t₀ M.s₀) ≫ M.eR.hom :=
  IsPullback.isoPullback_hom_fst _

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
private lemma ePullback_hom_snd : M.ePullback.hom ≫ pullback.snd t s =
    (Over.pullback (c.π.app M.stage)).map (pullback.snd M.t₀ M.s₀) ≫ M.eR.hom :=
  IsPullback.isoPullback_hom_snd _

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- The identification of the fibre products after a restriction. -/
private lemma ePullback_restrict_hom {k : I} (a : k ⟶ M.stage) :
    (M.restrict a).ePullback.hom = (Over.pullback (c.π.app k)).map
        (PreservesPullback.iso (Over.pullback (D.map a)) M.t₀ M.s₀).inv ≫
      (overPullbackCompIso (D.map a) (c.π.app k) (c.π.app M.stage) (c.w a)
        (pullback M.t₀ M.s₀)).hom ≫ M.ePullback.hom := by
  have key (p : pullback M.t₀ M.s₀ ⟶ M.R₀) :=
    overPullbackCompIso_naturality (D.map a) (c.π.app k) (c.π.app M.stage) (c.w a) p
  apply pullback.hom_ext
  · refine (M.restrict a).ePullback_hom_fst.trans ?_
    rw [Category.assoc, Category.assoc, ePullback_hom_fst, reassoc_of% key (pullback.fst _ _),
      ← Functor.map_comp_assoc, PreservesPullback.iso_inv_fst, Iso.trans_hom]
  · refine (M.restrict a).ePullback_hom_snd.trans ?_
    rw [Category.assoc, Category.assoc, ePullback_hom_snd, reassoc_of% key (pullback.snd _ _),
      ← Functor.map_comp_assoc, PreservesPullback.iso_inv_snd, Iso.trans_hom]

/-- A morphism `R ×_{t, W, s} R ⟶ R` has a model over a later stage. -/
private lemma exists_restrict_comp (hc : IsLimit c) (m : pullback t s ⟶ R) :
    ∃ (k : I) (a : k ⟶ M.stage)
      (m₀ : pullback (M.restrict a).t₀ (M.restrict a).s₀ ⟶ (M.restrict a).R₀),
      (Over.pullback (c.π.app k)).map m₀ ≫ (M.restrict a).eR.hom =
        (M.restrict a).ePullback.hom ≫ m := by
  obtain ⟨k, a, g, hg⟩ := exists_hom_model hc (pullback M.t₀ M.s₀) M.R₀
    (finitePresentation_pullback_hom _ _ M.finitePresentation_R₀ M.finitePresentation_R₀
      M.finitePresentation_W₀) M.finitePresentation_R₀ M.ePullback M.eR m
  refine ⟨k, a, (PreservesPullback.iso (Over.pullback (D.map a)) M.t₀ M.s₀).inv ≫ g, ?_⟩
  rw [ePullback_restrict_hom, Functor.map_comp, Category.assoc, hg, Iso.trans_hom,
    Category.assoc, Category.assoc, Category.assoc]

omit [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- Models of the structure morphisms of a groupoid relation satisfy its equations over a later
stage. -/
private lemma exists_isGroupoidRelation_restrict (hc : IsLimit c) {refl : W ⟶ R} {symm : R ⟶ R}
    {comp : pullback t s ⟶ R} (h₁ : refl ≫ s = 𝟙 W) (h₂ : refl ≫ t = 𝟙 W) (h₃ : symm ≫ s = t)
    (h₄ : symm ≫ t = s) (h₅ : comp ≫ s = pullback.fst t s ≫ s)
    (h₆ : comp ≫ t = pullback.snd t s ≫ t) (r : M.W₀ ⟶ M.R₀) (σ : M.R₀ ⟶ M.R₀)
    (m : pullback M.t₀ M.s₀ ⟶ M.R₀)
    (hr : (Over.pullback (c.π.app M.stage)).map r ≫ M.eR.hom = M.eW.hom ≫ refl)
    (hσ : (Over.pullback (c.π.app M.stage)).map σ ≫ M.eR.hom = M.eR.hom ≫ symm)
    (hm : (Over.pullback (c.π.app M.stage)).map m ≫ M.eR.hom = M.ePullback.hom ≫ comp) :
    ∃ (k : I) (a : k ⟶ M.stage),
      IsGroupoidRelation (M.restrict a).s₀ (M.restrict a).t₀ := by
  have hW := M.finitePresentation_W₀
  have hR := M.finitePresentation_R₀
  have hP := finitePresentation_pullback_hom M.t₀ M.s₀ hR hR hW
  let F := Over.pullback (c.π.app M.stage)
  have ext {X : Over (D.obj M.stage)} (f g : X ⟶ M.W₀)
      (h : F.map f ≫ M.eW.hom = F.map g ≫ M.eW.hom) : F.map f = F.map g :=
    (cancel_mono M.eW.hom).1 h
  have e₁ : F.map (r ≫ M.s₀) = F.map (𝟙 _) := ext _ _ (by
    rw [F.map_comp, Category.assoc, M.hs, reassoc_of% hr, h₁, F.map_id, Category.comp_id,
      Category.id_comp])
  have e₂ : F.map (r ≫ M.t₀) = F.map (𝟙 _) := ext _ _ (by
    rw [F.map_comp, Category.assoc, M.ht, reassoc_of% hr, h₂, F.map_id, Category.comp_id,
      Category.id_comp])
  have e₃ : F.map (σ ≫ M.s₀) = F.map M.t₀ := ext _ _ (by
    rw [F.map_comp, Category.assoc, M.hs, reassoc_of% hσ, h₃, M.ht])
  have e₄ : F.map (σ ≫ M.t₀) = F.map M.s₀ := ext _ _ (by
    rw [F.map_comp, Category.assoc, M.ht, reassoc_of% hσ, h₄, M.hs])
  have e₅ : F.map (m ≫ M.s₀) = F.map (pullback.fst _ _ ≫ M.s₀) := ext _ _ (by
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, M.hs, reassoc_of% hm, h₅,
      reassoc_of% M.ePullback_hom_fst])
  have e₆ : F.map (m ≫ M.t₀) = F.map (pullback.snd _ _ ≫ M.t₀) := ext _ _ (by
    rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, M.ht, reassoc_of% hm, h₆,
      reassoc_of% M.ePullback_hom_snd])
  obtain ⟨k, a, ha⟩ := (((((eventuallyBelow_map_eq hc hW hW e₁).and
    (eventuallyBelow_map_eq hc hW hW e₂)).and (eventuallyBelow_map_eq hc hR hW e₃)).and
    (eventuallyBelow_map_eq hc hR hW e₄)).and (eventuallyBelow_map_eq hc hP hW e₅)).and
    (eventuallyBelow_map_eq hc hP hW e₆)
  obtain ⟨⟨⟨⟨⟨f₁, f₂⟩, f₃⟩, f₄⟩, f₅⟩, f₆⟩ := ha (𝟙 k)
  rw [Category.id_comp] at f₁ f₂ f₃ f₄ f₅ f₆
  exact ⟨k, a, IsGroupoidRelation.of_map_eq (Over.pullback (D.map a)) r σ m f₁ f₂ f₃ f₄ f₅ f₆⟩

include M in
/-- If `(s, t)` is a groupoid relation, then so is its model over a later stage. -/
theorem exists_isGroupoidRelation (hc : IsLimit c) (h : IsGroupoidRelation s t) :
    ∃ M' : RelationModel c s t, IsGroupoidRelation M'.s₀ M'.t₀ := by
  obtain ⟨refl, symm, comp, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  obtain ⟨k₁, a₁, r, hr⟩ := exists_hom_model hc M.W₀ M.R₀ M.finitePresentation_W₀
    M.finitePresentation_R₀ M.eW M.eR refl
  let M₁ := M.restrict a₁
  obtain ⟨k₂, a₂, σ, hσ⟩ := exists_hom_model hc M₁.R₀ M₁.R₀ M₁.finitePresentation_R₀
    M₁.finitePresentation_R₀ M₁.eR M₁.eR symm
  let M₂ := M₁.restrict a₂
  obtain ⟨k₃, a₃, m, hm⟩ := M₂.exists_restrict_comp hc comp
  obtain ⟨k, a, h⟩ := (M₂.restrict a₃).exists_isGroupoidRelation_restrict hc h₁ h₂ h₃ h₄ h₅ h₆
    ((Over.pullback (D.map a₃)).map ((Over.pullback (D.map a₂)).map r))
    ((Over.pullback (D.map a₃)).map σ) m
    (isModel_restrict a₃ M₂.eW M₂.eR (isModel_restrict a₂ M₁.eW M₁.eR hr))
    (isModel_restrict a₃ M₂.eR M₂.eR hσ) hm
  exact ⟨_, h⟩

/-! ### All properties at once -/

omit [IsCofiltered I] [∀ {i j : I} (e : i ⟶ j), IsAffineHom (D.map e)]
  [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)] in
/-- If `P` implies that some restriction of a model satisfies `Q`, then some restriction satisfies
`P → Q`. -/
lemma exists_restrict_imp {P : Prop} {Q : RelationModel c s t → Prop}
    (h : P → ∃ (k : I) (a : k ⟶ M.stage), Q (M.restrict a)) :
    ∃ (k : I) (a : k ⟶ M.stage), P → Q (M.restrict a) := by
  by_cases hP : P
  · obtain ⟨k, a, ha⟩ := h hP
    exact ⟨k, a, fun _ ↦ ha⟩
  · exact ⟨M.stage, 𝟙 _, fun h' ↦ absurd h' hP⟩

end RelationModel

private lemma RelationModel.exists_isGroupoidRelation_etale (hc : IsLimit c) {W R : Over c.pt}
    (s t : R ⟶ W) (hW : FinitePresentation W.hom) (hR : FinitePresentation R.hom)
    [Etale s.left] [Etale t.left] (hgrp : IsGroupoidRelation s t) :
    ∃ M : RelationModel c s t,
      IsGroupoidRelation M.s₀ M.t₀ ∧ Etale M.s₀.left ∧ Etale M.t₀.left := by
  obtain ⟨M₀⟩ := RelationModel.exists_model (s := s) (t := t) hc hW hR
  obtain ⟨M₁, g₁⟩ := M₀.exists_isGroupoidRelation hc hgrp
  obtain ⟨k₂, a₂, e₂⟩ := M₁.exists_restrict_etale_s₀ hc
  let M₂ := M₁.restrict a₂
  obtain ⟨k₃, a₃, e₃⟩ := M₂.exists_restrict_etale_t₀ hc
  exact ⟨M₂.restrict a₃, M₂.isGroupoidRelation_restrict (M₁.isGroupoidRelation_restrict g₁ a₂) a₃,
    M₂.etale_restrict_s₀ a₃ e₂, e₃⟩

/-- Let `s, t : R ⟶ W` be morphisms of schemes of finite presentation over the limit of a cofiltered
system of quasi-compact quasi-separated schemes with affine transition morphisms, forming a groupoid
relation. Then they have a model over a stage which is a groupoid relation and shares with them
étaleness of `s` and `t`, that `(s, t)` is a monomorphism or a closed immersion, and affineness and
flatness of `W`. -/
theorem RelationModel.exists_etaleEquivalenceRelation (hc : IsLimit c) {W R : Over c.pt}
    (s t : R ⟶ W) (hW : FinitePresentation W.hom) (hR : FinitePresentation R.hom)
    [Etale s.left] [Etale t.left] [Mono (prod.lift s t).left] [IsAffineHom W.hom]
    (hgrp : IsGroupoidRelation s t) :
    ∃ M : RelationModel c s t, Etale M.s₀.left ∧ Etale M.t₀.left ∧
      Mono (prod.lift M.s₀ M.t₀).left ∧ IsAffineHom M.W₀.hom ∧ IsGroupoidRelation M.s₀ M.t₀ ∧
      (IsClosedImmersion (prod.lift s t).left → IsClosedImmersion (prod.lift M.s₀ M.t₀).left) ∧
      (Flat W.hom → Flat M.W₀.hom) := by
  obtain ⟨M₃, g₃, e₂', e₃⟩ := RelationModel.exists_isGroupoidRelation_etale hc s t hW hR hgrp
  obtain ⟨k₄, a₄, m₄⟩ := M₃.exists_restrict_mono_prodLift hc
  let M₄ := M₃.restrict a₄
  have g₄ := M₃.isGroupoidRelation_restrict g₃ a₄
  have e₂'' := M₃.etale_restrict_s₀ a₄ e₂'
  have e₃' := M₃.etale_restrict_t₀ a₄ e₃
  obtain ⟨k₅, a₅, f₅⟩ := M₄.exists_restrict_isAffineHom_W₀ hc
  let M₅ := M₄.restrict a₅
  have g₅ := M₄.isGroupoidRelation_restrict g₄ a₅
  have e₂₅ := M₄.etale_restrict_s₀ a₅ e₂''
  have e₃₅ := M₄.etale_restrict_t₀ a₅ e₃'
  have m₅ := M₄.prop_prodLift_restrict (MorphismProperty.monomorphisms Scheme.{u}) m₄ a₅
  obtain ⟨k₆, a₆, c₆⟩ := M₅.exists_restrict_imp
    (P := IsClosedImmersion (prod.lift s t).left)
    (Q := fun M' ↦ IsClosedImmersion (prod.lift M'.s₀ M'.t₀).left)
    (fun _ ↦ M₅.exists_restrict_isClosedImmersion_prodLift hc)
  let M₆ := M₅.restrict a₆
  obtain ⟨k₇, a₇, f₇⟩ := M₆.exists_restrict_imp (P := Flat W.hom)
    (Q := fun M' ↦ Flat M'.W₀.hom) (fun _ ↦ M₆.exists_restrict_flat_W₀ hc)
  refine ⟨M₆.restrict a₇, M₆.etale_restrict_s₀ a₇ (M₅.etale_restrict_s₀ a₆ e₂₅),
    M₆.etale_restrict_t₀ a₇ (M₅.etale_restrict_t₀ a₆ e₃₅),
    M₆.prop_prodLift_restrict (MorphismProperty.monomorphisms Scheme.{u})
      (M₅.prop_prodLift_restrict (MorphismProperty.monomorphisms Scheme.{u}) m₅ a₆) a₇,
    M₆.prop_W₀_restrict @IsAffineHom (M₅.prop_W₀_restrict @IsAffineHom f₅ a₆) a₇,
    M₆.isGroupoidRelation_restrict (M₅.isGroupoidRelation_restrict g₅ a₆) a₇,
    fun h ↦ M₆.prop_prodLift_restrict @IsClosedImmersion (c₆ h) a₇, f₇⟩

end AlgebraicGeometry
