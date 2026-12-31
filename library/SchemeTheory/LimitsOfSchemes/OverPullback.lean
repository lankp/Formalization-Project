/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/DescendingMorphisms/Relative.lean (in part)
StacksFrontier/AlgebraicGeometry/Limits/ProperImageSystemModels.lean (in part)
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Base change in the over categories of schemes

## Main definitions

* `AlgebraicGeometry.overPullbackCompIso`: the base change along `p` and then along `q` is the base
  change along `q ≫ p`.
* `AlgebraicGeometry.overPullbackIdIso`: the base change of the identity is the identity.

## Main results

* `AlgebraicGeometry.overPullback_map_isPullback`: the square of the base change of a morphism over
  the base is cartesian.
* `AlgebraicGeometry.overPullback_map_terminal_iff`: a property holds for the base change of a
  structure morphism in the over category if and only if it holds for the structure morphism of the
  base change.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory.Over

/-- The base change of a morphism in an over category commutes with the projections to the new
base. -/
@[reassoc]
theorem pullback_map_left_comp_snd {C : Type u} [Category.{v} C] {T T' : C} (g : T' ⟶ T)
    [HasPullbacksAlong g] {X Y : Over T} (f : X ⟶ Y) :
    ((Over.pullback g).map f).left ≫ pullback.snd Y.hom g = pullback.snd X.hom g := by
  simp

end CategoryTheory.Over

namespace AlgebraicGeometry

/-- Base change along `g` of a morphism of `Over S` is a pullback square of the underlying
morphisms. -/
lemma overPullback_map_isPullback {S T : Scheme.{u}} (g : T ⟶ S)
    {X Y : Over S} (f : X ⟶ Y) :
    IsPullback (pullback.fst X.hom g) ((Over.pullback g).map f).left
      f.left (pullback.fst Y.hom g) := by
  apply IsPullback.flip
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback Y.hom g).flip
  · simpa only [Over.pullback_map_left, pullback.lift_snd, f.w] using
      (IsPullback.of_hasPullback X.hom g).flip
  · exact pullback.lift_fst _ _ _

/-- The first pullback projection is natural in the scheme being base changed. -/
@[reassoc]
lemma overPullback_map_left_fst {S T : Scheme.{u}} (g : T ⟶ S) {X Y : Over S} (f : X ⟶ Y) :
    ((Over.pullback g).map f).left ≫ pullback.fst Y.hom g = pullback.fst X.hom g ≫ f.left := by
  simp only [Over.pullback_map_left, pullback.lift_fst]

/-! ### Iterated base change -/

section Comparison

variable {S S' T : Scheme.{u}}

/-- Two morphisms into a base change of `X` along `r` agree if they agree after composing with the
first projection. -/
lemma over_pullback_hom_ext {X : Over T} {A : Over S'} (r : S' ⟶ T)
    (u v : A ⟶ (Over.pullback r).obj X)
    (h : u.left ≫ pullback.fst X.hom r = v.left ≫ pullback.fst X.hom r) : u = v := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact h
  · exact (Over.w u).trans (Over.w v).symm

/-- The canonical identification of the iterated base change of a scheme over `T`, first to `S` and
then to `S'`, with its direct base change to `S'` along the composite. -/
noncomputable def overPullbackCompIso (p : S ⟶ T) (q : S' ⟶ S) (r : S' ⟶ T) (h : q ≫ p = r)
    (X : Over T) :
    (Over.pullback q).obj ((Over.pullback p).obj X) ≅ (Over.pullback r).obj X :=
  Over.isoMk (pullbackLeftPullbackSndIso X.hom p q ≪≫ pullback.congrHom rfl h) (by
    subst h
    simp)

/-- The comparison isomorphism is compatible with the first pullback projections. -/
lemma overPullbackCompIso_fst (p : S ⟶ T) (q : S' ⟶ S) (r : S' ⟶ T) (h : q ≫ p = r)
    (X : Over T) :
    (overPullbackCompIso p q r h X).hom.left ≫ pullback.fst X.hom r =
      pullback.fst ((Over.pullback p).obj X).hom q ≫ pullback.fst X.hom p := by
  subst h
  simp [overPullbackCompIso]

/-- The comparison isomorphism is natural in the scheme being base changed. -/
lemma overPullbackCompIso_naturality (p : S ⟶ T) (q : S' ⟶ S) (r : S' ⟶ T) (h : q ≫ p = r)
    {X Y : Over T} (f : X ⟶ Y) :
    (overPullbackCompIso p q r h X).hom ≫ (Over.pullback r).map f =
      (Over.pullback q).map ((Over.pullback p).map f) ≫
        (overPullbackCompIso p q r h Y).hom := by
  apply over_pullback_hom_ext
  rw [Over.comp_left, Over.comp_left, Category.assoc, Category.assoc,
    overPullback_map_left_fst r f, reassoc_of% overPullbackCompIso_fst,
    overPullbackCompIso_fst,
    reassoc_of% overPullback_map_left_fst q ((Over.pullback p).map f),
    overPullback_map_left_fst p f]

/-- Compatibility with the first pullback projections characterises the comparison isomorphism. -/
lemma iso_eq_overPullbackCompIso (p : S ⟶ T) (q : S' ⟶ S) (r : S' ⟶ T) (h : q ≫ p = r)
    (X : Over T)
    (α : (Over.pullback q).obj ((Over.pullback p).obj X) ≅ (Over.pullback r).obj X)
    (hα : α.hom.left ≫ pullback.fst X.hom r =
      pullback.fst ((Over.pullback p).obj X).hom q ≫ pullback.fst X.hom p) :
    α = overPullbackCompIso p q r h X := by
  exact Iso.ext (over_pullback_hom_ext r _ _ (hα.trans (overPullbackCompIso_fst p q r h X).symm))

end Comparison

/-! ### Base change of the identity -/

/-- The base change along `f : B ⟶ A` of the identity of `A` is the identity of `B`. -/
noncomputable def overPullbackIdIso {A B : Scheme.{u}} (f : B ⟶ A) :
    (Over.pullback f).obj (Over.mk (𝟙 A)) ≅ Over.mk (𝟙 B) :=
  Over.isoMk (asIso (pullback.snd (𝟙 A) f))

/-- The inverse of `overPullbackIdIso` followed by the first projection is `f`. -/
theorem overPullbackIdIso_inv_left_comp_fst {A B : Scheme.{u}} (f : B ⟶ A) :
    (overPullbackIdIso f).inv.left ≫ pullback.fst (𝟙 A) f = f := by
  simp [overPullbackIdIso]

/-! ### Properties of structure morphisms -/

/-- For a morphism property respecting isomorphisms, the base change along `b` of the structure
morphism of `Z : Over S`, as a morphism of `Over T`, has the property if and only if the structure
morphism of the base change does. -/
lemma overPullback_map_terminal_iff (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] {S T : Scheme.{u}} (b : T ⟶ S) (Z : Over S) :
    P ((Over.pullback b).map (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 S))).left ↔
      P ((Over.pullback b).obj Z).hom := by
  have h : ((Over.pullback b).map (Over.homMk Z.hom : Z ⟶ Over.mk (𝟙 S))).left ≫
      pullback.snd (𝟙 S) b = ((Over.pullback b).obj Z).hom := by
    simp only [Over.pullback_map_left, Over.pullback_obj_hom, Over.homMk_left, Over.mk_hom]
    exact pullback.lift_snd _ _ _
  rw [← MorphismProperty.cancel_right_of_respectsIso (P := P) _ (pullback.snd (𝟙 S) b), h]

/-- A morphism property respecting isomorphisms transfers along an isomorphism of an over
category. -/
lemma prop_of_overIso (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {S : Scheme.{u}} {A B : Over S} (e : A ≅ B) (h : P A.hom) : P B.hom := by
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  rwa [← MorphismProperty.cancel_left_of_respectsIso (P := P) e.hom.left, e.hom.w]

/-- The base change of a morphism to the identity of `T` is separated if and only if the second
projection is. -/
theorem isSeparated_overPullback_map_left_iff {T T' : Scheme.{u}} (g : T' ⟶ T) {Y : Scheme.{u}}
    (p : Y ⟶ T) (f : Over.mk p ⟶ Over.mk (𝟙 T)) :
    IsSeparated ((Over.pullback g).map f).left ↔ IsSeparated (pullback.snd p g) := by
  rw [Over.mkIdTerminal.hom_ext f (Over.homMk p)]
  exact overPullback_map_terminal_iff @IsSeparated g (Over.mk p)

/-- Finite presentation is stable under base change. -/
@[ega "IV 1.4.3" "(iii), special case", ega "IV 1.6.2", sga "1 VIII 3.6"]
lemma FinitePresentation.of_isPullback {X S Y T : Scheme.{u}} {f : X ⟶ S} {g : Y ⟶ T}
    {a : X ⟶ Y} {b : S ⟶ T} (h : IsPullback a f g b) (hg : FinitePresentation g) :
    FinitePresentation f :=
  ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback h hg.1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h hg.2.1,
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h hg.2.2⟩

/-- The second projection of a fibre product is of finite presentation if the first morphism is. -/
lemma finitePresentation_pullback_snd {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    (hf : FinitePresentation f) : FinitePresentation (pullback.snd f g) :=
  FinitePresentation.of_isPullback (IsPullback.of_hasPullback f g) hf

/-- If the structure morphism of `Z` is of finite presentation, so is that of its base change. -/
lemma finitePresentation_overPullbackObj {S T : Scheme.{u}} (b : T ⟶ S) (Z : Over S)
    (hZ : FinitePresentation Z.hom) : FinitePresentation ((Over.pullback b).obj Z).hom :=
  finitePresentation_pullback_snd Z.hom b hZ

/-- The source of a quasi-compact quasi-separated morphism to a compact quasi-separated space is
compact and quasi-separated. -/
theorem compactSpace_and_quasiSeparatedSpace_of_hom {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : QuasiCompact f ∧ QuasiSeparated f) [CompactSpace Y] [QuasiSeparatedSpace Y] :
    CompactSpace X ∧ QuasiSeparatedSpace X := by
  obtain ⟨_, _⟩ := h
  exact ⟨QuasiCompact.compactSpace_of_compactSpace f, quasiSeparatedSpace_of_quasiSeparated f⟩

/-- A model of `f : X ⟶ S` over a stage transports to any later stage, as the base change of the
model along the transition morphism. -/
lemma exists_isPullback_transport {I : Type v} [Category.{w} I] (D : I ⥤ Scheme.{u})
    (c : Cone D) {i m : I} (a : m ⟶ i) {Y : Scheme.{u}} (p : Y ⟶ D.obj i)
    {X : Scheme.{u}} (f : X ⟶ c.pt) (g : X ⟶ Y) (hpb : IsPullback g f p (c.π.app i)) :
    ∃ g' : X ⟶ pullback (D.map a) p,
      IsPullback g' f (pullback.fst (D.map a) p) (c.π.app m) ∧
        g' ≫ pullback.snd (D.map a) p = g := by
  have ht : IsPullback (pullback.snd (D.map a) p) (pullback.fst (D.map a) p) p (D.map a) :=
    (IsPullback.of_hasPullback (D.map a) p).flip
  have hs : IsPullback g f p (c.π.app m ≫ D.map a) := by rwa [c.w a]
  exact ⟨_, hs.of_right' ht, ht.lift_fst _ _ _⟩

end AlgebraicGeometry
