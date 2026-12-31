/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingMorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono

/-!
# Morphisms over a limit of algebraic spaces

A directed inverse system `(B_i)` of algebraic spaces with affine transition morphisms and limit
`B`, and a morphism `f₀ : X₀ ⟶ Y₀` over one stage `B₀`; its base changes `f_i : X_i ⟶ Y_i` and
`f : X ⟶ Y`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation`: the inverse system and the morphism `f₀`.
* `AlgebraicGeometry.Space.MorphismDescentSystem`: the same with a bound on the size of the index.
* `MorphismDescentSituation.sourceAt`, `targetAt`, `mapAt`: `X_i`, `Y_i` and `f_i`.
* `MorphismDescentSituation.sourceLimit`, `targetLimit`, `mapLimit`: `X`, `Y` and `f`.

## Main results

* `AlgebraicGeometry.Space.exists_isIso_diagonal_comp_eq_baseChange_diagonal`: the diagonal
  commutes with base change.

## References

* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A directed inverse system `(B_i)` of algebraic spaces over `S` with affine transition
morphisms, whose limit is an algebraic space, and a morphism `f₀ : X₀ ⟶ Y₀` of quasi-compact and
quasi-separated algebraic spaces over a quasi-compact and quasi-separated stage `B₀`. -/
structure MorphismDescentSituation (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] where
  /-- The inverse system `(B_i)` of presheaves on the big fppf site over `S`. -/
  base : Iᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
  /-- Every member of the system is an algebraic space over `S`. -/
  base_isAlgebraicSpace : ∀ i : I, IsAlgebraicSpace B S hS (base.obj (op i))
  /-- Every transition morphism of the system is affine. -/
  transition_affine : ∀ {i j : Iᵒᵖ} (a : i ⟶ j), IsAffineHom B S hS (base.map a)
  /-- The limit `B` of the system is an algebraic space over `S`. -/
  limit_isAlgebraicSpace : IsAlgebraicSpace B S hS (limit base)
  /-- The index of the stage `B₀`. -/
  initial : I
  /-- The source `X₀`. -/
  source₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The target `Y₀`. -/
  target₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The structure morphism `X₀ ⟶ B₀`. -/
  sourceToBase : source₀ ⟶ base.obj (op initial)
  /-- The structure morphism `Y₀ ⟶ B₀`. -/
  targetToBase : target₀ ⟶ base.obj (op initial)
  /-- The morphism `f₀ : X₀ ⟶ Y₀`. -/
  map₀ : source₀ ⟶ target₀
  /-- `f₀` is a morphism over `B₀`. -/
  map₀_over : map₀ ≫ targetToBase = sourceToBase
  /-- The source `X₀` is an algebraic space over `S`. -/
  source₀_isAlgebraicSpace : IsAlgebraicSpace B S hS source₀
  /-- The target `Y₀` is an algebraic space over `S`. -/
  target₀_isAlgebraicSpace : IsAlgebraicSpace B S hS target₀
  /-- The stage `B₀` is quasi-compact. -/
  base₀_quasiCompact : IsQuasiCompactSpace B S hS (base.obj (op initial))
  /-- The stage `B₀` is quasi-separated. -/
  base₀_quasiSeparated : IsAbsolutelyQuasiSeparated B S hS (base.obj (op initial))
  /-- The source `X₀` is quasi-compact. -/
  source₀_quasiCompact : IsQuasiCompactSpace B S hS source₀
  /-- The source `X₀` is quasi-separated. -/
  source₀_quasiSeparated : IsAbsolutelyQuasiSeparated B S hS source₀
  /-- The target `Y₀` is quasi-compact. -/
  target₀_quasiCompact : IsQuasiCompactSpace B S hS target₀
  /-- The target `Y₀` is quasi-separated. -/
  target₀_quasiSeparated : IsAbsolutelyQuasiSeparated B S hS target₀

namespace MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- The transition morphism `B_i ⟶ B₀` for `i ≥ 0`. -/
def baseAtToInitial (i : I) (hi : D.initial ≤ i) :
    D.base.obj (op i) ⟶ D.base.obj (op D.initial) :=
  D.base.map (homOfLE hi).op

/-- The source `X_i = B_i ×_{B₀} X₀` of the base change of `f₀` to a stage `i ≥ 0`. -/
noncomputable def sourceAt (i : I) (hi : D.initial ≤ i) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  pullback (D.baseAtToInitial i hi) D.sourceToBase

/-- The target `Y_i = B_i ×_{B₀} Y₀` of the base change of `f₀` to a stage `i ≥ 0`. -/
noncomputable def targetAt (i : I) (hi : D.initial ≤ i) :
    (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  pullback (D.baseAtToInitial i hi) D.targetToBase

/-- The base change `f_i : X_i ⟶ Y_i` of `f₀` to a stage `i ≥ 0`. -/
noncomputable def mapAt (i : I) (hi : D.initial ≤ i) : D.sourceAt i hi ⟶ D.targetAt i hi :=
  pullback.lift
    (pullback.fst (D.baseAtToInitial i hi) D.sourceToBase)
    (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase ≫ D.map₀)
    ((pullback.condition.trans (congrArg (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase ≫ ·)
      D.map₀_over.symm)).trans (Category.assoc _ _ _).symm)

/-- The source `X = B ×_{B₀} X₀` of the base change of `f₀` to the limit `B`. -/
noncomputable def sourceLimit : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  pullback (limit.π D.base (op D.initial)) D.sourceToBase

/-- The target `Y = B ×_{B₀} Y₀` of the base change of `f₀` to the limit `B`. -/
noncomputable def targetLimit : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  pullback (limit.π D.base (op D.initial)) D.targetToBase

/-- The base change `f : X ⟶ Y` of `f₀` to the limit `B`. -/
noncomputable def mapLimit : D.sourceLimit ⟶ D.targetLimit :=
  pullback.lift
    (pullback.fst (limit.π D.base (op D.initial)) D.sourceToBase)
    (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase ≫ D.map₀)
    ((pullback.condition.trans (congrArg
      (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase ≫ ·)
      D.map₀_over.symm)).trans (Category.assoc _ _ _).symm)

/-- `X_i` is the fibre product of `B_i` and `X₀` over `B₀`. -/
theorem sourceAt_isPullback (i : I) (hi : D.initial ≤ i) :
    IsPullback (pullback.fst (D.baseAtToInitial i hi) D.sourceToBase)
      (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase)
      (D.baseAtToInitial i hi) D.sourceToBase := IsPullback.of_hasPullback _ _

/-- `Y_i` is the fibre product of `B_i` and `Y₀` over `B₀`. -/
theorem targetAt_isPullback (i : I) (hi : D.initial ≤ i) :
    IsPullback (pullback.fst (D.baseAtToInitial i hi) D.targetToBase)
      (pullback.snd (D.baseAtToInitial i hi) D.targetToBase)
      (D.baseAtToInitial i hi) D.targetToBase := IsPullback.of_hasPullback _ _

/-- `X` is the fibre product of `B` and `X₀` over `B₀`. -/
theorem sourceLimit_isPullback :
    IsPullback (pullback.fst (limit.π D.base (op D.initial)) D.sourceToBase)
      (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase)
      (limit.π D.base (op D.initial)) D.sourceToBase := IsPullback.of_hasPullback _ _

/-- `Y` is the fibre product of `B` and `Y₀` over `B₀`. -/
theorem targetLimit_isPullback :
    IsPullback (pullback.fst (limit.π D.base (op D.initial)) D.targetToBase)
      (pullback.snd (limit.π D.base (op D.initial)) D.targetToBase)
      (limit.π D.base (op D.initial)) D.targetToBase := IsPullback.of_hasPullback _ _

/-- `f_i` is a morphism over `B_i`. -/
@[simp]
theorem mapAt_fst (i : I) (hi : D.initial ≤ i) :
    D.mapAt i hi ≫ pullback.fst (D.baseAtToInitial i hi) D.targetToBase =
      pullback.fst (D.baseAtToInitial i hi) D.sourceToBase := pullback.lift_fst _ _ _

/-- `f_i` lies over `f₀`. -/
@[simp]
theorem mapAt_snd (i : I) (hi : D.initial ≤ i) :
    D.mapAt i hi ≫ pullback.snd (D.baseAtToInitial i hi) D.targetToBase =
      pullback.snd (D.baseAtToInitial i hi) D.sourceToBase ≫ D.map₀ := pullback.lift_snd _ _ _

/-- `f` is a morphism over `B`. -/
@[simp]
theorem mapLimit_fst :
    D.mapLimit ≫ pullback.fst (limit.π D.base (op D.initial)) D.targetToBase =
      pullback.fst (limit.π D.base (op D.initial)) D.sourceToBase :=
  pullback.lift_fst _ _ _

/-- `f` lies over `f₀`. -/
@[simp]
theorem mapLimit_snd :
    D.mapLimit ≫ pullback.snd (limit.π D.base (op D.initial)) D.targetToBase =
      pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase ≫ D.map₀ :=
  pullback.lift_snd _ _ _

/-- `X_i` is an algebraic space over `S`. -/
theorem sourceAt_isAlgebraicSpace (i : I) (hi : D.initial ≤ i) :
    IsAlgebraicSpace B S hS (D.sourceAt i hi) :=
  isAlgebraicSpace_pullback B S hS _ _
    (D.base_isAlgebraicSpace i) D.source₀_isAlgebraicSpace (D.base_isAlgebraicSpace D.initial)

/-- `Y_i` is an algebraic space over `S`. -/
theorem targetAt_isAlgebraicSpace (i : I) (hi : D.initial ≤ i) :
    IsAlgebraicSpace B S hS (D.targetAt i hi) :=
  isAlgebraicSpace_pullback B S hS _ _
    (D.base_isAlgebraicSpace i) D.target₀_isAlgebraicSpace (D.base_isAlgebraicSpace D.initial)

/-- `X` is an algebraic space over `S`. -/
theorem sourceLimit_isAlgebraicSpace : IsAlgebraicSpace B S hS D.sourceLimit :=
  isAlgebraicSpace_pullback B S hS _ _
    D.limit_isAlgebraicSpace D.source₀_isAlgebraicSpace (D.base_isAlgebraicSpace D.initial)

/-- `Y` is an algebraic space over `S`. -/
theorem targetLimit_isAlgebraicSpace : IsAlgebraicSpace B S hS D.targetLimit :=
  isAlgebraicSpace_pullback B S hS _ _
    D.limit_isAlgebraicSpace D.target₀_isAlgebraicSpace (D.base_isAlgebraicSpace D.initial)

end MorphismDescentSituation

/-- A morphism descent situation whose index is smaller than the cofinality of the cutoff of the
site, so that the limits of affine charts of the system are in the site. -/
@[stacks 084W]
structure MorphismDescentSystem (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)] extends
    MorphismDescentSituation B S hS I where
  /-- The index is smaller than the cofinality of the cutoff. -/
  indexSize : Cardinal.mk I < B.cutoff.ord.cof

/-- An isomorphism of presheaves is surjective on points. -/
theorem pointsMap_surjective_of_iso (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ≅ G) :
    Function.Surjective (pointsMap B S hS F e.hom) := by
  intro y
  refine ⟨pointsMap B S hS G e.inv y, ?_⟩
  have h := congrFun (pointsMap_comp B S hS G e.inv e.hom) y
  rw [e.inv_hom_id, pointsMap_id] at h
  exact h.symm

/-- The base change of the self fibre product of `f` as the self fibre product of the base change
`F` of `f`. -/
private theorem exists_iso_pullback_self {A : Type*} [Category* A] [HasPullbacks A]
    {X₀ Y₀ Z₀ Z₁ : A} (a : X₀ ⟶ Z₀) (b : Y₀ ⟶ Z₀) (t : Z₁ ⟶ Z₀) (f : X₀ ⟶ Y₀) (hfb : f ≫ b = a)
    (F : pullback t a ⟶ pullback t b) (hF₁ : F ≫ pullback.fst t b = pullback.fst t a)
    (hF₂ : F ≫ pullback.snd t b = pullback.snd t a ≫ f) :
    ∃ e : pullback F F ≅ pullback t (pullback.fst f f ≫ a),
      e.hom ≫ pullback.fst _ _ = pullback.fst F F ≫ pullback.fst t a ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.fst f f = pullback.fst F F ≫ pullback.snd t a ∧
      e.hom ≫ pullback.snd _ _ ≫ pullback.snd f f = pullback.snd F F ≫ pullback.snd t a := by
  have hdiag : pullback.fst f f ≫ a = pullback.snd f f ≫ a := by
    rw [← hfb, pullback.condition_assoc]
  have hq : pullback.fst F F ≫ pullback.fst t a = pullback.snd F F ≫ pullback.fst t a := by
    rw [← hF₁, pullback.condition_assoc]
  let P := pullback t (pullback.fst f f ≫ a)
  let e : pullback F F ⟶ P := pullback.lift (pullback.fst F F ≫ pullback.fst t a)
    (pullback.lift (pullback.fst F F ≫ pullback.snd t a) (pullback.snd F F ≫ pullback.snd t a)
      (by simp only [Category.assoc, ← hF₂, pullback.condition_assoc]))
    (by simp [pullback.condition])
  let x₁ : P ⟶ pullback t a := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.fst f f)
    (by rw [Category.assoc]; exact pullback.condition)
  let x₂ : P ⟶ pullback t a := pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.snd f f)
    (by rw [Category.assoc, ← hdiag]; exact pullback.condition)
  let k : P ⟶ pullback F F := pullback.lift x₁ x₂
    (by apply pullback.hom_ext <;> simp [x₁, x₂, hF₁, hF₂, pullback.condition])
  refine ⟨⟨e, k, ?_, ?_⟩, by simp [e], by simp [e], by simp [e]⟩
  · apply pullback.hom_ext <;> apply pullback.hom_ext <;> simp [e, k, x₁, x₂, hq]
  · apply pullback.hom_ext
    · simp [e, k, x₁]
    · apply pullback.hom_ext <;> simp [e, k, x₁, x₂]

/-- The diagonal of a base change `F` of `f` is, up to an isomorphism, the base change of the
diagonal of `f`. -/
theorem exists_isIso_diagonal_comp_eq_baseChange_diagonal
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X₀ Y₀ Z₀ Z₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : X₀ ⟶ Z₀) (b : Y₀ ⟶ Z₀) (t : Z₁ ⟶ Z₀)
    (f : X₀ ⟶ Y₀) (hfb : f ≫ b = a)
    (F : pullback t a ⟶ pullback t b)
    (hFfst : F ≫ pullback.fst t b = pullback.fst t a)
    (hFsnd : F ≫ pullback.snd t b = pullback.snd t a ≫ f) :
    ∃ e : pullback F F ⟶ pullback t (pullback.fst f f ≫ a), IsIso e ∧
      pullback.diagonal F ≫ e =
        (pullback.lift (pullback.fst t a)
          (pullback.snd t a ≫ pullback.diagonal f) (by
            simpa [Category.assoc] using (pullback.condition (f := t) (g := a)) :
              pullback.fst t a ≫ t =
                pullback.snd t a ≫ pullback.diagonal f ≫
                  pullback.fst f f ≫ a) :
            pullback t a ⟶ pullback t (pullback.fst f f ≫ a)) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := exists_iso_pullback_self a b t f hfb F hFfst hFsnd
  refine ⟨e.hom, inferInstance, pullback.hom_ext ?_ (pullback.hom_ext ?_ ?_)⟩
  · simp [h₁]
  · simp [h₂]
  · simp [h₃]

/-- The base change of the diagonal of `f` is surjective if and only if the diagonal of the base
change `F` of `f` is. -/
theorem isSurjective_baseChange_diagonal_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X₀ Y₀ Z₀ Z₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : X₀ ⟶ Z₀) (b : Y₀ ⟶ Z₀) (t : Z₁ ⟶ Z₀)
    (f : X₀ ⟶ Y₀) (hfb : f ≫ b = a)
    (F : pullback t a ⟶ pullback t b)
    (hFfst : F ≫ pullback.fst t b = pullback.fst t a)
    (hFsnd : F ≫ pullback.snd t b = pullback.snd t a ≫ f) :
    IsSurjective B S hS
        (pullback.lift (pullback.fst t a)
          (pullback.snd t a ≫ pullback.diagonal f) (by
            simpa [Category.assoc] using (pullback.condition (f := t) (g := a)) :
              pullback.fst t a ≫ t =
                pullback.snd t a ≫ pullback.diagonal f ≫
                  pullback.fst f f ≫ a) :
            pullback t a ⟶ pullback t (pullback.fst f f ≫ a)) ↔
      IsSurjective B S hS (pullback.diagonal F) := by
  obtain ⟨e, _, hfactor⟩ :=
    exists_isIso_diagonal_comp_eq_baseChange_diagonal B S hS a b t f hfb F hFfst hFsnd
  rw [← hfactor, IsSurjective, pointsMap_comp]
  exact Function.Surjective.of_comp_iff'
    ⟨pointsMap_injective_of_mono B S hS e, pointsMap_surjective_of_iso B S hS (asIso e)⟩ _

/-- The base change of the diagonal of `f` is an isomorphism if and only if the diagonal of the
base change `F` of `f` is. -/
theorem isIso_baseChange_diagonal_iff
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X₀ Y₀ Z₀ Z₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (a : X₀ ⟶ Z₀) (b : Y₀ ⟶ Z₀) (t : Z₁ ⟶ Z₀)
    (f : X₀ ⟶ Y₀) (hfb : f ≫ b = a)
    (F : pullback t a ⟶ pullback t b)
    (hFfst : F ≫ pullback.fst t b = pullback.fst t a)
    (hFsnd : F ≫ pullback.snd t b = pullback.snd t a ≫ f) :
    IsIso
        (pullback.lift (pullback.fst t a)
          (pullback.snd t a ≫ pullback.diagonal f) (by
            simpa [Category.assoc] using (pullback.condition (f := t) (g := a)) :
              pullback.fst t a ≫ t =
                pullback.snd t a ≫ pullback.diagonal f ≫
                  pullback.fst f f ≫ a) :
            pullback t a ⟶ pullback t (pullback.fst f f ≫ a)) ↔
      IsIso (pullback.diagonal F) := by
  obtain ⟨e, _, hfactor⟩ :=
    exists_isIso_diagonal_comp_eq_baseChange_diagonal B S hS a b t f hfb F hFfst hFsnd
  rw [← hfactor]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_right _ e, fun _ ↦ inferInstance⟩

end AlgebraicGeometry.Space
