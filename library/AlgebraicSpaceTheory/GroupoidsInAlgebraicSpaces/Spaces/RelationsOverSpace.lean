/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelationsOverSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.EquivalenceRelation
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Relations on an algebraic space over an algebraic space

Let `Z` be a presheaf on the big fppf site of a scheme `S`, for example an algebraic space.  A
*pre-relation* on `U` over `Z` is a morphism `j : R ⟶ U ×_Z U` over `Z`; its components are the
*target* and *source* maps `t, s : R ⟶ U`.  On the points of `U` with values in a scheme `T` over
`Z` it induces a relation.  If these are equivalence relations, `j` is a *pre-equivalence relation*;
if moreover `j` is a monomorphism, it is an *equivalence relation*.

## Main definitions

* `AlgebraicGeometry.Space.PreRelation`, with its maps `PreRelation.target` and
  `PreRelation.source`, in any category with binary products.
* `AlgebraicGeometry.Space.TestPoint`: the points with values in a scheme over `Z`.
* `AlgebraicGeometry.Space.PreRelation.Rel`: the induced relation on them.
* `AlgebraicGeometry.Space.PreRelation.SectionRel`: the induced relation on the sections of `U`.
* `AlgebraicGeometry.Space.IsPreEquivalenceRelation`.

## Main results

* `AlgebraicGeometry.Space.isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation`: `(t, s)` is
  an equivalence relation in the sense of Mathlib if and only if `j` is a monomorphism and a
  pre-equivalence relation.

## Implementation notes

`CategoryTheory.Over Z` has the fibre product over `Z` as its product, so a pre-relation is a
morphism to a product.  `R` and `U` are arbitrary presheaves over `Z`: the fibre product of
algebraic spaces is that of presheaves, so the notions are the usual ones for algebraic spaces.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 043C
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Test points -/

/-- The points of `X` with values in `T` over the point `b` of the base `Z`: the morphisms from the
presheaf of `T` to `X` over `b`. -/
abbrev TestPoint (T : BigFppfOver B S hS) (b : yoneda.obj T ⟶ Z) (X : Over Z) :=
  { f : yoneda.obj T ⟶ X.left // f ≫ X.hom = b }

/-- The image of a test point under a morphism over the base. -/
def mapTestPoint {T : BigFppfOver B S hS} {b : yoneda.obj T ⟶ Z} {X Y : Over Z}
    (f : X ⟶ Y) (x : TestPoint T b X) : TestPoint T b Y :=
  ⟨x.1 ≫ f.left, by rw [Category.assoc, Over.w f, x.2]⟩

/-! ### Pre-relations -/

section Ambient

variable {C : Type*} [Category C] [HasBinaryProducts C]

/-- **Stacks 043C, part (1).** A *pre-relation* from `R` to `U` is a morphism from `R` to
the product `U ⨯ U`. -/
@[stacks 043C "part (1): pre-relation"]
abbrev PreRelation (R U : C) := R ⟶ U ⨯ U

namespace PreRelation

variable {R U : C} (j : PreRelation R U)

/-- **Stacks 043C, part (1).** The *target* map of a pre-relation, its first component. -/
@[stacks 043C "part (1): target"]
noncomputable abbrev target : R ⟶ U := j ≫ prod.fst

/-- **Stacks 043C, part (1).** The *source* map of a pre-relation, its second component. -/
@[stacks 043C "part (1): source"]
noncomputable abbrev source : R ⟶ U := j ≫ prod.snd

end PreRelation

end Ambient

namespace PreRelation

variable {R U : Over Z} (j : PreRelation R U)

/-- The relation that a pre-relation induces on test points of `U`: two points are related if they
are the target and the source of one test point of `R`. -/
abbrev Rel {T : BigFppfOver B S hS} (b : yoneda.obj T ⟶ Z)
    (x y : TestPoint T b U) : Prop :=
  ∃ r : TestPoint T b R, (r.1 ≫ j.target.left = x.1) ∧ (r.1 ≫ j.source.left = y.1)

/-- Two test points over `b` are related if and only if, as morphisms over `Z` with source `b`, they
are the target and the source of a morphism to `R`. -/
theorem rel_iff {T : BigFppfOver B S hS} {b : yoneda.obj T ⟶ Z} {x y : TestPoint T b U} :
    j.Rel b x y ↔ ∃ r : Over.mk b ⟶ R,
      r ≫ j.target = Over.homMk x.1 x.2 ∧ r ≫ j.source = Over.homMk y.1 y.2 :=
  ⟨fun ⟨r, h₁, h₂⟩ ↦
      ⟨Over.homMk r.1 r.2, Over.OverMorphism.ext h₁, Over.OverMorphism.ext h₂⟩,
    fun ⟨r, h₁, h₂⟩ ↦ ⟨⟨r.left, Over.w r⟩, congrArg (·.left) h₁, congrArg (·.left) h₂⟩⟩

/-- If the pre-relation is a monomorphism, a morphism to `R` is determined by its composites with
the target and the source. -/
theorem hom_ext_of_mono [Mono j] {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {r s : W ⟶ R.left}
    (ht : r ≫ j.target.left = s ≫ j.target.left)
    (hs : r ≫ j.source.left = s ≫ j.source.left) : r = s := by
  have hb : s ≫ R.hom = r ≫ R.hom := by
    rw [← Over.w j.target, ← Category.assoc, ← ht, Category.assoc]
  have h : (Over.homMk r rfl : Over.mk (r ≫ R.hom) ⟶ R) ≫ j = Over.homMk s hb ≫ j := by
    apply prod.hom_ext
    · exact Over.OverMorphism.ext (by simpa using ht)
    · exact Over.OverMorphism.ext (by simpa using hs)
  exact congrArg (·.left) ((cancel_mono j).1 h)

/-- The relation that a pre-relation induces on the sections of `U` over `T`: `x` and `y` are
related if they are the source and the target of one section of `R`. -/
def SectionRel (T : BigFppfOver B S hS) (x y : U.left.obj (op T)) : Prop :=
  ∃ a : R.left.obj (op T), j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y

/-- Related sections of `U` lie over the same point of the base. -/
theorem base_eq_of_sectionRel {T : BigFppfOver B S hS} {x y : U.left.obj (op T)}
    (h : j.SectionRel T x y) : yonedaEquiv.symm y ≫ U.hom = yonedaEquiv.symm x ≫ U.hom := by
  obtain ⟨a, rfl, rfl⟩ := h
  rw [← yonedaEquiv_symm_naturality_right, ← yonedaEquiv_symm_naturality_right, Category.assoc,
    Category.assoc, Over.w, Over.w]

/-- Two test points `x` and `y` are related if and only if the sections of `y` and `x`, in this
order, are: `Rel` names the target first, `SectionRel` the source. -/
theorem sectionRel_iff_rel {T : BigFppfOver B S hS} {b : yoneda.obj T ⟶ Z} {x y : TestPoint T b U} :
    j.SectionRel T (yonedaEquiv y.1) (yonedaEquiv x.1) ↔ j.Rel b x y := by
  refine ⟨fun ⟨a, hs, ht⟩ ↦ ?_, fun ⟨r, ht, hs⟩ ↦ ⟨yonedaEquiv r.1, ?_, ?_⟩⟩
  · have h : yonedaEquiv.symm a ≫ j.target.left = x.1 := by
      rw [yonedaEquiv_symm_naturality_right, ht, Equiv.symm_apply_apply]
    refine ⟨⟨yonedaEquiv.symm a, ?_⟩, h, ?_⟩
    · rw [← Over.w j.target, ← Category.assoc, h, x.2]
    · rw [yonedaEquiv_symm_naturality_right, hs, Equiv.symm_apply_apply]
  · rw [← yonedaEquiv_comp, hs]
  · rw [← yonedaEquiv_comp, ht]

end PreRelation

/-- **Stacks 043C, part (3).** A pre-relation is a *pre-equivalence relation* if it induces an
equivalence relation on the test points of `U` over every point of the base. -/
@[stacks 043C "part (3): pre-equivalence relation"]
abbrev IsPreEquivalenceRelation {R U : Over Z} (j : PreRelation R U) : Prop :=
  ∀ (T : BigFppfOver B S hS) (b : yoneda.obj T ⟶ Z), Equivalence (j.Rel b)

/-- A pre-equivalence relation induces an equivalence relation on the sections of `U` over every
scheme of the site. -/
theorem PreRelation.equivalence_sectionRel {R U : Over Z} (j : PreRelation R U)
    (hj : IsPreEquivalenceRelation j) (T : BigFppfOver B S hS) : Equivalence (j.SectionRel T) where
  refl x := by
    simpa using j.sectionRel_iff_rel.2 ((hj T _).refl ⟨yonedaEquiv.symm x, rfl⟩)
  symm {x y} h := by
    have h' : j.Rel _ ⟨yonedaEquiv.symm y, j.base_eq_of_sectionRel h⟩ ⟨yonedaEquiv.symm x, rfl⟩ :=
      j.sectionRel_iff_rel.1 (by simpa using h)
    simpa using j.sectionRel_iff_rel.2 ((hj T _).symm h')
  trans {x y z} h₁ h₂ := by
    have hy := j.base_eq_of_sectionRel h₁
    have h₁' : j.Rel _ ⟨yonedaEquiv.symm y, hy⟩ ⟨yonedaEquiv.symm x, rfl⟩ :=
      j.sectionRel_iff_rel.1 (by simpa using h₁)
    have h₂' : j.Rel _ ⟨yonedaEquiv.symm z, (j.base_eq_of_sectionRel h₂).trans hy⟩
        ⟨yonedaEquiv.symm y, hy⟩ := j.sectionRel_iff_rel.1 (by simpa using h₂)
    simpa using j.sectionRel_iff_rel.2 ((hj T _).trans h₂' h₁')

add_to_stacks 043C "part (2): relation" CategoryTheory.Mono

add_to_stacks 043C "part (4): equivalence relation" CategoryTheory.IsEquivalenceRelation

/-! ### The pointwise characterization of an equivalence relation -/

/-- Compares the values of two morphisms at sections, given that they agree on points. -/
private theorem app_yonedaEquiv_eq_of_comp_eq {T : BigFppfOver B S hS}
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (w : yoneda.obj T ⟶ F) (a : G.obj (op T))
    (f : F ⟶ H) (g : G ⟶ H) (h : w ≫ f = yonedaEquiv.symm a ≫ g) :
    f.app (op T) (yonedaEquiv w) = g.app (op T) a := by
  simpa [yonedaEquiv_comp] using congrArg yonedaEquiv h

/-- If the images of every test point of `X` under `p` and `q` are related and `j` is a
monomorphism, then `p` and `q` are the target and the source of a morphism to `R`. -/
private theorem exists_lift {X R U : Over Z} (j : PreRelation R U) [Mono j] (p q : X ⟶ U)
    (h : ∀ (T : BigFppfOver B S hS) (b : yoneda.obj T ⟶ Z) (x : TestPoint T b X),
      j.Rel b (mapTestPoint p x) (mapTestPoint q x)) :
    ∃ r : X ⟶ R, r ≫ j.target = p ∧ r ≫ j.source = q := by
  have hw (T : BigFppfOver B S hS) (a : X.left.obj (op T)) : ∃ w : yoneda.obj T ⟶ R.left,
      w ≫ j.target.left = yonedaEquiv.symm a ≫ p.left ∧
        w ≫ j.source.left = yonedaEquiv.symm a ≫ q.left :=
    let ⟨r, h₁, h₂⟩ := h T _ ⟨yonedaEquiv.symm a, rfl⟩
    ⟨r.1, h₁, h₂⟩
  choose w ht hs using hw
  let α : X.left ⟶ R.left :=
    { app T := ↾fun a ↦ yonedaEquiv (w T.unop a)
      naturality T T' f := by
        ext a
        have h : yonedaEquiv.symm (X.left.map f a) = yoneda.map f.unop ≫ yonedaEquiv.symm a :=
          yonedaEquiv_symm_map f a
        refine .trans (congrArg yonedaEquiv (j.hom_ext_of_mono ?_ ?_))
          (yonedaEquiv_naturality (w T.unop a) f.unop).symm
        · refine (ht T'.unop (X.left.map f a)).trans ?_
          rw [h, Category.assoc, Category.assoc, ht]
        · refine (hs T'.unop (X.left.map f a)).trans ?_
          rw [h, Category.assoc, Category.assoc, hs] }
  have hα {H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : R.left ⟶ H) (g : X.left ⟶ H)
      (h : ∀ T a, w T a ≫ f = yonedaEquiv.symm a ≫ g) : α ≫ f = g := by
    ext T a
    exact app_yonedaEquiv_eq_of_comp_eq _ a f g (h T.unop a)
  refine ⟨Over.homMk α (hα _ _ fun T a ↦ ?_), Over.OverMorphism.ext (hα _ _ ht),
    Over.OverMorphism.ext (hα _ _ hs)⟩
  rw [← Over.w j.target, ← Category.assoc, ht, Category.assoc, Over.w p]

private theorem isPreEquivalenceRelation_of_equivalenceRelation {R U : Over Z} (j : PreRelation R U)
    (e : EquivalenceRelation j.target j.source) : IsPreEquivalenceRelation j := by
  refine fun T b ↦ ⟨fun x ↦ ?_, fun h ↦ ?_, fun h h' ↦ ?_⟩
  · refine j.rel_iff.2 ⟨Over.homMk x.1 x.2 ≫ e.r, ?_, ?_⟩
    · rw [Category.assoc, e.reflexivity₁, Category.comp_id]
    · rw [Category.assoc, e.reflexivity₂, Category.comp_id]
  · obtain ⟨r, h₁, h₂⟩ := j.rel_iff.1 h
    refine j.rel_iff.2 ⟨r ≫ e.s, ?_, ?_⟩
    · rw [Category.assoc, e.symmetry₁, h₂]
    · rw [Category.assoc, e.symmetry₂, h₁]
  · obtain ⟨r, h₁, h₂⟩ := j.rel_iff.1 h
    obtain ⟨r', h₁', h₂'⟩ := j.rel_iff.1 h'
    have hr : r ≫ j.source = r' ≫ j.target := h₂.trans h₁'.symm
    refine j.rel_iff.2 ⟨PullbackCone.IsLimit.lift e.isLimit r r' hr ≫ e.t, ?_, ?_⟩
    · rw [Category.assoc, e.transitivity₁, ← Category.assoc, PullbackCone.IsLimit.lift_fst, h₁]
    · rw [Category.assoc, e.transitivity₂, ← Category.assoc, PullbackCone.IsLimit.lift_snd, h₂']

private theorem isEquivalenceRelation_of_isPreEquivalenceRelation {R U : Over Z}
    (j : PreRelation R U) [Mono j] (he : IsPreEquivalenceRelation j) :
    IsEquivalenceRelation j.target j.source := by
  obtain ⟨r, hr⟩ := exists_lift j (𝟙 U) (𝟙 U) fun T b x ↦ (he T b).refl _
  obtain ⟨s, hs⟩ := exists_lift j j.source j.target fun T b x ↦ (he T b).symm ⟨x, rfl, rfl⟩
  let c : PullbackCone j.source j.target := pullback.cone j.source j.target
  obtain ⟨t, ht⟩ := exists_lift j (c.fst ≫ j.target) (c.snd ≫ j.source) fun T b x ↦ by
    refine (he T b).trans (y := mapTestPoint j.source (mapTestPoint c.fst x))
      ⟨mapTestPoint c.fst x, ?_, rfl⟩ ⟨mapTestPoint c.snd x, ?_, ?_⟩
    · simp [mapTestPoint]
    · simpa [mapTestPoint] using congrArg (x.1 ≫ ·.left) c.condition.symm
    · simp [mapTestPoint]
  have h : JointlyMono₂ j.target j.source :=
    ⟨fun _ f g h₁ h₂ ↦ (cancel_mono j).1
      (prod.hom_ext (by simpa using h₁) (by simpa using h₂))⟩
  exact EquivalenceRelation.isEquivalenceRelation
    { toJointlyMono₂ := h
      r := r
      reflexivity₁ := hr.1
      reflexivity₂ := hr.2
      s := s
      symmetry₁ := hs.1
      symmetry₂ := hs.2
      c := c
      isLimit := pullback.isLimit j.source j.target
      t := t
      transitivity₁ := ht.1
      transitivity₂ := ht.2 }

/-- **Stacks 043C, parts (2)-(4).** The target and the source of a pre-relation are an equivalence
relation in the slice over `Z` if and only if the pre-relation is a monomorphism and induces an
equivalence relation on the test points over every point of the base. -/
@[stacks 043C "parts (2)-(4): pointwise characterization"]
theorem isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation
    {R U : Over Z} (j : PreRelation R U) :
    CategoryTheory.IsEquivalenceRelation j.target j.source ↔
      (CategoryTheory.Mono j ∧ IsPreEquivalenceRelation j) := by
  refine ⟨fun ⟨⟨e⟩⟩ ↦ ⟨⟨fun f g h ↦ e.right_cancellation f g ?_ ?_⟩,
    isPreEquivalenceRelation_of_equivalenceRelation j e⟩,
    fun ⟨_, he⟩ ↦ isEquivalenceRelation_of_isPreEquivalenceRelation j he⟩
  · simpa using congrArg (· ≫ prod.fst) h
  · simpa using congrArg (· ≫ prod.snd) h

end AlgebraicGeometry.Space

end
