/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/UniversallyInjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono

/-!
# Universally injective morphisms of algebraic spaces

A morphism of algebraic spaces over `S` is universally injective if every base change of it is
injective on points.

## Main definitions

* `AlgebraicGeometry.Space.UniversallyInjective`: universally injective morphisms.

## Main results

* `AlgebraicGeometry.Space.universallyInjective_pullback`,
  `AlgebraicGeometry.Space.universallyInjective_of_isPullback`: base changes.
* `AlgebraicGeometry.Space.universallyInjective_comp`: composition.
* `AlgebraicGeometry.Space.universallyInjective_of_fieldPoints`: the criterion with points with
  values in fields.

## References

* [Stacks Project, Tag 03MV](https://stacks.math.columbia.edu/tag/03MV)
* [Stacks Project, Tag 03MW](https://stacks.math.columbia.edu/tag/03MW)
* [Stacks Project, Tag 03MY](https://stacks.math.columbia.edu/tag/03MY)
* [Stacks Project, Tag 040X](https://stacks.math.columbia.edu/tag/040X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03MV.** A morphism `X ⟶ Y` is universally injective if its base change along every
morphism from an algebraic space to `Y` is injective on points. -/
@[stacks 03MV]
abbrev UniversallyInjective {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ (Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u), IsAlgebraicSpace B S hS Y' → ∀ (g : Y' ⟶ Y),
    Function.Injective (pointsMap B S hS (pullback g f) (pullback.fst g f))

/-! ### Transport along an isomorphism -/

section Transport

variable {F F' G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If `f` is the composite of an isomorphism and a morphism that is injective on points, then `f`
is injective on points. -/
theorem injective_pointsMap_of_comp_isIso (e : F ⟶ F') [IsIso e] {g : F' ⟶ G} {f : F ⟶ G}
    (hfg : e ≫ g = f) (hg : Function.Injective (pointsMap B S hS F' g)) :
    Function.Injective (pointsMap B S hS F f) := by
  subst hfg
  rw [pointsMap_comp]
  exact hg.comp (pointsMap_injective_of_mono B S hS e)

/-- The composite of two morphisms that are injective on points is injective on points. -/
theorem injective_pointsMap_comp {f : F ⟶ G} {g : G ⟶ H}
    (hg : Function.Injective (pointsMap B S hS G g))
    (hf : Function.Injective (pointsMap B S hS F f)) :
    Function.Injective (pointsMap B S hS F (f ≫ g)) := by
  rw [pointsMap_comp]
  exact hg.comp hf

end Transport

/-! ### Base change -/

section BaseChange

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03MW.** A base change of a universally injective morphism is universally injective. -/
@[stacks 03MW, ega "IV 11.9.14" "base change stability"]
theorem universallyInjective_pullback (f : X ⟶ Y) (g : Z ⟶ Y)
    (hf : UniversallyInjective B S hS f) :
    UniversallyInjective B S hS (pullback.fst g f) := fun V hV k ↦
  injective_pointsMap_of_comp_isIso B S hS (pullbackRightPullbackFstIso g f k).hom
    (pullbackRightPullbackFstIso_hom_fst g f k) (hf V hV (k ≫ g))

/-- An isomorphism is universally injective. -/
theorem universallyInjective_of_isIso (e : X ⟶ Y) [IsIso e] :
    UniversallyInjective B S hS e := fun V _ g ↦
  have : IsIso (pullback.fst g e) :=
    (IsPullback.of_isLimit (pullback.isLimit g e)).isIso_fst_of_isIso
  pointsMap_injective_of_mono B S hS (pullback.fst g e)

end BaseChange

/-! ### Composition -/

section Comp

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03MY.** The composite of two universally injective morphisms of algebraic spaces over
`S` is universally injective. -/
@[stacks 03MY]
theorem universallyInjective_comp (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : UniversallyInjective B S hS f) (hg : UniversallyInjective B S hS g) :
    UniversallyInjective B S hS (f ≫ g) := by
  intro W hW k
  have hP : IsAlgebraicSpace B S hS (pullback k g) :=
    isAlgebraicSpace_pullback B S hS k g hW hY hZ
  exact injective_pointsMap_of_comp_isIso B S hS (pullbackLeftPullbackSndIso k g f).inv
    (pullbackLeftPullbackSndIso_inv_fst k g f)
    (injective_pointsMap_comp B S hS (hg W hW k) (hf (pullback k g) hP (pullback.snd k g)))

end Comp

/-! ### Base change along an arbitrary cartesian square -/

section Square

variable {A C Z T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03MW** for a cartesian square: if `IsPullback a b g f` and `f` is universally
injective, then `a` is universally injective. See also [EGA, IV 11.9.14]. -/
@[stacks 03MW]
theorem universallyInjective_of_isPullback (hC : IsAlgebraicSpace B S hS C)
    (hZ : IsAlgebraicSpace B S hS Z) (hT : IsAlgebraicSpace B S hS T) (f : C ⟶ T) (g : Z ⟶ T)
    (hf : UniversallyInjective B S hS f) {a : A ⟶ Z} {b : A ⟶ C}
    (hpb : IsPullback a b g f) : UniversallyInjective B S hS a := by
  have hP : IsAlgebraicSpace B S hS (pullback g f) :=
    isAlgebraicSpace_pullback B S hS g f hZ hC hT
  have hc := universallyInjective_comp B S hS hP hZ hpb.isoPullback.hom (pullback.fst g f)
    (universallyInjective_of_isIso B S hS hpb.isoPullback.hom)
    (universallyInjective_pullback B S hS f g hf)
  rwa [hpb.isoPullback_hom_fst] at hc

end Square

/-! ### Universal injectivity from the field-valued points -/

section FieldPoints

variable {F G Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A section of a fibre product of presheaves is determined by its two components. -/
private theorem pullback_section_ext (g : Y ⟶ G) (f : F ⟶ G) {T : BigFppfOver B S hS}
    {x y : (pullback g f).obj (Opposite.op T)}
    (h₁ : (pullback.fst g f).app (Opposite.op T) x = (pullback.fst g f).app (Opposite.op T) y)
    (h₂ : (pullback.snd g f).app (Opposite.op T) x =
      (pullback.snd g f).app (Opposite.op T) y) : x = y := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h₁]
  · rw [yonedaEquiv_symm_naturality_right, yonedaEquiv_symm_naturality_right, h₂]

/-- Two sections of `Y ×[G] F` over the spectrum of a field with the same component in `Y` agree
over the spectrum of a further field, if this holds for sections of `F` with the same image in `G`.
-/
private theorem exists_map_eq_of_fieldPoints (f : F ⟶ G) (g : Y ⟶ G)
    (hf : ∀ (p : FieldValuedPoint B S hS F) (y : F.obj (Opposite.op p.siteObject)),
      f.app (Opposite.op p.siteObject) p.value = f.app (Opposite.op p.siteObject) y →
      ∃ (q : FieldValuedPoint B S hS F) (c : q.siteObject ⟶ p.siteObject),
        F.map c.op p.value = q.value ∧ F.map c.op y = q.value)
    (r : FieldValuedPoint B S hS Y) {x y : (pullback g f).obj (Opposite.op r.siteObject)}
    (h : (pullback.fst g f).app _ x = (pullback.fst g f).app _ y) :
    ∃ (q : FieldValuedPoint B S hS F) (c : q.siteObject ⟶ r.siteObject),
      (pullback g f).map c.op x = (pullback g f).map c.op y := by
  have hw (z : (pullback g f).obj (Opposite.op r.siteObject)) :
      g.app _ ((pullback.fst g f).app _ z) = f.app _ ((pullback.snd g f).app _ z) :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := g) (g := f)) (Opposite.op r.siteObject)) z
  obtain ⟨q, c, hx, hy⟩ := hf
    { carrier := r.carrier
      field := r.field
      contained := r.contained
      toBase := r.toBase
      value := (pullback.snd g f).app _ x } ((pullback.snd g f).app _ y)
    ((hw x).symm.trans ((congrArg _ h).trans (hw y)))
  refine ⟨q, c, pullback_section_ext B S hS g f ?_ ?_⟩
  · rw [NatTrans.naturality_apply (pullback.fst g f) c.op x,
      NatTrans.naturality_apply (pullback.fst g f) c.op y]
    exact congrArg _ h
  · rw [NatTrans.naturality_apply (pullback.snd g f) c.op x,
      NatTrans.naturality_apply (pullback.snd g f) c.op y]
    exact hx.trans hy.symm

/-- **Stacks 040X, (1) implies (2).** A morphism `F ⟶ G` is universally injective if any two
sections of `F` over the spectrum of a field with the same image in `G` agree over the spectrum of a
further field. -/
theorem universallyInjective_of_fieldPoints (f : F ⟶ G)
    (hf : ∀ (p : FieldValuedPoint B S hS F) (y : F.obj (Opposite.op p.siteObject)),
      f.app (Opposite.op p.siteObject) p.value = f.app (Opposite.op p.siteObject) y →
      ∃ (q : FieldValuedPoint B S hS F) (c : q.siteObject ⟶ p.siteObject),
        F.map c.op p.value = q.value ∧ F.map c.op y = q.value) :
    UniversallyInjective B S hS f := by
  intro Y' _ g x y hxy
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  obtain ⟨p', rfl⟩ := Quot.exists_rep y
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS Y' _ _).mp hxy
  obtain ⟨q, c, hc⟩ := exists_map_eq_of_fieldPoints B S hS f g hf r
    (x := (pullback g f).map a.op p.value) (y := (pullback g f).map b.op p'.value) (by
      rw [NatTrans.naturality_apply (pullback.fst g f) a.op p.value,
        NatTrans.naturality_apply (pullback.fst g f) b.op p'.value]
      exact ha.trans hb.symm)
  exact FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS _
    ⟨{ carrier := q.carrier
       field := q.field
       contained := q.contained
       toBase := q.toBase
       value := (pullback g f).map c.op ((pullback g f).map a.op p.value) },
      ⟨c ≫ a, Functor.map_comp_apply (pullback g f) a.op c.op p.value⟩,
      ⟨c ≫ b, (Functor.map_comp_apply (pullback g f) b.op c.op p'.value).trans hc.symm⟩⟩

end FieldPoints

end AlgebraicGeometry.Space

end
