/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/UniversallyInjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage

/-!
# Universally injective morphisms of algebraic spaces: definition and permanence

A morphism of algebraic spaces over a scheme `S` is *universally injective* (Stacks 03MV) when
every base change of it along a morphism from an algebraic space induces an injective map on
points. This file proves the characterization by field-valued points for representable
morphisms (Stacks 03MU), stability under base change (Stacks 03MW) and composition
(Stacks 03MY), and the field-point criterion of Stacks 040X, (1) implies (2).

See `StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyInjective` for the overview.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03MV.** A morphism is universally injective if every base change along an
algebraic space induces an injective map on points. -/
@[stacks 03MV]
abbrev UniversallyInjective {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) : Prop :=
  ∀ (Y' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u), IsAlgebraicSpace B S hS Y' → ∀ (g : Y' ⟶ Y),
    Function.Injective (pointsMap B S hS (pullback g f) (pullback.fst g f))

/-! ### Transport along an isomorphism -/

section Transport

variable {F F' G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- If a morphism of presheaves on the big fppf site of `S` becomes, after precomposition with
an isomorphism, a morphism which is injective on points, then it is itself injective on
points. -/
theorem injective_pointsMap_of_comp_isIso (e : F ⟶ F') [IsIso e] {g : F' ⟶ G} {f : F ⟶ G}
    (hfg : e ≫ g = f) (hg : Function.Injective (pointsMap B S hS F' g)) :
    Function.Injective (pointsMap B S hS F f) := by
  subst hfg
  rw [pointsMap_comp]
  exact hg.comp (pointsMap_injective_of_mono B S hS e)

/-- The map on points of a composite is injective as soon as the maps on points of the two
factors are. -/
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

/-- **Stacks 03MW.** A base change of a universally injective morphism of algebraic spaces
over `S` is universally injective.

Nothing is needed beyond unwinding the definition: a base change of `Z ×_Y X ⟶ Z` along
`k : W ⟶ Z` is a base change of `X ⟶ Y` along `k ≫ g`. -/
@[stacks 03MW, ega "IV 11.9.14" "base change stability"]
theorem universallyInjective_pullback (f : X ⟶ Y) (g : Z ⟶ Y)
    (hf : UniversallyInjective B S hS f) :
    UniversallyInjective B S hS (pullback.fst g f) := fun V hV k ↦
  injective_pointsMap_of_comp_isIso B S hS (pullbackRightPullbackFstIso g f k).hom
    (pullbackRightPullbackFstIso_hom_fst g f k) (hf V hV (k ≫ g))

/-- An isomorphism of presheaves on the big fppf site of `S` is universally injective: each of
its base changes is again an isomorphism, and an isomorphism is injective on points. -/
theorem universallyInjective_of_isIso (e : X ⟶ Y) [IsIso e] :
    UniversallyInjective B S hS e := fun V _ g ↦
  have : IsIso (pullback.fst g e) :=
    (IsPullback.of_isLimit (pullback.isLimit g e)).isIso_fst_of_isIso
  pointsMap_injective_of_mono B S hS (pullback.fst g e)

end BaseChange

/-! ### Composition -/

section Comp

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03MY.** A composition of universally injective morphisms of algebraic spaces over
`S` is universally injective.

The base change `W ×_Z X ⟶ W` of the composite along `k : W ⟶ Z` is identified by the pasting
isomorphism `W ×_Z X ≅ (W ×_Z Y) ×_Y X` with the composition of a base change of `X ⟶ Y` and a
base change of `Y ⟶ Z`. -/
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

/-- **Stacks 03MW** for an arbitrary cartesian square: if `IsPullback a b g f` and `f` is
universally injective, then so is `a`.

This is `AlgebraicGeometry.Space.universallyInjective_pullback` composed with the
identification of the given square with the canonical fibre product. -/
@[stacks 03MW, ega "IV 11.9.14" "base change stability"]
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

/-- **Stacks 03MV from the field-valued points.** A morphism of presheaves on the big fppf
site of `S` is universally injective as soon as any two sections over the spectrum of a field
in the site with the same image agree after restriction along a single morphism from the
spectrum of a field in the site.

This is the implication (1) implies (2) of Stacks 040X, and it needs nothing of the
algebraicity of the source, the target or the test object: a point of the fibre product
`Y' ×_G F` is a pair of a point of `Y'` and a section of `F` over its field of definition, so
two points with the same image in `Y'` become, over a common field-valued extension of the two
representatives, a pair of sections of `F` with the same image in `G`; the hypothesis makes
them agree over a further field spectrum, and there the two pairs coincide componentwise. -/
theorem universallyInjective_of_fieldPoints (f : F ⟶ G)
    (hf : ∀ (p : FieldValuedPoint B S hS F) (y : F.obj (Opposite.op p.siteObject)),
      f.app (Opposite.op p.siteObject) p.value = f.app (Opposite.op p.siteObject) y →
      ∃ (q : FieldValuedPoint B S hS F) (c : q.siteObject ⟶ p.siteObject),
        F.map c.op p.value = q.value ∧ F.map c.op y = q.value) :
    UniversallyInjective B S hS f := by
  intro Y' _ g x y hxy
  obtain ⟨p₀, rfl⟩ := Quot.exists_rep x
  obtain ⟨q₀, rfl⟩ := Quot.exists_rep y
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS Y' _ _).mp hxy
  change Y'.map a.op ((pullback.fst g f).app _ p₀.value) = r.value at ha
  change Y'.map b.op ((pullback.fst g f).app _ q₀.value) = r.value at hb
  set xT := (pullback g f).map a.op p₀.value with hxT
  set yT := (pullback g f).map b.op q₀.value with hyT
  have hfstx : (pullback.fst g f).app _ xT = r.value := by
    rw [hxT, NatTrans.naturality_apply (pullback.fst g f) a.op p₀.value]
    exact ha
  have hfsty : (pullback.fst g f).app _ yT = r.value := by
    rw [hyT, NatTrans.naturality_apply (pullback.fst g f) b.op q₀.value]
    exact hb
  have hcond : ∀ z : (pullback g f).obj (Opposite.op
      (FieldValuedPoint.siteObject B S hS Y' r)),
      g.app _ ((pullback.fst g f).app _ z) = f.app _ ((pullback.snd g f).app _ z) := by
    intro z
    have h := congrArg (fun α : pullback g f ⟶ G ↦
      α.app (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) z)
      (pullback.condition (f := g) (g := f))
    simpa using h
  have hsnd : f.app _ ((pullback.snd g f).app _ xT) =
      f.app _ ((pullback.snd g f).app _ yT) := by
    rw [← hcond xT, ← hcond yT, hfstx, hfsty]
  obtain ⟨q, c, hq₁, hq₂⟩ := hf
    { carrier := r.carrier
      field := r.field
      contained := r.contained
      toBase := r.toBase
      value := (pullback.snd g f).app _ xT } ((pullback.snd g f).app _ yT) hsnd
  change F.map c.op ((pullback.snd g f).app
    (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) xT) = q.value at hq₁
  change F.map c.op ((pullback.snd g f).app
    (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) yT) = q.value at hq₂
  have hc : (pullback g f).map c.op xT = (pullback g f).map c.op yT := by
    refine pullback_section_ext B S hS g f ?_ ?_
    · rw [NatTrans.naturality_apply (pullback.fst g f) c.op xT,
        NatTrans.naturality_apply (pullback.fst g f) c.op yT]
      change Y'.map c.op ((pullback.fst g f).app
          (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) xT) =
        Y'.map c.op ((pullback.fst g f).app
          (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) yT)
      rw [hfstx, hfsty]
    · rw [NatTrans.naturality_apply (pullback.snd g f) c.op xT,
        NatTrans.naturality_apply (pullback.snd g f) c.op yT]
      change F.map c.op ((pullback.snd g f).app
          (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) xT) =
        F.map c.op ((pullback.snd g f).app
          (Opposite.op (FieldValuedPoint.siteObject B S hS Y' r)) yT)
      rw [hq₁, hq₂]
  refine FieldValuedPoint.class_eq_class_of_hasCommonExtension B S hS _
    ⟨{ carrier := q.carrier
       field := q.field
       contained := q.contained
       toBase := q.toBase
       value := (pullback g f).map c.op xT }, ⟨c ≫ a, ?_⟩, ⟨c ≫ b, ?_⟩⟩
  · change (pullback g f).map (c ≫ a).op p₀.value = (pullback g f).map c.op xT
    rw [hxT]
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl
  · change (pullback g f).map (c ≫ b).op q₀.value = (pullback g f).map c.op xT
    rw [hc, hyT]
    rw [op_comp, CategoryTheory.Functor.map_comp]
    rfl

end FieldPoints

end AlgebraicGeometry.Space

end
