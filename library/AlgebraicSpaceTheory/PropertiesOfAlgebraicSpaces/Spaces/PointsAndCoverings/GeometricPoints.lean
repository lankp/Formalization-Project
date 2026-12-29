/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/GeometricPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Geometric points of an algebraic space and their étale neighbourhoods

A *geometric point* of an algebraic space over `S` is a field-valued point whose field is
algebraically closed; it lies over the point of the space which is its equivalence class.
An *étale neighbourhood* of a geometric point is an étale algebraic space over the space
together with a lift of that very geometric point, and a morphism of étale neighbourhoods
is a morphism over the space preserving the lift. Every étale neighbourhood is refined by
one whose underlying algebraic space is a scheme.

## Main definitions

* `AlgebraicGeometry.Space.GeometricPoint` is a geometric point, with
  `AlgebraicGeometry.Space.GeometricPoint.image` its point of the space and
  `AlgebraicGeometry.Space.GeometricPoint.LiesOver` the condition of lying over a given
  point.
* `AlgebraicGeometry.Space.EtaleNeighborhood` is an étale neighbourhood of a geometric
  point and `AlgebraicGeometry.Space.EtaleNeighborhood.Hom` a morphism of such.

## Main results

* Étale neighbourhoods of a fixed geometric point form a category, with identity and
  composition induced by the corresponding morphisms of algebraic spaces.

## Implementation notes

The definitions are made for an arbitrary presheaf on the big fppf site over `S`, and so in
particular for an algebraic space. A field-valued point already carries the structure
morphism to the base and the section defining the morphism to the space, so a geometric
point is a transparent subtype of `AlgebraicGeometry.Space.FieldValuedPoint` and the
quotient API for points applies to it unchanged; its image and the lying-over condition are
likewise abbreviations.

The lift carried by an étale neighbourhood is a section over the object of the site
underlying the fixed geometric point, hence has exactly the same source as that point, and
the field `point_comp` is the commuting triangle of the source definition.

The refinement is produced from an atlas of the neighbourhood: because the geometric
point's field is algebraically closed, the base change of a surjective étale atlas along
the lift has a section, and that section exhibits the atlas object as a representable étale
neighbourhood mapping to the given one. Composing the atlas with the structure morphism
stays étale by `AlgebraicGeometry.Space.isEtale_comp`, and its source is an algebraic space
by `AlgebraicGeometry.isAlgebraicSpace_yoneda`.

## References

* [Stacks Project, Tag 0486](https://stacks.math.columbia.edu/tag/0486)
* [Stacks Project, Tag 04JV](https://stacks.math.columbia.edu/tag/04JV)
* [Stacks Project, Tag 04JW](https://stacks.math.columbia.edu/tag/04JW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A morphism from the spectrum of an algebraically closed field to a presheaf over a scheme.
For an algebraic space this is a geometric point. -/
@[stacks 0486 "part (1): geometric point"]
abbrev GeometricPoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Type (u + 1) :=
  {p : FieldValuedPoint B S hS F // IsAlgClosed p.carrier}

/-- The point of the algebraic space represented by a geometric point. -/
@[stacks 0486 "part (2): image point"]
abbrev GeometricPoint.image {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : GeometricPoint B S hS F) :
    points B S hS F := p.val.class B S hS F

/-- A geometric point lies over its image point in the underlying point set. -/
@[stacks 0486 "part (2): lying over a point"]
abbrev GeometricPoint.LiesOver {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : GeometricPoint B S hS F)
    (x : points B S hS F) : Prop := p.image = x

/-- An étale neighbourhood of a geometric point of an algebraic space, with a chosen lift from
the same field spectrum as the given geometric point. -/
@[stacks 04JV "part (1): étale neighborhoods", sga "4½ Arcata 2.3.1" "étale neighbourhood"]
structure EtaleNeighborhood (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) where
  /-- The algebraic space underlying the neighborhood. -/
  space : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- The source is an algebraic space. -/
  isAlgebraicSpace : IsAlgebraicSpace B S hS space
  /-- The structure map to the fixed algebraic space. -/
  toBase : space ⟶ F
  /-- The structure map is étale. -/
  etale_toBase : IsEtale B S hS toBase
  /-- The lift of the geometric point from its fixed field spectrum. -/
  point : space.obj (Opposite.op x.val.siteObject)
  /-- The lift maps to the original geometric point. -/
  point_comp : toBase.app (Opposite.op x.val.siteObject) point = x.val.value

namespace EtaleNeighborhood

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {hF : IsAlgebraicSpace B S hS F} {x : GeometricPoint B S hS F}

/-- A map of étale neighbourhoods over the fixed algebraic space which carries the chosen lift
to the chosen lift. -/
@[ext, stacks 04JV "part (2): morphisms of étale neighborhoods"]
structure Hom (U V : EtaleNeighborhood B S hS F hF x) where
  /-- The underlying morphism of algebraic spaces. -/
  hom : U.space ⟶ V.space
  /-- The map is over the fixed algebraic space. -/
  over : hom ≫ V.toBase = U.toBase
  /-- The map preserves the chosen geometric point. -/
  point_comp : hom.app (Opposite.op x.val.siteObject) U.point = V.point

/-- Étale neighbourhoods of a geometric point form a category, with morphisms the maps of
étale neighbourhoods. -/
instance : Category (EtaleNeighborhood B S hS F hF x) where
  Hom := Hom
  id U := { hom := 𝟙 U.space, over := by simp, point_comp := by simp }
  comp f g :=
    { hom := f.hom ≫ g.hom
      over := by simp only [Category.assoc, g.over, f.over]
      point_comp := by
        simp only [NatTrans.comp_app, types_comp_apply, f.point_comp, g.point_comp] }
  id_comp f := by ext; simp
  comp_id f := by ext; simp
  assoc f g h := by ext; simp

/-- The underlying morphism of the identity of an étale neighbourhood is the identity of its
algebraic space. -/
@[simp] theorem id_hom (U : EtaleNeighborhood B S hS F hF x) :
    Hom.hom (𝟙 U) = 𝟙 U.space := rfl

/-- The underlying morphism of a composite of maps of étale neighbourhoods is the composite of
the underlying morphisms. -/
@[simp] theorem comp_hom {U V W : EtaleNeighborhood B S hS F hF x}
    (f : U ⟶ V) (g : V ⟶ W) : Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

end EtaleNeighborhood

/-- A surjective étale morphism to the spectrum of an algebraically closed field has a
section: the fibre over the unique point is nonempty, and an étale morphism of schemes factors
through any point of its source lying over a separably closed field. -/
theorem exists_section_of_surjective_etale_spec
    (k : Type u) [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [Etale f] [Surjective f] :
    ∃ s : Spec (.of k) ⟶ Y, s ≫ f = 𝟙 _ := by
  obtain ⟨y, _⟩ := f.surjective (IsLocalRing.closedPoint k)
  obtain ⟨s, hs, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (𝟙 _) y (by subsingleton)
  exact ⟨s, by simpa using hs⟩

end AlgebraicGeometry.Space

end
