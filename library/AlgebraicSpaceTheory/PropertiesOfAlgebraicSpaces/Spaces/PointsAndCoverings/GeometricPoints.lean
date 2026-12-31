/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/PointsAndCoverings/GeometricPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Geometric points of an algebraic space and their étale neighbourhoods

The notions are defined for a presheaf on the big fppf site over `S`.

## Main definitions

* `AlgebraicGeometry.Space.GeometricPoint`: a field-valued point whose field is algebraically
  closed, with its point `AlgebraicGeometry.Space.GeometricPoint.image` of the space.
* `AlgebraicGeometry.Space.EtaleNeighborhood`: an étale neighbourhood of a geometric point. They
  form a category.

## Main results

* `AlgebraicGeometry.Space.exists_section_of_surjective_etale_spec`: a surjective étale morphism to
  the spectrum of an algebraically closed field has a section.

## References

* [Stacks Project, Tag 0486](https://stacks.math.columbia.edu/tag/0486)
* [Stacks Project, Tag 04JV](https://stacks.math.columbia.edu/tag/04JV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A geometric point of a presheaf over `S`: a morphism from the spectrum of an algebraically
closed field. -/
@[stacks 0486 "part (1): geometric point"]
abbrev GeometricPoint (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Type (u + 1) :=
  {p : FieldValuedPoint B S hS F // IsAlgClosed p.carrier}

/-- The point that a geometric point represents. -/
@[stacks 0486 "part (2): image point"]
abbrev GeometricPoint.image {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : GeometricPoint B S hS F) :
    points B S hS F := p.val.class B S hS F

/-- The geometric point `p` lies over the point `x`. -/
@[stacks 0486 "part (2): lying over a point"]
abbrev GeometricPoint.LiesOver {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : GeometricPoint B S hS F)
    (x : points B S hS F) : Prop := p.image = x

/-- An étale neighbourhood of a geometric point `x` of an algebraic space: an étale algebraic space
over it with a lift of `x`. -/
@[stacks 04JV "part (1): étale neighborhoods", sga "4½ Arcata 2.3.1" "étale neighbourhood"]
structure EtaleNeighborhood (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (_hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) where
  /-- The algebraic space. -/
  space : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u
  /-- It is an algebraic space. -/
  isAlgebraicSpace : IsAlgebraicSpace B S hS space
  /-- The morphism to the given algebraic space. -/
  toBase : space ⟶ F
  /-- The morphism is étale. -/
  etale_toBase : IsEtale B S hS toBase
  /-- The lift of the geometric point. -/
  point : space.obj (Opposite.op x.val.siteObject)
  /-- The lift maps to the geometric point. -/
  point_comp : toBase.app (Opposite.op x.val.siteObject) point = x.val.value

namespace EtaleNeighborhood

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {hF : IsAlgebraicSpace B S hS F} {x : GeometricPoint B S hS F}

/-- A morphism of étale neighbourhoods: a morphism over the algebraic space that preserves the
lifts. -/
@[ext, stacks 04JV "part (2): morphisms of étale neighborhoods"]
structure Hom (U V : EtaleNeighborhood B S hS F hF x) where
  /-- The morphism of algebraic spaces. -/
  hom : U.space ⟶ V.space
  /-- It is a morphism over the given algebraic space. -/
  over : hom ≫ V.toBase = U.toBase
  /-- It preserves the lifts. -/
  point_comp : hom.app (Opposite.op x.val.siteObject) U.point = V.point

/-- The category of étale neighbourhoods of a geometric point. -/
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

/-- The morphism of algebraic spaces underlying an identity is the identity. -/
@[simp] theorem id_hom (U : EtaleNeighborhood B S hS F hF x) :
    Hom.hom (𝟙 U) = 𝟙 U.space := rfl

/-- The morphism of algebraic spaces underlying a composite is the composite. -/
@[simp] theorem comp_hom {U V W : EtaleNeighborhood B S hS F hF x}
    (f : U ⟶ V) (g : V ⟶ W) : Hom.hom (f ≫ g) = f.hom ≫ g.hom := rfl

end EtaleNeighborhood

/-- A surjective étale morphism to the spectrum of an algebraically closed field has a section. -/
theorem exists_section_of_surjective_etale_spec
    (k : Type u) [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [Etale f] [Surjective f] :
    ∃ s : Spec (.of k) ⟶ Y, s ≫ f = 𝟙 _ := by
  obtain ⟨y, _⟩ := f.surjective (IsLocalRing.closedPoint k)
  obtain ⟨s, hs, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f (𝟙 _) y (by subsingleton)
  exact ⟨s, by simpa using hs⟩

end AlgebraicGeometry.Space

end
