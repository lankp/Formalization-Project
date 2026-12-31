/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Closed, universally closed and proper morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsClosedMorphism`: closed morphisms.
* `AlgebraicGeometry.Space.UniversallyClosed`: universally closed morphisms.
* `AlgebraicGeometry.Space.IsProper`: proper morphisms.

## Main results

* `AlgebraicGeometry.Space.isClosedMap_pointsMap_of_isIso`: an isomorphism of presheaves is closed
  on points.
* `AlgebraicGeometry.Space.isClosedMap_pointsMap_of_pullback_fst_id`: a morphism is closed on points
  if its base change along the identity is. So a universally closed morphism is closed.
* `AlgebraicGeometry.Space.isClosedMap_pointsMap_pullback_fst_pullback_fst`: the base change of a
  base change is closed on points if the base change along the composition is. So universally closed
  morphisms are stable under base change.
* `AlgebraicGeometry.Space.IsClosedMorphism.comp`: a composition of closed morphisms is closed.

## Implementation notes

The topology on points is `AlgebraicGeometry.Space.pointTopology`, which is defined for every
presheaf. So the results hold for presheaves, and only the test objects of
`AlgebraicGeometry.Space.UniversallyClosed` are algebraic spaces.

## References

* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
* [Stacks Project, Tag 03ZM](https://stacks.math.columbia.edu/tag/03ZM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Closed, universally closed and proper morphisms -/

section Defs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism of algebraic spaces over `S` is closed if its map on points is closed. -/
@[stacks 03HI "closed"]
abbrev IsClosedMorphism (f : F ⟶ G) : Prop :=
  letI := pointTopology B S hS F
  letI := pointTopology B S hS G
  IsClosedMap (pointsMap B S hS F f)

/-- A morphism of algebraic spaces over `S` is universally closed if its base change along every
morphism from an algebraic space is closed. -/
@[stacks 03HI "universally closed"]
abbrev UniversallyClosed (f : F ⟶ G) : Prop :=
  ∀ (Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u), IsAlgebraicSpace B S hS Z →
    ∀ g : Z ⟶ G, IsClosedMorphism B S hS (pullback.fst g f)

/-- A morphism of algebraic spaces over `S` is proper if it is separated, of finite type and
universally closed. -/
@[stacks 03ZM]
abbrev IsProper (f : F ⟶ G) : Prop :=
  IsSeparated B S hS f ∧ IsFiniteType B S hS f ∧ UniversallyClosed B S hS f

end Defs

/-! ### Closedness on points of a base change -/

section Comparisons

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The map on points of an isomorphism of presheaves is closed. -/
theorem isClosedMap_pointsMap_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : F ⟶ G) [IsIso e] : IsClosedMap (pointsMap B S hS F e) :=
  .of_inverse (continuous_pointsMap B S hS (inv e))
    (fun y ↦ by simpa using (congrFun (pointsMap_comp B S hS G (inv e) e) y).symm)
    (fun x ↦ by simpa using (congrFun (pointsMap_comp B S hS F e (inv e)) x).symm)

/-- If `e` is an isomorphism and `g` is closed on points, then `e ≫ g` is closed on points. -/
theorem isClosedMap_pointsMap_of_comp_isIso {F F' G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (e : F ⟶ F') [IsIso e] {g : F' ⟶ G} {f : F ⟶ G} (hfg : e ≫ g = f)
    (hg : IsClosedMap (pointsMap B S hS F' g)) :
    IsClosedMap (pointsMap B S hS F f) := by
  subst hfg
  rw [pointsMap_comp]
  exact IsClosedMap.comp hg (isClosedMap_pointsMap_of_isIso B S hS e)

/-- A morphism `f : X ⟶ Y` is closed on points if its base change along the identity of `Y` is. So a
universally closed morphism is closed. -/
theorem isClosedMap_pointsMap_of_pullback_fst_id {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y)
    (h : IsClosedMap (pointsMap B S hS (pullback (𝟙 Y) f) (pullback.fst (𝟙 Y) f))) :
    IsClosedMap (pointsMap B S hS X f) := by
  refine isClosedMap_pointsMap_of_comp_isIso B S hS (inv (pullback.snd (𝟙 Y) f)) ?_ h
  have hc : pullback.fst (𝟙 Y) f = pullback.snd (𝟙 Y) f ≫ f := by
    simpa using pullback.condition (f := 𝟙 Y) (g := f)
  rw [hc, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

/-- If the base change of `f : X ⟶ Y` along `w ≫ g` is closed on points, then so is the base change
along `w` of the base change of `f` along `g`. So universally closed morphisms are stable under base
change. -/
theorem isClosedMap_pointsMap_pullback_fst_pullback_fst
    {X Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Z ⟶ Y) (w : W ⟶ Z)
    (h : IsClosedMap (pointsMap B S hS (pullback (w ≫ g) f) (pullback.fst (w ≫ g) f))) :
    IsClosedMap (pointsMap B S hS (pullback w (pullback.fst g f))
      (pullback.fst w (pullback.fst g f))) :=
  isClosedMap_pointsMap_of_comp_isIso B S hS (pullbackRightPullbackFstIso g f w).hom
    (pullbackRightPullbackFstIso_hom_fst g f w) h

end Comparisons

/-! ### Compositions and proper morphisms -/

section Permanence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03IU**, for closed morphisms. A composite of closed morphisms is closed. -/
@[stacks 03IU "closed"]
theorem IsClosedMorphism.comp {f : F ⟶ G} {g : G ⟶ H} (hg : IsClosedMorphism B S hS g)
    (hf : IsClosedMorphism B S hS f) :
    IsClosedMorphism B S hS (f ≫ g) := by
  intro W hW
  rw [pointsMap_comp, Set.image_comp]
  exact hg _ (hf _ hW)

/-- A proper morphism of algebraic spaces is separated. -/
theorem IsProper.isSeparated {f : F ⟶ G} (h : IsProper B S hS f) : IsSeparated B S hS f := h.1

/-- A proper morphism of algebraic spaces is of finite type. -/
theorem IsProper.isFiniteType {f : F ⟶ G} (h : IsProper B S hS f) :
    IsFiniteType B S hS f := h.2.1

/-- A separated, universally closed morphism of finite type is proper. -/
theorem IsProper.mk' {f : F ⟶ G} (hsep : IsSeparated B S hS f) (hft : IsFiniteType B S hS f)
    (huc : UniversallyClosed B S hS f) : IsProper B S hS f :=
  ⟨hsep, hft, huc⟩

end Permanence

end AlgebraicGeometry.Space

end
