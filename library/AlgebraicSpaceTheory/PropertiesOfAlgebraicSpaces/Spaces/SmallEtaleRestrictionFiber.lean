/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRestrictionFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAbelianExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalkAbelian

/-!
# The stalks of a restriction along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`, let `x̄` be a geometric point of
`Y` and let `t` be a lift of `x̄` to `X`.  For a sheaf `F` on the small étale site of `Y` the stalk
of `F|_X` at `t` is the stalk of `F` at `x̄`.  This is Stacks 08GT.  The reason is that the étale
neighbourhoods of `t` are initial among those of `x̄`.

## Main definitions

* `AlgebraicGeometry.Space.restrictionPresheafFiberIso`: the isomorphism for presheaves with values
  in a category with colimits.
* `AlgebraicGeometry.Space.restrictionSheafFiberIso`: the isomorphism for abelian sheaves.

## Main results

* `AlgebraicGeometry.Space.restrictionPresheafFiberIso_toPresheafFiber`,
  `AlgebraicGeometry.Space.restrictionSheafFiberIso_toPresheafFiber`: their values on germs.

## References

* [Stacks Project, Tag 08GT](https://stacks.math.columbia.edu/tag/08GT)
* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v w u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)
  {x : GeometricPoint B S hS Y.1}

/-- The étale neighbourhoods of the image under `f` of the geometric point given by a lift `t` of
`x̄` are the étale neighbourhoods of `x̄`. -/
def liftImageNeighborhoodEquiv (t : GeometricPointLift B S hS f.hom x) :
    SmallEtaleNeighborhood (geometricPointMap f.hom (liftGeometricPoint B S hS f t)) ≌
      SmallEtaleNeighborhood x where
  functor :=
    { obj A := ⟨A.chart, A.point, A.point_comp.trans t.2⟩
      map g := ⟨g.hom, g.point_comp⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  inverse :=
    { obj A := ⟨A.chart, A.point, A.point_comp.trans t.2.symm⟩
      map g := ⟨g.hom, g.point_comp⟩
      map_id _ := rfl
      map_comp _ _ := rfl }
  unitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents (fun A ↦ Iso.refl A) (fun _ ↦ rfl)
  functor_unitIso_comp _ := rfl

/-- Composition with `f`, from the étale neighbourhoods of a lift of `x̄` to those of `x̄`. -/
def liftNeighborhoodPostcomp (t : GeometricPointLift B S hS f.hom x) :
    SmallEtaleNeighborhood (liftGeometricPoint B S hS f t) ⥤ SmallEtaleNeighborhood x :=
  SmallEtaleNeighborhood.postcomp B S hS f hf (liftGeometricPoint B S hS f t) ⋙
    (liftImageNeighborhoodEquiv B S hS f t).functor

/-- Composition with `f` is initial on the étale neighbourhoods of a lift. -/
instance initial_liftNeighborhoodPostcomp (t : GeometricPointLift B S hS f.hom x) :
    (liftNeighborhoodPostcomp B S hS f hf t).Initial :=
  have := SmallEtaleNeighborhood.initial_postcomp B S hS f hf
    (liftGeometricPoint B S hS f t)
  Functor.initial_comp_equivalence _ _

/-- Composition with `f`, from the categories of elements of the fibre functor at a lift of `x̄` to
that of the fibre functor at `x̄`. -/
def liftFiberPostcomp (t : GeometricPointLift B S hS f.hom x) :
    (liftSitePoint B S hS f t).fiber.Elements ⥤
      (etaleSitePoint B S hS Y.1 x Y.2).fiber.Elements :=
  (neighborhoodFiberElementsEquiv B S hS X.1 (liftGeometricPoint B S hS f t)).inverse ⋙
    liftNeighborhoodPostcomp B S hS f hf t ⋙
      (neighborhoodFiberElementsEquiv B S hS Y.1 x).functor

/-- Composition with `f` is initial on the categories of elements of the fibre functors. -/
instance initial_liftFiberPostcomp (t : GeometricPointLift B S hS f.hom x) :
    (liftFiberPostcomp B S hS f hf t).Initial := by
  have : (liftNeighborhoodPostcomp B S hS f hf t ⋙
      (neighborhoodFiberElementsEquiv B S hS Y.1 x).functor).Initial :=
    Functor.initial_comp_equivalence _ _
  have : (neighborhoodFiberElementsEquiv B S hS X.1
      (liftGeometricPoint B S hS f t)).inverse.IsEquivalence :=
    (neighborhoodFiberElementsEquiv B S hS X.1
      (liftGeometricPoint B S hS f t)).symm.isEquivalence_functor
  exact Functor.initial_equivalence_comp
    (neighborhoodFiberElementsEquiv B S hS X.1
      (liftGeometricPoint B S hS f t)).inverse
    (liftNeighborhoodPostcomp B S hS f hf t ⋙
      (neighborhoodFiberElementsEquiv B S hS Y.1 x).functor)

section Fiber

variable {A : Type v} [Category.{w} A] [HasColimitsOfSize.{u, u} A]

/-- The fibre at a lift `t` of `x̄` of the restriction to `X` of a presheaf on the small étale site
of `Y` is the fibre of the presheaf at `x̄`. -/
@[stacks 08GT "the fibre of a restriction at a lift"]
def restrictionPresheafFiberIso (t : GeometricPointLift B S hS f.hom x) :
    (Functor.whiskeringLeft (SmallEtale B S hS X.1)ᵒᵖ (SmallEtale B S hS Y.1)ᵒᵖ A).obj
          (smallEtalePostcomp B S hS f hf).op ⋙
        (liftSitePoint B S hS f t).presheafFiber ≅
      (etaleSitePoint B S hS Y.1 x Y.2).presheafFiber :=
  colimIsoOfFinalPrecomp
    (Functor.Elements.π (etaleSitePoint B S hS Y.1 x Y.2).fiber).op
    (liftFiberPostcomp B S hS f hf t).op

/-- The isomorphism `restrictionPresheafFiberIso` maps the germ at `t` of a section over a chart `W`
of `X` to the germ at `x̄` of the same section over `W`, as a chart of `Y`. -/
@[stacks 08GT "the comparison on germs"]
theorem restrictionPresheafFiberIso_toPresheafFiber (t : GeometricPointLift B S hS f.hom x)
    (P : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ A) (W : SmallEtale B S hS X.1)
    (w : (liftSitePoint B S hS f t).fiber.obj W) :
    (liftSitePoint B S hS f t).toPresheafFiber W w
          ((smallEtalePostcomp B S hS f hf).op ⋙ P) ≫
        (restrictionPresheafFiberIso B S hS f hf t).hom.app P =
      (etaleSitePoint B S hS Y.1 x Y.2).toPresheafFiber
        ((smallEtalePostcomp B S hS f hf).obj W) (pushLift B S hS f hf W t w) P :=
  Functor.Final.ι_colimitIso_hom (liftFiberPostcomp B S hS f hf t).op
    ((Functor.Elements.π (etaleSitePoint B S hS Y.1 x Y.2).fiber).op ⋙ P)
    (op ((liftSitePoint B S hS f t).fiber.elementsMk W w))

end Fiber

/-- The stalk at a lift `t` of `x̄` of the restriction to `X` of an abelian sheaf on the small étale
site of `Y` is the stalk of the sheaf at `x̄`. -/
@[stacks 08GT "the fibre of a restriction of abelian sheaves at a lift"]
def restrictionSheafFiberIso (t : GeometricPointLift B S hS f.hom x) :
    abelianEtaleRestriction B S hS f hf ⋙ (liftSitePoint B S hS f t).sheafFiber ≅
      (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber (A := AddCommGrpCat.{u}) :=
  NatIso.ofComponents
    (fun G ↦ (restrictionPresheafFiberIso B S hS f hf t).app G.obj)
    (fun α ↦ (restrictionPresheafFiberIso B S hS f hf t).hom.naturality α.hom)

/-- The isomorphism `restrictionSheafFiberIso` maps the germ at `t` of a section over a chart `W` of
`X` to the germ at `x̄` of the same section over `W`, as a chart of `Y`. -/
@[stacks 08GT "the comparison of abelian sheaf fibres on germs"]
theorem restrictionSheafFiberIso_toPresheafFiber (t : GeometricPointLift B S hS f.hom x)
    (G : Sheaf (SmallEtale.topology B S hS Y.1) AddCommGrpCat.{u})
    (W : SmallEtale B S hS X.1) (w : (liftSitePoint B S hS f t).fiber.obj W) :
    (liftSitePoint B S hS f t).toPresheafFiber W w
          ((abelianEtaleRestriction B S hS f hf).obj G).obj ≫
        (restrictionSheafFiberIso B S hS f hf t).hom.app G =
      (etaleSitePoint B S hS Y.1 x Y.2).toPresheafFiber
        ((smallEtalePostcomp B S hS f hf).obj W) (pushLift B S hS f hf W t w) G.obj :=
  restrictionPresheafFiberIso_toPresheafFiber B S hS f hf t G.obj W w

end AlgebraicGeometry.Space

end
