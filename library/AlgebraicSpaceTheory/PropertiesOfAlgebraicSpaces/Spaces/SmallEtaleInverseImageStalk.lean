/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleSitePoint
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit

/-!
# Stalks of the inverse image on the small étale site of an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` and let `x` be a geometric point of
`X`. The stalk at `x` of the inverse image along `f` of a sheaf on the small étale site of `Y`
is the stalk of that sheaf at the image geometric point `f ∘ x`, naturally in the sheaf. This is
part (4) of Stacks 04K2, for an arbitrary — not necessarily representable — morphism.

## Main definitions

* `AlgebraicGeometry.Space.spacesBaseChangeFiberMap`: the map on lifts of a geometric point
  induced by base change of algebraic spaces étale over the target.

## Main results

* `AlgebraicGeometry.Space.spacesBaseChangeFiberMap_bijective` and
  `AlgebraicGeometry.Space.spacesBaseChangeFiberIso`: that map is bijective on every object, so
  the fibre functor of `x` composed with base change is the fibre functor of `f ∘ x`.

## Implementation notes

The identification is Stacks 05V1 — the stalk at the inverse image of a point along a morphism
of sites — but on the *spaces*-étale sites, where base change along an arbitrary morphism of
algebraic spaces is available (Stacks 03G2, part (1)); on the small étale sites it is not, since
the base change of a scheme chart of `Y` is only an algebraic space étale over `X`. The point of
the spaces-étale site is `AlgebraicGeometry.Space.spacesEtaleSitePoint` and the comparison of its
stalk with the small-site stalk of Stacks 04JY is
`AlgebraicGeometry.Space.spacesEtaleSitePointStalkIso` composed with Stacks 04JZ.

The descent from the spaces-étale sites to the small étale sites is by uniqueness of adjoints
only. The comparison equivalences of Stacks 03G1 and
`AlgebraicGeometry.Space.smallToposMorphism_comparison` turn the three stalk isomorphisms into
isomorphisms of the corresponding skyscraper functors, whose composite is an isomorphism
`q_* ∘ f_* ≅ p_*` of right adjoints; conjugating it gives the isomorphism of left adjoints,
which is the statement.

## References

* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 05V1](https://stacks.math.columbia.edu/tag/05V1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The algebraic space over `S` represented by an object of the big fppf site. -/
private def representedSpace (t : BigFppfOver B S hS) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj t, isAlgebraicSpace_yoneda B S hS t⟩

/-- A section of an algebraic space over an object `t` of the big fppf site is a morphism of
algebraic spaces out of the one `t` represents. -/
private def representedSpaceHom (t : BigFppfOver B S hS) (Z : AlgebraicSpaces B S hS) :
    Z.1.obj (Opposite.op t) ≃ (representedSpace B S hS t ⟶ Z) where
  toFun a := ObjectProperty.homMk (yonedaEquiv.symm a)
  invFun g := yonedaEquiv g.hom
  left_inv a := yonedaEquiv.apply_symm_apply a
  right_inv g := by
    apply ObjectProperty.hom_ext
    exact yonedaEquiv.symm_apply_apply g.hom

/-- The identification of sections with morphisms is natural: the image of a section under a
morphism of algebraic spaces corresponds to the composite. -/
private theorem representedSpaceHom_comp (t : BigFppfOver B S hS)
    {Z W : AlgebraicSpaces B S hS} (g : Z ⟶ W) (a : Z.1.obj (Opposite.op t)) :
    representedSpaceHom B S hS t W (g.hom.app (Opposite.op t) a) =
      representedSpaceHom B S hS t Z a ≫ g := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm (g.hom.app (Opposite.op t) a) = yonedaEquiv.symm a ≫ g.hom
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Two composites of sections with morphisms of algebraic spaces agree exactly when the
corresponding sections agree. -/
private theorem representedSpaceHom_comp_eq_comp_iff (t : BigFppfOver B S hS)
    {Z Z' W : AlgebraicSpaces B S hS} (g : Z ⟶ W) (g' : Z' ⟶ W) (a : Z.1.obj (Opposite.op t))
    (a' : Z'.1.obj (Opposite.op t)) :
    representedSpaceHom B S hS t Z a ≫ g = representedSpaceHom B S hS t Z' a' ≫ g' ↔
      g.hom.app (Opposite.op t) a = g'.hom.app (Opposite.op t) a' := by
  rw [← representedSpaceHom_comp, ← representedSpaceHom_comp, Equiv.apply_eq_iff_eq]

variable {X Y : AlgebraicSpaces B S hS}

/-- Base change of algebraic spaces étale over `Y` along `f : X ⟶ Y` takes a lift of a geometric
point `x` of `X` into the base change of `V` to a lift of the image of `x` into `V`, by composing
with the cartesian projection. -/
def spacesBaseChangeFiberMap (f : X ⟶ Y) (x : GeometricPoint B S hS X.1) :
    (spacesBaseChange B S hS f).functor ⋙ spacesGeometricFiber x ⟶
      spacesGeometricFiber (geometricPointMap f.hom x) where
  app V := TypeCat.ofHom fun a =>
    ⟨((spacesBaseChange B S hS f).projection.app V).hom.app
      (Opposite.op x.val.siteObject) a.1, by
      have hw := congrArg (fun k => k.hom.app (Opposite.op x.val.siteObject) a.1)
        ((spacesBaseChange B S hS f).isPullback V).w
      exact hw.trans (congrArg (f.hom.app (Opposite.op x.val.siteObject)) a.2)⟩
  naturality {V W} g := by
    ext a
    exact Subtype.ext <| congrArg (fun k => k.hom.app (Opposite.op x.val.siteObject) a.1)
      ((spacesBaseChange B S hS f).projection.naturality g)

/-- The map on lifts induced by base change is bijective. -/
theorem spacesBaseChangeFiberMap_bijective (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)
    (V : SpacesEtale B S hS Y) :
    Function.Bijective ((spacesBaseChangeFiberMap B S hS f x).app V) := by
  have hp := (spacesBaseChange B S hS f).isPullback V
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine Subtype.ext ?_
    apply (representedSpaceHom B S hS x.val.siteObject _).injective
    apply hp.hom_ext
    · exact (representedSpaceHom_comp_eq_comp_iff B S hS _ _ _ _ _).2 (congrArg Subtype.val hab)
    · exact (representedSpaceHom_comp_eq_comp_iff B S hS _ _ _ _ _).2 (ha.trans hb.symm)
  · rintro ⟨b, hb⟩
    have h : representedSpaceHom B S hS x.val.siteObject
          ((SpacesEtale.toSpaces B S hS Y).obj V) b ≫ V.1.hom =
        representedSpaceHom B S hS x.val.siteObject X x.val.value ≫ f :=
      (representedSpaceHom_comp_eq_comp_iff B S hS _ _ _ _ _).2 hb
    obtain ⟨a, ha⟩ : ∃ a : ((SpacesEtale.toSpaces B S hS X).obj
        ((spacesBaseChange B S hS f).functor.obj V)).1.obj (Opposite.op x.val.siteObject),
        representedSpaceHom B S hS x.val.siteObject
            ((SpacesEtale.toSpaces B S hS X).obj
              ((spacesBaseChange B S hS f).functor.obj V)) a =
          hp.lift _ _ h :=
      ⟨_, Equiv.apply_symm_apply _ _⟩
    refine ⟨⟨a, ?_⟩, Subtype.ext ?_⟩
    · apply (representedSpaceHom B S hS x.val.siteObject X).injective
      exact (representedSpaceHom_comp B S hS x.val.siteObject
          ((spacesBaseChange B S hS f).functor.obj V).1.hom a).trans
        ((congrArg (fun k => k ≫ ((spacesBaseChange B S hS f).functor.obj V).1.hom) ha).trans
          (hp.lift_snd _ _ h))
    · apply (representedSpaceHom B S hS x.val.siteObject
        ((SpacesEtale.toSpaces B S hS Y).obj V)).injective
      exact (representedSpaceHom_comp B S hS x.val.siteObject
          ((spacesBaseChange B S hS f).projection.app V) a).trans
        ((congrArg (fun k => k ≫ (spacesBaseChange B S hS f).projection.app V) ha).trans
          (hp.lift_fst _ _ h))

/-- The fibre functor of a geometric point of `X` on the spaces-étale site, composed with base
change along `f`, is the fibre functor of the image geometric point of `Y`. -/
def spacesBaseChangeFiberIso (f : X ⟶ Y) (x : GeometricPoint B S hS X.1) :
    (spacesBaseChange B S hS f).functor ⋙ spacesGeometricFiber x ≅
      spacesGeometricFiber (geometricPointMap f.hom x) :=
  haveI (V : SpacesEtale B S hS Y) : IsIso ((spacesBaseChangeFiberMap B S hS f x).app V) :=
    (isIso_iff_bijective _).2 (spacesBaseChangeFiberMap_bijective B S hS f x V)
  haveI := NatIso.isIso_of_isIso_app (spacesBaseChangeFiberMap B S hS f x)
  asIso (spacesBaseChangeFiberMap B S hS f x)

end AlgebraicGeometry.Space

end
