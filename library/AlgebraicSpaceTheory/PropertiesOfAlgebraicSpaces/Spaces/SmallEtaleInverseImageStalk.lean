/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleSitePoint

/-!
# Geometric points of a base change of étale spaces

## Main definitions

* `AlgebraicGeometry.Space.spacesBaseChangeFiberMap`: the map from the lifts of a geometric point
  `x` to `X ×_Y V` to the lifts of its image to `V`.
* `AlgebraicGeometry.Space.spacesBaseChangeFiberIso`: the isomorphism of the functors of lifts of
  `x` to base changes and of lifts of its image.

## Main results

* `AlgebraicGeometry.Space.spacesBaseChangeFiberMap_bijective`: the lifts of `x` to `X ×_Y V` are
  the lifts of its image to `V`.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The sections of an algebraic space over `t` are the morphisms from the space of `t`. -/
private def representedSpaceHom (t : BigFppfOver B S hS) (Z : AlgebraicSpaces B S hS) :
    Z.1.obj (Opposite.op t) ≃ (yonedaSpace B S hS t ⟶ Z) where
  toFun a := ObjectProperty.homMk (yonedaEquiv.symm a)
  invFun g := yonedaEquiv g.hom
  left_inv a := yonedaEquiv.apply_symm_apply a
  right_inv g := by
    apply ObjectProperty.hom_ext
    exact yonedaEquiv.symm_apply_apply g.hom

/-- The bijection `representedSpaceHom` is natural. -/
private theorem representedSpaceHom_comp (t : BigFppfOver B S hS)
    {Z W : AlgebraicSpaces B S hS} (g : Z ⟶ W) (a : Z.1.obj (Opposite.op t)) :
    representedSpaceHom B S hS t W (g.hom.app (Opposite.op t) a) =
      representedSpaceHom B S hS t Z a ≫ g := by
  apply ObjectProperty.hom_ext
  change yonedaEquiv.symm (g.hom.app (Opposite.op t) a) = yonedaEquiv.symm a ≫ g.hom
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Two compositions with sections are equal if and only if the images of the sections are. -/
private theorem representedSpaceHom_comp_eq_comp_iff (t : BigFppfOver B S hS)
    {Z Z' W : AlgebraicSpaces B S hS} (g : Z ⟶ W) (g' : Z' ⟶ W) (a : Z.1.obj (Opposite.op t))
    (a' : Z'.1.obj (Opposite.op t)) :
    representedSpaceHom B S hS t Z a ≫ g = representedSpaceHom B S hS t Z' a' ≫ g' ↔
      g.hom.app (Opposite.op t) a = g'.hom.app (Opposite.op t) a' := by
  rw [← representedSpaceHom_comp, ← representedSpaceHom_comp, Equiv.apply_eq_iff_eq]

variable {X Y : AlgebraicSpaces B S hS}

/-- The map from the lifts of a geometric point `x` to `X ×_Y V` to the lifts of its image to `V`.
-/
def spacesBaseChangeFiberMap (f : X ⟶ Y) (x : GeometricPoint B S hS X.1) :
    (spacesBaseChange B S hS f).functor ⋙ spacesGeometricFiber x ⟶
      spacesGeometricFiber (geometricPointMap f.hom x) where
  app V := TypeCat.ofHom fun a ↦
    ⟨((spacesBaseChange B S hS f).projection.app V).hom.app
      (Opposite.op x.val.siteObject) a.1, by
      have hw := congrArg (fun k ↦ k.hom.app (Opposite.op x.val.siteObject) a.1)
        ((spacesBaseChange B S hS f).isPullback V).w
      exact hw.trans (congrArg (f.hom.app (Opposite.op x.val.siteObject)) a.2)⟩
  naturality {V W} g := by
    ext a
    exact Subtype.ext <| congrArg (fun k ↦ k.hom.app (Opposite.op x.val.siteObject) a.1)
      ((spacesBaseChange B S hS f).projection.naturality g)

/-- The lifts of `x` to `X ×_Y V` are the lifts of its image to `V`. -/
theorem spacesBaseChangeFiberMap_bijective (f : X ⟶ Y) (x : GeometricPoint B S hS X.1)
    (V : SpacesEtale B S hS Y) :
    Function.Bijective ((spacesBaseChangeFiberMap B S hS f x).app V) := by
  have hp := (spacesBaseChange B S hS f).isPullback V
  constructor
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    refine Subtype.ext ((representedSpaceHom B S hS x.val.siteObject _).injective
      (hp.hom_ext ?_ ?_))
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
          hp.lift _ _ h := ⟨_, Equiv.apply_symm_apply _ _⟩
    refine ⟨⟨a, ?_⟩, Subtype.ext ?_⟩
    · apply (representedSpaceHom B S hS x.val.siteObject X).injective
      exact (representedSpaceHom_comp B S hS x.val.siteObject
          ((spacesBaseChange B S hS f).functor.obj V).1.hom a).trans
        ((congrArg (fun k ↦ k ≫ ((spacesBaseChange B S hS f).functor.obj V).1.hom) ha).trans
          (hp.lift_snd _ _ h))
    · apply (representedSpaceHom B S hS x.val.siteObject
        ((SpacesEtale.toSpaces B S hS Y).obj V)).injective
      exact (representedSpaceHom_comp B S hS x.val.siteObject
          ((spacesBaseChange B S hS f).projection.app V) a).trans
        ((congrArg (fun k ↦ k ≫ (spacesBaseChange B S hS f).projection.app V) ha).trans
          (hp.lift_fst _ _ h))

/-- The isomorphism of the functors of lifts of `x` to base changes and of lifts of its image. -/
def spacesBaseChangeFiberIso (f : X ⟶ Y) (x : GeometricPoint B S hS X.1) :
    (spacesBaseChange B S hS f).functor ⋙ spacesGeometricFiber x ≅
      spacesGeometricFiber (geometricPointMap f.hom x) :=
  haveI (V : SpacesEtale B S hS Y) : IsIso ((spacesBaseChangeFiberMap B S hS f x).app V) :=
    (isIso_iff_bijective _).2 (spacesBaseChangeFiberMap_bijective B S hS f x V)
  haveI := NatIso.isIso_of_isIso_app (spacesBaseChangeFiberMap B S hS f x)
  asIso (spacesBaseChangeFiberMap B S hS f x)

end AlgebraicGeometry.Space

end
