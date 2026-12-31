/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityAffineLocalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# The spectrum of a local ring of a scheme of the site

Let `V` be a scheme in the big fppf site of `S` and `v` a point of `V`.  The spectrum of the local
ring of `V` at `v` lies in the site.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.specStalk`: `Spec 𝒪_{V, v}` as an object of the site.
* `AlgebraicGeometry.BigFppfOver.specStalkTo`: the morphism `Spec 𝒪_{V, v} ⟶ V` of the site.
* `AlgebraicGeometry.BigFppfOver.specStalkClosedPoint`: the closed point of `Spec 𝒪_{V, v}`.

## Main results

* `AlgebraicGeometry.BigFppfOver.pointsToScheme_pointsMap_specStalkTo`: the closed point maps to
  `v`.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BigFppfOver

attribute [local instance] Space.pointTopology

/-- The spectrum of a local ring of a scheme of the site lies in the site. -/
theorem contains_spec_stalk (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    B.Contains (Spec (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v)) :=
  B.contains_of_mono (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v) V.left.property

/-- The spectrum of the local ring of a scheme `V` of the site at a point `v`, as an object of the
site. -/
noncomputable def specStalk (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) : BigFppfOver B S hS :=
  Over.mk ((B.inclusion.preimage (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v) :
    B.obj (contains_spec_stalk B S hS V v) ⟶ V.left) ≫ V.hom)

/-- The morphism `Spec 𝒪_{V, v} ⟶ V` of the site. -/
noncomputable def specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) : specStalk B S hS V v ⟶ V :=
  Over.homMk (B.inclusion.preimage (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v)) rfl

/-- The morphism of schemes that underlies `Spec 𝒪_{V, v} ⟶ V` is `Scheme.fromSpecStalk`. -/
theorem toScheme_map_specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    (BigFppfOver.toScheme B S hS).map (specStalkTo B S hS V v) =
      ((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v :=
  B.inclusion.map_preimage _

/-- The closed point of `Spec 𝒪_{V, v}`, as a point of the presheaf that it represents. -/
noncomputable def specStalkClosedPoint (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.points B S hS (yoneda.obj (specStalk B S hS V v)) :=
  (Space.pointsEquivScheme B S hS (specStalk B S hS V v)).symm
    (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v))

/-- The point of the scheme `Spec 𝒪_{V, v}` that underlies the closed point is the closed point of
the local ring. -/
@[simp]
theorem pointsToScheme_specStalkClosedPoint (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.pointsToScheme B S hS (specStalk B S hS V v)
        (specStalkClosedPoint B S hS V v) =
      IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) :=
  (Space.pointsEquivScheme B S hS (specStalk B S hS V v)).apply_symm_apply _

/-- The closed point of `Spec 𝒪_{V, v}` maps to `v`. -/
theorem pointsToScheme_pointsMap_specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.pointsToScheme B S hS V (Space.pointsMap B S hS
        (yoneda.obj (specStalk B S hS V v)) (yoneda.map (specStalkTo B S hS V v))
        (specStalkClosedPoint B S hS V v)) = v := by
  rw [Space.pointsToScheme_pointsMap_yoneda, toScheme_map_specStalkTo,
    pointsToScheme_specStalkClosedPoint]
  exact Scheme.fromSpecStalk_closedPoint

end BigFppfOver

end AlgebraicGeometry

end
