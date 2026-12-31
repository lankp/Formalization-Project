/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BigEtaleSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite

/-!
# Fibre products of algebraic spaces étale over an algebraic space

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.instCreatesPullbacksInclusion`: the inclusion of the
  algebraic spaces étale over `X` into all algebraic spaces over `X` creates fibre products.

## References

* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- An algebraic space over `X` isomorphic to one étale over `X` is étale over `X`. -/
instance isEtaleOver_isClosedUnderIsomorphisms :
    (IsEtaleOver B S hS X).IsClosedUnderIsomorphisms where
  of_iso {U U'} e h := by
    have hinv : IsIso e.inv := inferInstanceAs (IsIso e.symm.hom)
    have hleft : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget X).map e.inv))
    have hhom : IsIso e.inv.left.hom :=
      inferInstanceAs (IsIso ((ObjectProperty.ι _).map e.inv.left))
    have hcomp : IsEtale B S hS (e.inv.left.hom ≫ U.hom.hom) :=
      isEtale_comp B S hS (isEtale_of_isIso B S hS e.inv.left.hom) h
    have hw : e.inv.left ≫ U.hom = U'.hom := Over.w e.inv
    have heq : e.inv.left.hom ≫ U.hom.hom = U'.hom.hom := congrArg (·.hom) hw
    change IsEtale B S hS U'.hom.hom
    exact heq ▸ hcomp

/-- The fibre product over `X` of two algebraic spaces étale over `X` is étale over `X`. -/
instance isEtaleOver_isClosedUnderLimitsOfShape_walkingCospan :
    (IsEtaleOver B S hS X).IsClosedUnderLimitsOfShape WalkingCospan := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨D, hD⟩
  have hpb : IsPullback ((limit.π D WalkingCospan.left).left)
      ((limit.π D WalkingCospan.right).left) ((D.map WalkingCospan.Hom.inl).left)
      ((D.map WalkingCospan.Hom.inr).left) :=
    IsPullback.of_isLimit_cone (isLimitOfPreserves (Over.forget X) (limit.isLimit D))
  have hinl : IsEtale B S hS ((D.map WalkingCospan.Hom.inl).left).hom :=
    isEtale_of_isEtale_over B S hS (D.obj WalkingCospan.left).left.property
      (D.obj WalkingCospan.one).left.property X.property _ _ _
      (hD WalkingCospan.left) (hD WalkingCospan.one)
      (by simpa only [ObjectProperty.FullSubcategory.comp_hom] using
        congrArg (fun k : _ ⟶ X ↦ k.hom) (Over.w (D.map WalkingCospan.Hom.inl)))
  have hright : IsEtale B S hS ((limit.π D WalkingCospan.right).left).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ hpb hinl
  have hw : (limit.π D WalkingCospan.right).left ≫ (D.obj WalkingCospan.right).hom =
      (limit D).hom := Over.w (limit.π D WalkingCospan.right)
  have hcomp := isEtale_comp B S hS hright (hD WalkingCospan.right)
  have heq : ((limit.π D WalkingCospan.right).left).hom ≫
      (D.obj WalkingCospan.right).hom.hom = (limit D).hom.hom := congrArg (·.hom) hw
  change IsEtale B S hS (limit D).hom.hom
  exact heq ▸ hcomp

namespace SpacesEtale

/-- The inclusion of the algebraic spaces étale over `X` into all algebraic spaces over `X` creates
fibre products. -/
noncomputable instance instCreatesPullbacksInclusion :
    CreatesLimitsOfShape WalkingCospan (inclusion B S hS X) :=
  inferInstanceAs (CreatesLimitsOfShape WalkingCospan (IsEtaleOver B S hS X).ι)

end SpacesEtale

end AlgebraicGeometry.Space

end
