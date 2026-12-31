/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleToposRingUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness

/-!
# The étale topoi with values in the universe of the schemes

The objects of the étale sites of an algebraic space live in `Type (u + 1)`, and the structure sheaf
takes values in `Type u`.  This file provides sheafification, the comparison of the two étale topoi
and the left adjoint of the direct image for sheaves with values in `Type u`.

## Main definitions

* `AlgebraicGeometry.Space.spacesEtaleChartBaseChange`: base change of étale charts of `Y` to
  algebraic spaces étale over `X`.

## Main results

* `AlgebraicGeometry.Space.locallySmall_spacesEtale`: the spaces-étale site is locally small.
* `AlgebraicGeometry.Space.hasSheafify_spacesEtale`: presheaves of sets on it have sheafifications.
* `AlgebraicGeometry.Space.isRightAdjoint_sheafPushforwardContinuous_spacesBaseChange`: the direct
  image of the spaces-étale topoi has a left adjoint.

## Implementation notes

The left Kan extension along base change on the spaces-étale sites need not exist in `Type u`.  The
one along `AlgebraicGeometry.Space.spacesEtaleChartBaseChange` does, since the small étale site is
essentially small.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Local smallness -/

attribute [instance] AlgebraicGeometry.locallySmall_presheaf_bigFppfOver

/-- The category of algebraic spaces over `S` is locally small. -/
instance locallySmall_algebraicSpaces : LocallySmall.{u} (AlgebraicSpaces B S hS) :=
  locallySmall_of_faithful
    (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦ IsAlgebraicSpace B S hS F))

/-- The spaces-étale site of an algebraic space is locally small. -/
instance locallySmall_spacesEtale (X : AlgebraicSpaces B S hS) :
    LocallySmall.{u} (SpacesEtale B S hS X) :=
  have : LocallySmall.{u} (Over X) := locallySmall_of_faithful (Over.forget X)
  locallySmall_of_faithful (SpacesEtale.inclusion B S hS X)

/-! ### The comparison of the topoi -/

/-- The comma categories of the comparison functor have limits of sets. -/
instance hasLimitsOfShape_structuredArrow_comparisonFunctor_op
    (X : AlgebraicSpaces B S hS) (W : (SpacesEtale B S hS X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow W (comparisonFunctor B S hS X).op) (Type u) :=
  have : EssentiallySmall.{u} (StructuredArrow W (comparisonFunctor B S hS X).op) :=
    inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- The comma categories of the comparison functor have limits of abelian groups. -/
instance hasLimitsOfShape_structuredArrow_comparisonFunctor_op_addCommGrp
    (X : AlgebraicSpaces B S hS) (W : (SpacesEtale B S hS X)ᵒᵖ) :
    HasLimitsOfShape (StructuredArrow W (comparisonFunctor B S hS X).op) AddCommGrpCat.{u} :=
  have : EssentiallySmall.{u} (StructuredArrow W (comparisonFunctor B S hS X).op) :=
    inferInstance
  hasLimitsOfShape_of_essentiallySmall _ _

/-- Presheaves of sets on the spaces-étale site have sheafifications. -/
instance hasSheafify_spacesEtale (X : AlgebraicSpaces B S hS) :
    HasSheafify (SpacesEtale.topology B S hS X) (Type u) :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence
    (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)
    (comparisonFunctor B S hS X)

/-! ### Base change of étale charts -/

/-- Base change along `f : X ⟶ Y`, as a functor from the étale charts of `Y` to the algebraic spaces
étale over `X`. -/
noncomputable def spacesEtaleChartBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    SmallEtale B S hS Y.1 ⥤ SpacesEtale B S hS X :=
  comparisonFunctor B S hS Y ⋙ (spacesBaseChange B S hS f).functor

/-- Base change of étale charts is continuous. -/
instance isContinuous_spacesEtaleChartBaseChange {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (spacesEtaleChartBaseChange B S hS f).IsContinuous
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) :=
  Functor.isContinuous_comp _ _ _ (SpacesEtale.topology B S hS Y) _

/-- The comma categories of base change of étale charts have colimits of sets. -/
instance hasColimitsOfShape_costructuredArrow_spacesEtaleChartBaseChange_op
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (W : (SpacesEtale B S hS X)ᵒᵖ) :
    HasColimitsOfShape
      (CostructuredArrow (spacesEtaleChartBaseChange B S hS f).op W) (Type u) :=
  have : EssentiallySmall.{u}
      (CostructuredArrow (spacesEtaleChartBaseChange B S hS f).op W) := inferInstance
  hasColimitsOfShape_of_essentiallySmall _ _

/-! ### The direct image -/

/-- Restriction along base change of étale charts is the direct image of the spaces-étale topoi
followed by restriction to charts. -/
theorem sheafPushforwardContinuous_spacesEtaleChartBaseChange
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) =
      (spacesEtaleChartBaseChange B S hS f).sheafPushforwardContinuous (Type u)
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) := rfl

/-- The direct image of sheaves of sets on the spaces-étale sites has a left adjoint. -/
instance isRightAdjoint_sheafPushforwardContinuous_spacesBaseChange
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).IsRightAdjoint := by
  set E := (comparisonFunctor B S hS Y).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) with hE
  set R := (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type u)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) with hR
  set T := (spacesEtaleChartBaseChange B S hS f).sheafPushforwardContinuous (Type u)
    (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) with hT
  have hcomp : R ⋙ E = T :=
    sheafPushforwardContinuous_spacesEtaleChartBaseChange B S hS f
  have hiso : T ⋙ E.asEquivalence.inverse ≅ R :=
    Functor.isoWhiskerRight (eqToIso hcomp.symm) E.asEquivalence.inverse ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft R E.asEquivalence.unitIso.symm ≪≫ Functor.rightUnitor _
  exact ((E.asEquivalence.toAdjunction.comp
    (Adjunction.ofIsRightAdjoint T)).ofNatIsoRight hiso).isRightAdjoint

end AlgebraicGeometry.Space

end
