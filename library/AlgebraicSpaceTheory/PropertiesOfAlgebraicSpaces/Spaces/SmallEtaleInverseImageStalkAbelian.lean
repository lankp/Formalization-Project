/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageStalkAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Pullback
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.FiniteType
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Action.Continuous
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import SchemeTheory.EtaleCohomology.StalkIsomorphismCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import Preliminaries.CohomologyOnSites.LocallyQuasiCompact.ZariskiSite

/-!
# Stalks of the inverse image of abelian sheaves on the small étale site of an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over `S` whose underlying morphism of
presheaves is representable, and let `x` be a geometric point of `X`. The stalk at `x` of the
inverse image along `f` of an abelian sheaf on the small étale site of `Y` is the stalk of that
sheaf at the image geometric point `f ∘ x`, naturally in the sheaf. This is part (4) of Stacks
04K2 with coefficients in abelian groups rather than in sets.

## Implementation notes

Both stalk comparisons are instances of one fact: the fibre functor of a point of a site and
the geometric stalk are colimits of the same sections along two indexing categories, and the
comparison between the two indexings is initial. So each is
`CategoryTheory.Functor.Final.colimIso` whiskered into the common diagram, with no computation
on germs and hence no restriction on the coefficients; the `Type (u + 1)` versions they
generalize instead compare quotient colimits of sets by hand.

The inverse image itself is not treated on the small étale sites, where base change along `f`
is not representably flat for want of a terminal object — an algebraic space is not one of its
own scheme charts. It is treated on the spaces-étale sites, where the identity chart is
terminal (`AlgebraicGeometry.Space.SpacesEtale.isTerminal_idObj`) and base change therefore
preserves finite limits, so that Stacks 05V1 in the form of
`CategoryTheory.GrothendieckTopology.Point.sheafFiberComapIso` applies. The descent to the
small étale sites is by uniqueness of adjoints: restriction along the comparison functor of
Stacks 03G1 is an equivalence on sheaves with any coefficients, the comparison square of
Stacks 03G2, part (4), identifies the two direct images, and conjugating that identification
gives the corresponding identification of inverse images.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04JZ](https://stacks.math.columbia.edu/tag/04JZ)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
* [Stacks Project, Tag 05V1](https://stacks.math.columbia.edu/tag/05V1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v w u

namespace CategoryTheory.Limits

/-- Restricting a diagram along a final functor does not change its colimit, as an isomorphism
of functors on the diagrams themselves: the two indexings of the same sections compute the same
colimit. -/
@[sga "4 I 8.2.3" "more general"]
def colimIsoOfFinalPrecomp {I : Type*} [Category* I] {J : Type*} [Category* J]
    {C : Type*} [Category* C] {A : Type*} [Category* A] (Φ : J ⥤ C) (H : I ⥤ J) [H.Final]
    [HasColimitsOfShape I A] [HasColimitsOfShape J A] :
    (Functor.whiskeringLeft I C A).obj (H ⋙ Φ) ⋙ colim ≅
      (Functor.whiskeringLeft J C A).obj Φ ⋙ colim :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft J C A).obj Φ) (Functor.Final.colimIso H)

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The inverse image of abelian sheaves and its stalks -/

section InverseImage

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (hf : yoneda.relativelyRepresentable f.hom)

/-- Left Kan extensions of abelian presheaves along the opposite of spaces-étale base change
exist. Instance search finds each one but not the universally quantified family that
`CategoryTheory.Functor.lan` asks for, which this instance supplies. -/
instance hasLeftKanExtension_spacesBaseChange_op
    (F : (SpacesEtale B S hS Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (spacesBaseChange B S hS f).functor.op.HasLeftKanExtension F :=
  inferInstance

/-- Restriction of abelian sheaves along spaces-étale base change has a left adjoint, built from
left Kan extension and sheafification. -/
instance isRightAdjoint_sheafPushforwardContinuous_spacesBaseChange_addCommGrpCat :
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).IsRightAdjoint :=
  letI : ∀ F : (SpacesEtale B S hS Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (spacesBaseChange B S hS f).functor.op.HasLeftKanExtension F := fun _ => inferInstance
  inferInstance

/-- Restriction of abelian sheaves along base change of scheme charts has a left adjoint, built
from left Kan extension and sheafification. -/
instance isRightAdjoint_sheafPushforwardContinuous_smallBaseChange_addCommGrpCat :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((smallBaseChange B S hS f hf).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).IsRightAdjoint :=
  letI := isContinuous_smallBaseChange B S hS f hf
  letI : ∀ F : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (smallBaseChange B S hS f hf).op.HasLeftKanExtension F := fun _ => inferInstance
  inferInstance

/-- Direct-image comparison of the small and spaces-étale cartesian squares of Stacks 03G2,
part (4), for sheaves with coefficients in an arbitrary category: restriction along base change
of scheme charts, read through the comparison equivalences of Stacks 03G1, is restriction along
base change of étale algebraic spaces. -/
def smallBaseChangePushforwardComparison (A : Type v) [Category.{w} A] :
    letI := isContinuous_smallBaseChange B S hS f hf
    (comparisonFunctor B S hS X).sheafPushforwardContinuous A
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ⋙
      (smallBaseChange B S hS f hf).sheafPushforwardContinuous A
        (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1) ≅
    (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous A
        (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
      (comparisonFunctor B S hS Y).sheafPushforwardContinuous A
        (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS Y) :=
  letI := isContinuous_smallBaseChange B S hS f hf
  letI := Functor.isContinuous_comp (smallBaseChange B S hS f hf) (comparisonFunctor B S hS X)
    (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)
    (SpacesEtale.topology B S hS X)
  letI := Functor.isContinuous_comp (comparisonFunctor B S hS Y)
    (spacesBaseChange B S hS f).functor (SmallEtale.topology B S hS Y.1)
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.sheafPushforwardContinuousComp (smallBaseChange B S hS f hf)
      (comparisonFunctor B S hS X) A (SmallEtale.topology B S hS Y.1)
      (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X) ≪≫
    Functor.sheafPushforwardContinuousIso (smallBaseChange_comparison B S hS f hf) A
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (comparisonFunctor B S hS Y)
      (spacesBaseChange B S hS f).functor A (SmallEtale.topology B S hS Y.1)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).symm

end InverseImage

end AlgebraicGeometry.Space

end
