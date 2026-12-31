/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleInverseImageStalkAbelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleInverseImageStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleEssentiallySmall
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Mathlib.CategoryTheory.Limits.Final.Type
public import Mathlib.CategoryTheory.Sites.Point.Comap
public import Mathlib.FieldTheory.Galois.Profinite
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import SchemeTheory.EtaleCohomology.GaloisActionStalks.Basic
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.BaseChange
public import SchemeTheory.MoreOnFlatness.Etale.LiftAcrossClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The inverse image of abelian sheaves on the small étale site

Let $f : X → Y$ be a morphism of algebraic spaces over $S$. The direct image of abelian sheaves has
a left adjoint, on the sites of algebraic spaces étale over $X$ and $Y$ and, for representable $f$,
on the small étale sites. The two direct images agree under the equivalences of these sites.

## Main definitions

* `CategoryTheory.Limits.colimIsoOfFinalPrecomp`: the colimits of a diagram and of its restriction
  along a final functor are isomorphic, naturally in the diagram.
* `AlgebraicGeometry.Space.smallBaseChangePushforwardComparison`: the direct images on the two sites
  agree.

## Main results

* `AlgebraicGeometry.Space.isRightAdjoint_sheafPushforwardContinuous_smallBaseChange_addCommGrpCat`:
  the direct image of abelian sheaves on the small étale sites has a left adjoint.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 04K2](https://stacks.math.columbia.edu/tag/04K2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v w u

namespace CategoryTheory.Limits

/-- The colimit of a diagram $H ⋙ Φ ⋙ F$ for a final functor $H$ is the colimit of $Φ ⋙ F$,
naturally in $F$. -/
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

/-! ### The inverse image of abelian sheaves -/

section InverseImage

variable {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
  (hf : yoneda.relativelyRepresentable f.hom)

/-- Abelian presheaves on the algebraic spaces étale over $Y$ have left Kan extensions along base
change to $X$. -/
instance hasLeftKanExtension_spacesBaseChange_op
    (F : (SpacesEtale B S hS Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    (spacesBaseChange B S hS f).functor.op.HasLeftKanExtension F :=
  inferInstance

/-- The direct image of abelian sheaves along $f$ on the sites of algebraic spaces étale over $X$
and $Y$ has a left adjoint. -/
instance isRightAdjoint_sheafPushforwardContinuous_spacesBaseChange_addCommGrpCat :
    ((spacesBaseChange B S hS f).functor.sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).IsRightAdjoint :=
  letI : ∀ F : (SpacesEtale B S hS Y)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (spacesBaseChange B S hS f).functor.op.HasLeftKanExtension F := fun _ ↦ inferInstance
  inferInstance

/-- For representable $f$ the direct image of abelian sheaves on the small étale sites, along base
change of étale charts, has a left adjoint. -/
instance isRightAdjoint_sheafPushforwardContinuous_smallBaseChange_addCommGrpCat :
    letI := isContinuous_smallBaseChange B S hS f hf
    ((smallBaseChange B S hS f hf).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).IsRightAdjoint :=
  letI := isContinuous_smallBaseChange B S hS f hf
  letI : ∀ F : (SmallEtale B S hS Y.1)ᵒᵖ ⥤ AddCommGrpCat.{u + 1},
      (smallBaseChange B S hS f hf).op.HasLeftKanExtension F := fun _ ↦ inferInstance
  inferInstance

/-- For representable $f$ the direct image along base change of étale charts is the direct image on
the sites of algebraic spaces étale over $X$ and $Y$, for sheaves with values in any category. -/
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
    Functor.sheafPushforwardContinuousIso (smallBaseChangeComparison B S hS f hf) A
      (SmallEtale.topology B S hS Y.1) (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (comparisonFunctor B S hS Y)
      (spacesBaseChange B S hS f).functor A (SmallEtale.topology B S hS Y.1)
      (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)).symm

end InverseImage

end AlgebraicGeometry.Space

end
