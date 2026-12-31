/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePushforwardFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom

/-!
# Full faithfulness of the direct image on small étale sites

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces such that the base change of étale
charts along `f` is cover dense and locally full.

## Main definitions

* `AlgebraicGeometry.Space.fullyFaithfulSmallEtaleRestriction`: restriction along the base change of
  charts is fully faithful, with any coefficients.
* `AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforward`: the direct image of sheaves of sets
  is fully faithful.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace AlgebraicGeometry.Space

section Restriction

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- Let the base change of étale charts along `f : X ⟶ Y` be cover dense and locally full.
Restriction of `A`-valued sheaves along it is fully faithful. -/
def fullyFaithfulSmallEtaleRestriction (A : Type w) [Category.{v} A] (f : X ⟶ Y)
    (hf : yoneda.relativelyRepresentable f.hom)
    (hcd : (smallBaseChange B S hS f hf).IsCoverDense (SmallEtale.topology B S hS X.1))
    (hlf : (smallBaseChange B S hS f hf).IsLocallyFull (SmallEtale.topology B S hS X.1)) :
    letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
    ((smallBaseChange B S hS f hf).sheafPushforwardContinuous A
      (SmallEtale.topology B S hS Y.1) (SmallEtale.topology B S hS X.1)).FullyFaithful :=
  letI := (smallBaseChange_isMorphismOfSites B S hS f hf).toIsContinuous
  haveI := hcd
  haveI := hlf
  Functor.FullyFaithful.ofFullyFaithful _

/-- Let the base change of étale charts along `f : X ⟶ Y` be cover dense and locally full. The
direct image of small étale sheaves of sets along `f` is fully faithful. -/
def fullyFaithfulSmallEtalePushforward (f : X ⟶ Y) (hf : yoneda.relativelyRepresentable f.hom)
    (hcd : (smallBaseChange B S hS f hf).IsCoverDense (SmallEtale.topology B S hS X.1))
    (hlf : (smallBaseChange B S hS f hf).IsLocallyFull (SmallEtale.topology B S hS X.1)) :
    (smallToposMorphismTypeU B S hS f).pushforward.FullyFaithful :=
  Functor.FullyFaithful.ofIso
    (fullyFaithfulSmallEtaleRestriction B S hS (Type u) f hf hcd hlf)
    (smallEtaleRingedToposHomRepresentableIso B S hS f hf).symm

end Restriction

end AlgebraicGeometry.Space

end
