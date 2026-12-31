/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LeraySectionsCollapse/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
import Preliminaries.DerivedCategories.DerivedCategory.RightAcyclicComposition

/-!
# Sections of the direct image of an injective sheaf of modules

The direct image of an injective sheaf of modules is right acyclic for the sections over an open
set, with values in abelian groups.

## Main results

* `DCAG.LeraySections.rightAcyclic_secF_modulePushforward_obj`: for a morphism of ringed spaces.
* `DCAG.LeraySections.rightAcyclic_secF_schemePushforward_obj`: for a morphism of schemes.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.LeraySections

attribute [local instance] HasDerivedCategory.standard

-- This instance is found before the search that asks for injective terms of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- A sheaf of modules that is right acyclic for sections over $U$ with values in modules is right
acyclic for sections over $U$ with values in abelian groups. -/
theorem rightAcyclic_secF_of_rightAcyclic_evaluation {Z : Type u} [TopologicalSpace Z]
    (R : Sheaf (Opens.grothendieckTopology Z) RingCat.{u})
    [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} R)] (U : Opens Z) {M : SheafOfModules.{u} R}
    (hM : (_root_.SheafOfModules.evaluation R (op U)).rightAcyclic M) : (secF R U).rightAcyclic M :=
  Functor.rightAcyclic_of_exact_comp _ _ _
    (DCAG.Cohomology.ModuleComparison.evaluationCompForgetIso R U) hM

section Pushforward

-- Instance search finds these too slowly for the statements below.
attribute [local instance] _root_.DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian
  _root_.DCAG.SchemeCohomology.sheafOfModules_abelian
  _root_.DCAG.Cohomology.enoughInjectives_sheafOfModules_ringCatSheaf

/-- For a morphism $f : X \to Y$ of ringed spaces and an injective $\mathcal{O}_X$-module $I$, the
direct image $f_*I$ is right acyclic for $\Gamma(V, -)$ with values in abelian groups, for every
open set $V$ of $Y$. -/
theorem rightAcyclic_secF_modulePushforward_obj {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) (I : SheafOfModules.{u} (structureSheafRing X)) (hI : Injective I) :
    (secF (structureSheafRing Y) V).rightAcyclic ((modulePushforward f).obj I) :=
  rightAcyclic_secF_of_rightAcyclic_evaluation (structureSheafRing Y) V
    (DCAG.Cohomology.DerivedPushforwardSections.rightAcyclic_modulePushforward_obj f V I hI)

/-- For a morphism $f : X \to Y$ of schemes and an injective $\mathcal{O}_X$-module $I$, the direct
image $f_*I$ is right acyclic for $\Gamma(V, -)$ with values in abelian groups, for every open set
$V$ of $Y$. -/
theorem rightAcyclic_secF_schemePushforward_obj {X Y : Scheme.{u}} (f : X ⟶ Y)
    (V : Opens Y.carrier) (I : X.Modules) (hI : Injective I) :
    (secF Y.ringCatSheaf V).rightAcyclic ((Scheme.Modules.pushforward f).obj I) :=
  rightAcyclic_secF_modulePushforward_obj (DCAG.SchemeCohomology.hom f) V I hI

end Pushforward

end DCAG.LeraySections

end
