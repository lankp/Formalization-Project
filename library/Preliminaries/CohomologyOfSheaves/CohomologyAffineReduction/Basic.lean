/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyAffineReduction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative

/-!
# Direct images of modules on schemes and on ringed spaces

The direct image of modules along a morphism of schemes is by definition the direct image along the
morphism of the underlying ringed spaces.  So the results for ringed spaces hold for schemes.

## Main definitions

* `DCAG.SchemeCohomology.ringedSpace`: the ringed space underlying a scheme.
* `DCAG.SchemeCohomology.hom`: the morphism of ringed spaces underlying a morphism of schemes.

## Main results

* `DCAG.SchemeCohomology.rightAcyclic_schemePushforward_obj`: the direct image of an injective
  module is right acyclic for sections over an open set.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.SchemeCohomology

/-- The ringed space underlying a scheme.  It is reducible because the results for ringed spaces are
used for schemes without a comparison. -/
abbrev ringedSpace (X : Scheme.{u}) : RingedSpace.{u, u} :=
  X.toLocallyRingedSpace.toRingedSpace

/-- The morphism of ringed spaces underlying a morphism of schemes, reducible as `ringedSpace` is.
-/
abbrev hom {X Y : Scheme.{u}} (f : X ⟶ Y) : ringedSpace X ⟶ ringedSpace Y :=
  f.toLRSHom.toShHom

/-- The direct image of modules along a morphism of schemes is left exact. -/
instance pushforward_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (Scheme.Modules.pushforward f) :=
  inferInstanceAs (PreservesFiniteLimits (modulePushforward (hom f)))

/-- Modules on a scheme form an abelian category, stated for `SheafOfModules X.ringCatSheaf`. -/
local instance instAbelianSheafOfModules (X : Scheme.{u}) :
    Abelian (SheafOfModules.{u} X.ringCatSheaf) :=
  inferInstance

attribute [local instance] HasDerivedCategory.standard

-- This instance is found before the search that asks for injective terms of an unknown complex.
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- For a morphism $f : X \to Y$ of schemes and an injective $\mathcal{O}_X$-module $I$, the direct
image $f_*I$ is right acyclic for $\Gamma(V, -)$, for every open set $V$ of $Y$. -/
theorem rightAcyclic_schemePushforward_obj {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Opens Y.carrier)
    (I : X.Modules) (hI : Injective I) :
    (_root_.SheafOfModules.evaluation Y.ringCatSheaf (op V)).rightAcyclic
      ((Scheme.Modules.pushforward f).obj I) :=
  DCAG.Cohomology.DerivedPushforwardSections.rightAcyclic_modulePushforward_obj
    (hom f) V I hI

end DCAG.SchemeCohomology

end
