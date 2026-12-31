/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeCechAcyclic/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic.Polynomial.Basic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasquePushforwardVanishing
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.DerivedSectionsOfAPushforward
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.RelativeLeray.Basic
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import SchemeTheory.CohomologyOfSchemes.RelativeCech.Basic
public import SchemeTheory.CohomologyOfSchemes.RelativeCechComplex.Affine

/-!
# Acyclic direct images

## Main results

* `rightAcyclic_pushforward_obj_injective`: for morphisms `j : U ⟶ X` and `f : X ⟶ S` the direct
  image `j_* I` of an injective module is acyclic for `f_*`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01F6
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.RelativeCechAcyclic

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {U X S : Scheme.{u}}

/-- For morphisms `j : U ⟶ X` and `f : X ⟶ S` the direct image `j_* I` of an injective module is
acyclic for `f_*`. -/
theorem rightAcyclic_pushforward_obj_injective (j : U ⟶ X) (f : X ⟶ S) (I : U.Modules)
    (hI : Injective I) :
    (Scheme.Modules.pushforward f).rightAcyclic ((Scheme.Modules.pushforward j).obj I) :=
  @DCAG.RelativeLeray.rightAcyclic_modulePushforward_obj_injective.{u} _ _ _
    (DCAG.SchemeCohomology.hom j) (DCAG.SchemeCohomology.hom f) I hI

end DCAG.AlgebraicGeometry.RelativeCechAcyclic
