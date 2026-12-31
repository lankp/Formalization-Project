/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/HigherDegree/ComplementSheafCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.Cohomology.ColimitsHigherDirect.CohomologyOfOpen
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.Schemes.Cohomology.Cech.StandardCoverCofinality
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import SchemeTheory.LocalCohomology.LowDegree.ExactSequence
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension

/-!
# Cohomology on the complement of a zero locus is local cohomology, shifted

Let `I` be a finitely generated ideal of a commutative ring `A`, let `Y = V(I)` and let
`U = Spec A \ Y`, viewed as an open subscheme of `Spec A`. This file proves the vanishing form of
Stacks 0DWR in degrees above zero:

`H^n(U, ℱ) = 0  ↔  H^{n+1}_Y(M) = 0`  for `n ≥ 1`,

where `ℱ` is a quasi-coherent module on `U` and `M` an `A`-module with `ℱ = M̃|U`, and `H^n(U, -)`
is the cohomology functor of Stacks 01E3 on the open subscheme. Every quasi-coherent module on
`U` is of that form, by Stacks 0DWR part (1), so the statement covers all of them.

The chain has four steps, each of them proved elsewhere:

1. Stacks 01E1 moves cohomology on the open subscheme `U` to cohomology over the open `U` of
   `Spec A` (`AlgebraicGeometry.cohomologyOverNatIsoRestriction`);
2. Stacks 01F1 replaces the abelian-group-valued cohomology functor of Stacks 01E3 by the
   module-valued right derived functor of sections
   (`DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso`);
3. Stacks 01EQ and Stacks 01ET compute those right derived functors by the Čech complex of the
   standard covering of `U` by the basic opens of a family of generators of `I`
   (`DCAG.LocalCohomology.cechCohomologyIsoCohomology` and
   `DCAG.LocalCohomology.derivedGlobalSectionsIsoRightDerived`);
4. Stacks 0A6R identifies the Čech cohomology of that covering with local cohomology, shifted by
   one (`DCAG.LocalCohomology.isZero_cechPlusHomology_iff_isZero_localCohomologyModule`).

## Main definitions

* `DCAG.LocalCohomology.hgroupRestrictIso` — Stacks 01E1 in the spelling of Stacks 01E3:
  cohomology of a restricted module on an open subscheme is cohomology over that open.

## Implementation notes

Everything is at module universe equal to the ring universe. That is forced by step 3: Stacks
01ET is available for `SheafOfModules.{u} 𝒪` only, as recorded in the implementation notes of
`StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CechSheafCohomology.lean`. The restriction
costs the intended consumer nothing: `DCAG.LocalCohomology.complementTilde` is the sheaf
`M̃|U` at an arbitrary module universe, but Stacks 0DWR part (1) produces its module in the
ring's universe (`DCAG.LocalCohomology.exists_module_iso_restrict_tilde`), and the vanishing
statement for `A`-modules in any universe is obtained from the one for `A` itself by the
descending induction of
`StacksFrontier/RingTheory/LocalCohomology/LongExactSequence/AllModules.lean`.

The comparison of step 3 depends on a chosen finite family of generators of `I`; since all four
steps are isomorphisms, and the statements below are vanishing statements, the choice is
invisible in the conclusion and is made inside the proofs.

`HasDerivedCategory.standard` is pinned as a local instance, as in every file of this
development.

No Stacks tag attribute is placed here: Stacks 0DWR has three parts and only its comparison in
positive degrees is below.

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
* [Stacks Project, Tag 01E1](https://stacks.math.columbia.edu/tag/01E1)
* [Stacks Project, Tag 01E3](https://stacks.math.columbia.edu/tag/01E3)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 0A6R](https://stacks.math.columbia.edu/tag/0A6R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage
open DCAG.Cohomology.CechSheaf DCAG.Cohomology.CechDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance] AddCommGrpCat.hasLimitsOfSize

universe u

namespace DCAG.LocalCohomology

/-! ### Cohomology on an open subscheme -/

/-- **Stacks 01E1 in the spelling of Stacks 01E3.** The cohomology of a module on a scheme over
an open `V`, in the sense of Stacks 01E3, is the cohomology of its restriction over the whole of
the open subscheme `V`.

This is `AlgebraicGeometry.cohomologyOverNatIsoRestriction`, read through two definitional
identifications: `DCAG.Cohomology.ModuleComparison.evaluationCompForgetIso` says that the
functor whose right derived functors `DCAG.Cohomology.Hfunctor` takes *is* module-valued
sections followed by the forgetful functor, and
`DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction` says
that Mathlib's restriction of modules to an open subscheme is the ringed-space restriction the
former is stated for. -/
def hgroupRestrictIso (X : Scheme.{u}) (V : X.Opens) (n : ℕ) (G : X.Modules) :
    Hgroup X.ringCatSheaf V n G ≅
      Hgroup (V : Scheme).ringCatSheaf ⊤ n ((Scheme.Modules.restrictFunctor V.ι).obj G) := by
  rw [DCAG.AlgebraicGeometry.SchemeHigherDirectImage.restrictFunctor_eq_moduleRestriction]
  exact (AlgebraicGeometry.cohomologyOverNatIsoRestriction
    (asRingSheafedSpace X.toRingedSpace) V n).app G

end DCAG.LocalCohomology

end
