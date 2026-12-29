/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/FilteredColimits/GlobalCohomologyDimensionShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Preliminaries.CohomologyOnSites.FilteredColimits.SmallSiteAbelianInstances
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# The dimension-shift step for filtered colimits of global cohomology

Stacks 0GN3 asserts that, for a site carrying a set `S` of quasi-compact sheaves of sets with
enough covers, products and equalizers, the canonical map
`colim_λ H^p(C, F_λ) ⟶ H^p(C, colim_λ F_λ)` is an isomorphism for every filtered diagram of
abelian sheaves and every `p ≥ 0`. Its proof is an induction on `p`, and the induction *step* is
formal: it uses nothing about `S` beyond what the previous degree already gives. This file
isolates that step.

The step is the standard Grothendieck dévissage. Given a filtered diagram `F`, embed it in a
diagram `G` of *pointwise injective* objects, so that `0 → F → G → G/F → 0` is a short exact
sequence of diagrams. A δ-functor turns this into a long exact sequence, and in the commutative
ladder comparing the colimit of the long exact sequences with the long exact sequence of the
colimit, the two left-hand columns are isomorphisms by the previous degree while both rows are
exact and end in an epimorphism, because degree `n + 1` vanishes on the pointwise injective
middle term and — by hypothesis — on its colimit. The remaining column is therefore an
isomorphism too. Transporting this along the identification of the right derived functors of
global sections with `Ext` out of the constant sheaf `ℤ` gives the step for `H^{n+1}`.

So the content extracted here is: `(Vₙ)` plus "degree `n + 1` vanishes on filtered colimits of
pointwise injective diagrams" implies `(Vₙ₊₁)`. In the induction of Stacks 0GN3 the vanishing
hypothesis is what the set `S` is used to supply.

## Implementation notes

`globalSectionsRightDerivedIsoFunctorH` is the identification of the right derived functors of
global sections with the sheaf cohomology functor `CategoryTheory.Sheaf.functorH`, obtained from
the corepresentability of global sections by the constant sheaf on `ℤ`
(`ModuleSheafCohomology.globalSectionsRepresentation`).

`functorHIsoExtFunctorObj` records that `CategoryTheory.Sheaf.functorH` and the corresponding
`Abelian.extFunctorObj` are the *same* functor: it is `Iso.refl`, the two spellings being
definitionally but not reducibly equal.

The site, the coefficients and the diagram all live in one universe `u`, which is what makes global
sections corepresentable by a sheaf in the same universe.

## References

* [Stacks Project, Tag 0GN3](https://stacks.math.columbia.edu/tag/0GN3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Cohomology.ColimitsOfCohomology

attribute [local instance] ColimitsOfCohomology.enoughInjectives_sheaf_ab
  ColimitsOfCohomology.additive_globalSections_ab

/-- Commuting with a colimit transports along an isomorphism of functors. -/
public lemma isIso_colimit_post_of_iso
    {I A B : Type*} [Category* I] [Category* A] [Category* B]
    (F : I ⥤ A) [HasColimit F] [HasColimitsOfShape I B]
    {G H : A ⥤ B} (e : G ≅ H) [IsIso (colimit.post F G)] :
    IsIso (colimit.post F H) := by
  have := preservesColimit_of_isIso_post G F
  have := preservesColimit_of_natIso F e
  infer_instance

end DCAG.Cohomology.ColimitsOfCohomology

end
