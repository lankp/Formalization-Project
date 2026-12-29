/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/ComparisonAndDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CompatibilityWithRestriction
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.Tags.StacksAttribute

/-!
# Stacks 01F1 part (1): the comparison itself, and its degree-zero normalization

Let `X` be a topological space, `R` a sheaf of rings on `X` and `U` an open of `X`.  The
cohomology of a sheaf of `R`-modules over `U` may be computed either by deriving the
module-valued sections functor and forgetting the module structure at the end, or by forgetting
the coefficient sheaf to a sheaf of abelian groups and deriving sections there.  Stacks 01F1
part (1) asserts that the two agree, naturally in the module sheaf and compatibly with
restriction to a smaller open.

`DCAG.Cohomology.ModuleComparison.canonicalSectionsForgetIso` is that comparison, built from
the canonical identification `rightDerivedEvaluationForgetIso` of the module-valued side with
the derived composite and from `ModuleSheafCohomology.sectionsComparisonIso`, the named — not
chosen — form of Stacks 03FD.  This file records the two remaining clauses of part (1) about
*that* object, so that all three clauses of part (1) speak about one comparison.

## Main results

* `rightDerivedSectionsForgetIso`: the comparison, in the shape of the statement of Stacks 01F1
  part (1).  It is `canonicalSectionsForgetIso` by definition, and
  `rightDerivedSectionsForgetIso_eq` records that.

The third clause, compatibility with restriction, is
`DCAG.Cohomology.ModuleComparison.canonicalSectionsForgetIso_naturality_open` in
`Preliminaries.CohomologyOfSheaves.ModuleComparison.CompatibilityWithRestriction`, and is
stated about the same object.

The last two sections of this file give *the canonical comparison in every degree* as an
explicit formula:

## Implementation notes

The degree-zero normalization is the composite of the normalizations of the two halves.  For
`rightDerivedEvaluationForgetIso` that is
`DCAG.Cohomology.DerivedCompTransport.rightDerivedCompIso_zero`, whose right-hand side is the
isomorphism `e : F ⋙ G ≅ H` through which the comparison is built; here `e` is
`evaluationCompForgetIso`, which is `Iso.refl` because module-valued sections followed by
forgetting *is* forgetting the coefficient sheaf followed by sections.  For
`ModuleSheafCohomology.sectionsComparisonIso` it is
`ModuleSheafCohomology.toRightDerivedZero_comp_sectionsComparisonIso`, which holds because the
comparison is the morphism of `δ`-functors normalized in degree zero.

Nothing here is a case split on the degree: unlike a comparison assembled from `Exists.choose`
in positive degree, `canonicalSectionsForgetIso` is one formula valid in every degree, and the
degree-zero normalization is a theorem about it rather than a consequence of how degree zero was
defined.

`ModuleSheafCohomology.comparisonIso`, out of which `canonicalSectionsForgetIso` is built, is in
positive degree `DeltaFunctor.IsUniversal.isoOfIso`, constructed by effacement induction, and
its only characterization is `ModuleSheafCohomology.comparisonIso_hom_eq`: it is *the* morphism
of `δ`-functors normalized in degree zero.  `comparisonIso_hom_eq_extMapComp` removes that
limitation by exhibiting a morphism of `δ`-functors with the right degree-zero component and an
explicit formula — the `Ext`-level map `e ↦ Ext.mk₀ b ∘ F(e)` of `extDeltaFunctorMapComp`.  Its
`δ`-compatibility is `Ext.mapExactFunctor_comp`, `Ext.mapExactFunctor_extClass` and
`Ext.comp_assoc`, because the connecting morphism of `extDeltaFunctor` is composition on the
right with the `Ext`-class of a short exact sequence; the degree-zero component is naturality of
`β` evaluated at the identity of `Y`, which is `extZeroIsoCoyoneda_inv_comp_extMapComp`.

The formula applies verbatim to `ModuleSheafCohomology.sectionsComparisonIso`, hence to
`canonicalSectionsForgetIso`, by instantiating `comparisonIso_hom_eq_extMapComp` at the
corepresentation data that `sectionsComparisonIso` uses.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace

universe u

namespace DCAG.Cohomology.ModuleComparison

open ModuleSheafCohomology

section Space

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Cohomology over an open subset `U`, computed by deriving module-valued sections and then
forgetting the module structure, agrees canonically and naturally with cohomology computed after
forgetting the coefficient sheaf to an abelian sheaf.

This is `canonicalSectionsForgetIso`, in the shape in which Stacks 01F1 part (1) states it; the
degree-zero normalization is `rightDerivedSectionsForgetIso_zero` and the compatibility with
restriction is `canonicalSectionsForgetIso_naturality_open`. -/
@[stacks 01F1 "part (1)"]
def rightDerivedSectionsForgetIso (n : ℕ) :
    (SheafOfModules.evaluation R (op U)).rightDerived n ⋙
        forget₂ (ModuleCat.{u} (R.obj.obj (op U))) AddCommGrpCat.{u} ≅
      SheafOfModules.toSheaf R ⋙
        ((sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
          (op U)).rightDerived n :=
  canonicalSectionsForgetIso R U n

end Space

end DCAG.Cohomology.ModuleComparison

end
