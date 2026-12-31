/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictCoextendScalarsComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.HomComplexAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsCoextension

/-!
# Restriction and coextension of scalars for complexes

## References

* [Stacks Project, Tag 0932](https://stacks.math.columbia.edu/tag/0932)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex.HomComplex

namespace DCAG.SheafOfModules.CoextendScalars

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {O O' : Sheaf J RingCat.{u}}

/-- Coextension of scalars is additive. -/
instance additive_coextendScalars (φ : O ⟶ O') :
    (coextendScalars.{u} φ).Additive :=
  (restrictScalarsCoextendScalarsAdjunction φ).right_adjoint_additive

/-- The complexes of morphisms from the restriction of scalars of `L` to `I` and from `L` to the
coextension of scalars of `I` are isomorphic. -/
def homComplexRestrictCoextendIso (φ : O ⟶ O')
    (L : CochainComplex (SheafOfModules.{u} O') ℤ)
    (I : CochainComplex (SheafOfModules.{u} O) ℤ) :
    CochainComplex.HomComplex
        (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj L) I ≅
      CochainComplex.HomComplex L
        (((coextendScalars.{u} φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  (restrictScalarsCoextendScalarsAdjunction φ).homComplexIso L I

end DCAG.SheafOfModules.CoextendScalars
