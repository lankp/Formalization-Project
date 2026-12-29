/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-!
# Vanishing `H¹` makes global sections surjective

[Stacks, Tag 0B5P] uses its cohomological hypothesis exactly once, and in one shape: from a short
exact sequence `0 → A → B → C → 0` of `𝒪_X`-modules with `H¹(X, A) = 0`, the map on global
sections `Γ(X, B) → Γ(X, C)` is surjective, so that a prescribed section of `C` can be lifted to
`B`. That implication was not available.

What was available is its two halves, separately. `CategoryTheory.DeltaFunctor` — the long exact
cohomology sequence, [Stacks, Tag 010Q] — carries `exact_δ₁`, the exactness of
`Fⁿ(X₂) → Fⁿ(X₃) → Fⁿ⁺¹(X₁)`, but only its two *dual* consequences are drawn there
(`epi_δ_of_map_f_eq_zero`, `mono_δ_of_map_g_eq_zero`); and
`DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives` builds a δ-functor out of any
additive functor from a category with enough injectives, but had never been instantiated at
`SheafOfModules.evaluation`.

This file draws the consequence and performs the instantiation, at the sections functor
`SheafOfModules.evaluation X.ringCatSheaf (op U)` of an open of a scheme — the functor whose
right derived functors the statement of Tag 0B5P is written with.

## Implementation notes

**Why the statements are at the `SheafOfModules.{u} X.ringCatSheaf` spelling and not at
`X.Modules`.** `AlgebraicGeometry.Scheme.Modules` is a semireducible `def` for
`SheafOfModules.{u} X.ringCatSheaf`, so the two carry category instances that are equal but not
syntactically identical, and an `Additive` instance supplied for one is not found for the other.
Writing `DeltaFunctor X.Modules _` as the type of `sectionsDeltaFunctor` makes the elaborator ask
for `(SheafOfModules.evaluation X.ringCatSheaf (op U)).Additive` at the `X.Modules` instance and
fail, with the local instance in scope. The unfolded spelling is used throughout; consumers
working with `X.Modules` reach these statements by definitional unfolding, which `exact` performs
and instance search does not.

**The two typeclass gaps, and how they are closed.** `EnoughInjectives` and
`HasInjectiveResolutions` for a scheme's sheaves of modules need no local instance at this pin:
Mathlib has `IsGrothendieckAbelian X.Modules` and
`CategoryTheory.IsGrothendieckAbelian.enoughInjectives`, and instance search traverses the chain
at both spellings. The two that are *not* instances are
`(SheafOfModules.evaluation X.ringCatSheaf (op U)).Additive`, supplied below by unfolding
`SheafOfModules.evaluation` into a composite of additive functors, and
`HasDerivedCategory`, supplied by `HasDerivedCategory.standard` as a local instance — the
δ-functor is built through the bounded-below derived category, which is the price recorded in
`library/Preliminaries/CohomologyOfSheaves/SectionsExact/Discharge.lean`.

**Degree zero.** `DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives_functor`
holds by `rfl`, so the δ-functor's degree-`n` part *is* `rightDerived n` and no transport is
needed in any degree; the only transport in the file is
`CategoryTheory.Functor.rightDerivedZeroIsoSelf`, which identifies degree zero with the sections
functor itself and whose one side condition — left exactness of sections — is already an instance
for `SheafOfModules.evaluation`.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AmpleCohomologicalCriterion

section Scheme

attribute [local instance] HasDerivedCategory.standard

/-- Module-valued sections over an open of a scheme are an additive functor. The instance is not
found without unfolding `SheafOfModules.evaluation` into the composite of the forgetful functor
to presheaves of modules with evaluation of presheaves. -/
instance evaluation_additive (X : Scheme.{u}) (U : Opens X.carrier) :
    (SheafOfModules.evaluation X.ringCatSheaf (op U)).Additive := by
  unfold SheafOfModules.evaluation
  infer_instance

end Scheme

end DCAG.AmpleCohomologicalCriterion

end
