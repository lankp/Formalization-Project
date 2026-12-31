/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessResolution/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.ClosedPushforward.Coherent

/-!
# Finite-dimensional cohomology on a closed subscheme

## Main results

* `AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_isClosedImmersion`: if the
  cohomology of every coherent module on a locally Noetherian scheme over a field is
  finite-dimensional, then so is that of every coherent module on a closed subscheme.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable {Z : Scheme.{u}}

/-- Let `i : Z ⟶ X` be a closed immersion of schemes over a field, `X` locally Noetherian.  If the
cohomology of every coherent module on `X` is finite-dimensional, then so is that of every coherent
module on `Z`. -/
theorem forall_finiteDimensional_cohomologyOverField_of_isClosedImmersion
    [IsLocallyNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
    (h : ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k f G n)) :
    ∀ G : Z.Modules, SheafOfModules.IsCoherent G →
      ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k (i ≫ f) G n) := by
  intro G hG n
  have := hG
  have hpush := h ((Scheme.Modules.pushforward i).obj G)
    (isCoherent_pushforward_of_isClosedImmersion i G) n
  exact Module.Finite.equiv
    (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k i f G n).toLinearEquiv.symm

end AlgebraicGeometry

end
