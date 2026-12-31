/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/BigSites/LeftKanExtensionExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Preliminaries.CohomologyOnSites.Sites.LeftKanExtensionOfFlatFunctors

/-!
# Left Kan extension along a flat functor is left exact

Unlike in Mathlib's `CategoryTheory.lan_preservesFiniteLimits_of_flat`, the categories and the
values may live in different universes. Instead the categories of costructured arrows are small.

## Main results

* `CategoryTheory.lan_preservesFiniteLimits_of_representablyFlat`
-/

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory

/-- Left Kan extension of set-valued presheaves along a representably flat functor preserves
finite limits. -/
theorem lan_preservesFiniteLimits_of_representablyFlat.{s₁, s₂, w, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {D : Type x₂} [Category.{s₂} D]
    (F : A ⥤ D) [RepresentablyFlat F]
    [∀ Y : Dᵒᵖ, Small.{w} (CostructuredArrow F.op Y)]
    [∀ Y : Dᵒᵖ, Small.{w + 1} (CostructuredArrow F.op Y)] :
    PreservesFiniteLimits (F.op.lan : (Aᵒᵖ ⥤ Type w) ⥤ Dᵒᵖ ⥤ Type w) := by
  apply preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{w}
  intro I _ _
  apply preservesLimitsOfShape_of_evaluation _ I
  intro Y
  have : IsFiltered (CostructuredArrow F.op Y) :=
    IsFiltered.of_equivalence (structuredArrowOpEquivalence F Y.unop)
  exact preservesLimitsOfShape_of_natIso
    (DCAG.Topology.lanCompEvaluationIsoColim (Type w) F.op Y).symm

end CategoryTheory
