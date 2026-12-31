/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/RingedSiteComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.Tags.StacksAttribute

/-!
# Strictly perfect complexes on a ringed space and on its site of opens

Let `X` be a ringed space. A complex of `O_X`-modules is strictly perfect on `X` if and only if it
is strictly perfect on the ringed site of opens of `X`.

## Main results

* `AlgebraicGeometry.RingedSpace.isStrictlyPerfect_iff`: the comparison.

## References

* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
* [Stacks Project, Tag 08FL](https://stacks.math.columbia.edu/tag/08FL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect

universe u

namespace AlgebraicGeometry.RingedSpace

variable (X : RingedSpace.{u, u})

/-- An `O_X`-module is a direct summand of a finite free module on the ringed space `X` if and only
if it is one on its site of opens. -/
theorem isDirectSummandOfFiniteFree_iff (E : OXMod.{u, u} X) :
    StrictlyPerfect.IsDirectSummandOfFiniteFree E ↔
      _root_.IsDirectSummandOfFiniteFree (structureSheafOfRings X) E := by
  rw [isDirectSummandOfFiniteFree_iff_retract E,
    isDirectSummandOfFiniteFree_iff_free (structureSheafOfRings X) E]
  constructor
  · rintro ⟨n, ⟨ρ⟩⟩
    exact ⟨n, ρ.i ≫ (finiteFreeIsoFree X n).hom, (finiteFreeIsoFree X n).inv ≫ ρ.r, by
      rw [Category.assoc, Iso.hom_inv_id_assoc, ρ.retract]⟩
  · rintro ⟨n, i, r, hir⟩
    exact ⟨n, ⟨⟨i ≫ (finiteFreeIsoFree X n).inv, (finiteFreeIsoFree X n).hom ≫ r, by
      rw [Category.assoc, Iso.inv_hom_id_assoc, hir]⟩⟩⟩

/-- A complex of `O_X`-modules is strictly perfect on the ringed space `X` if and only if it is
strictly perfect on its site of opens. -/
theorem isStrictlyPerfect_iff (E : CochainComplex (OXMod.{u, u} X) ℤ) :
    StrictlyPerfect.IsStrictlyPerfect E ↔
      _root_.IsStrictlyPerfect (structureSheafOfRings X) E :=
  ⟨fun h ↦ ⟨h.bounded, fun i ↦ (isDirectSummandOfFiniteFree_iff X _).1 (h.directSummand i)⟩,
   fun h ↦ ⟨h.bounded, fun i ↦ (isDirectSummandOfFiniteFree_iff X _).2 (h.termDirectSummand i)⟩⟩

end AlgebraicGeometry.RingedSpace

end
