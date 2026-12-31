/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTrivialize/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Restriction

/-!
# Tubes around the fibres of a closed map

## Main results

* `DCAG.SheafOfModules.exists_isOpen_mem_preimage_subset`: an open set that contains a fibre of a
  closed map contains the preimage of a neighbourhood of the point.

## References

* [Stacks Project, Tag 0BUT](https://stacks.math.columbia.edu/tag/0BUT)
* [Stacks Project, Tag 0F20](https://stacks.math.columbia.edu/tag/0F20)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0C0T](https://stacks.math.columbia.edu/tag/0C0T)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.SheafOfModules

/-- If `f` is closed and the open set `U` contains the whole fibre of `f` over `y`, then `y` has a
neighbourhood whose preimage is contained in `U`. -/
theorem exists_isOpen_mem_preimage_subset {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f : α → β} (hf : IsClosedMap f) {U : Set α} (hU : IsOpen U) {y : β}
    (hy : f ⁻¹' {y} ⊆ U) :
    ∃ V : Set β, IsOpen V ∧ y ∈ V ∧ f ⁻¹' V ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ, (hf _ hU.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx (hy rfl)
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

end DCAG.SheafOfModules

end
