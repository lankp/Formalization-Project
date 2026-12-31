/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/DenseFibreShrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.MoreOnMorphisms.NowhereDenseGenericFibre

/-!
# An open which is dense in the generic fibre is dense in all nearby fibres

Let `f : X ⟶ Y` be of finite type onto an irreducible scheme and let `U ⊆ X` be an open subscheme
whose trace on the generic fibre is dense. Then the trace of `U` on the fibre over `y` is dense for
every `y` in a nonempty open subset of `Y`.

## Main results

* `AlgebraicGeometry.exists_open_dense_fiber_preimage`

## References

* [Stacks Project, Lemma 37.24.3 (Tag 054X)](https://stacks.math.columbia.edu/tag/054X)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The complement of an open set is nowhere dense exactly when that open set is dense. -/
theorem isNowhereDense_compl_iff {α : Type*} [TopologicalSpace α] {W : Set α}
    (hW : IsOpen W) : IsNowhereDense Wᶜ ↔ Dense W := by
  rw [hW.isClosed_compl.isNowhereDense_iff, interior_compl, Set.compl_empty_iff,
    dense_iff_closure_eq]

/-- An open subscheme whose trace on the generic fibre of a finite type morphism to a base
with a generic point is dense there has dense trace on every fibre over some nonempty open subset
of the base. -/
theorem exists_open_dense_fiber_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [QuasiCompact f] (U : X.Opens) (η : Y)
    (hη : IsGenericPoint η Set.univ)
    (hηU : Dense ((f.fiberι η ⁻¹ᵁ U : (f.fiber η).Opens) : Set ↥(f.fiber η))) :
    ∃ V : Set Y, IsOpen V ∧ V.Nonempty ∧
      ∀ y ∈ V, Dense ((f.fiberι y ⁻¹ᵁ U : (f.fiber y).Opens) : Set ↥(f.fiber y)) := by
  have key (y : Y) : IsNowhereDense (f.fiberι y ⁻¹' (U : Set X)ᶜ) ↔
      Dense ((f.fiberι y ⁻¹ᵁ U : (f.fiber y).Opens) : Set ↥(f.fiber y)) := by
    rw [Set.preimage_compl]
    exact isNowhereDense_compl_iff (U.2.preimage (f.fiberι y).continuous)
  obtain ⟨V, hVopen, hVne, hV⟩ := exists_open_isNowhereDense_fiber f (U : Set X)ᶜ
    U.2.isClosed_compl η hη ((key η).mpr hηU)
  exact ⟨V, hVopen, hVne, fun y hy ↦ (key y).mp (hV y hy)⟩

end AlgebraicGeometry
