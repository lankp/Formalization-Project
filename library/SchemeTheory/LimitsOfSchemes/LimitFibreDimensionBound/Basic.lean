/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitFibreDimensionBound/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.Topology.Dimension.Krull

/-!
# Fibre dimension and closed immersions

The local dimension of the fibre of a morphism does not grow on a closed subscheme of the source.

## Main results

* `AlgebraicGeometry.fiberDimensionAt_le_of_isClosedImmersion`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe v w u

namespace DCAG.AlgebraicGeometry.LimitFibreDimensionBound

/-! ### Local Krull dimension along an inducing map -/

/-- The local Krull dimension of a subspace at a point is at most that of the ambient space at its
image. -/
theorem topologicalKrullDimAt_le_of_isInducing {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {e : A → B} (he : Topology.IsInducing e) (a : A) :
    topologicalKrullDimAt A a ≤ topologicalKrullDimAt B (e a) := by
  refine le_iInf fun V ↦ ?_
  refine iInf_le_of_le ⟨e ⁻¹' V.1, V.2.1, V.2.2.preimage he.continuous⟩ ?_
  exact (he.restrictPreimage V.1).topologicalKrullDim_le

/-! ### Fibre dimension along a closed immersion over a base -/

section ClosedImmersion

variable {P Q T : Scheme.{u}}

/-- For a closed immersion `h : P ⟶ Q` and `q : Q ⟶ T`, the local dimension of the fibre of `h ≫ q`
at `z` is at most that of the fibre of `q` at `h z`. -/
theorem fiberDimensionAt_le_of_isClosedImmersion (h : P ⟶ Q) (q : Q ⟶ T)
    [IsClosedImmersion h] (p : P ⟶ T) (hcomp : h ≫ q = p) (z : P) :
    topologicalKrullDimAt (p.fiber (p z)) (p.asFiber z) ≤
      topologicalKrullDimAt (q.fiber (q (h z))) (q.asFiber (h z)) := by
  subst hcomp
  have hset : (h ≫ q) ⁻¹' {(h ≫ q) z} = h ⁻¹' (q ⁻¹' {q (h z)}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Scheme.Hom.comp_apply]
  have hz : z ∈ h ⁻¹' (q ⁻¹' {q (h z)}) := rfl
  calc topologicalKrullDimAt ((h ≫ q).fiber ((h ≫ q) z)) ((h ≫ q).asFiber z)
      = topologicalKrullDimAt ↥((h ≫ q) ⁻¹' {(h ≫ q) z}) ⟨z, rfl⟩ := by
        refine (topologicalKrullDimAt_eq_of_homeomorph
          ((h ≫ q).fiberHomeo ((h ≫ q) z)) ((h ≫ q).asFiber z)).trans ?_
        congr 1
        exact Subtype.ext ((h ≫ q).fiberι_asFiber z)
    _ = topologicalKrullDimAt ↥(h ⁻¹' (q ⁻¹' {q (h z)})) ⟨z, hz⟩ := by
        refine (topologicalKrullDimAt_eq_of_homeomorph (Homeomorph.setCongr hset)
          ⟨z, rfl⟩).trans ?_
        congr 1
    _ ≤ topologicalKrullDimAt ↥(q ⁻¹' {q (h z)}) ⟨h z, rfl⟩ := by
        refine le_trans (topologicalKrullDimAt_le_of_isInducing
          (h.isClosedEmbedding.isInducing.restrictPreimage (q ⁻¹' {q (h z)})) ⟨z, hz⟩)
          (le_of_eq ?_)
        congr 1
    _ = topologicalKrullDimAt (q.fiber (q (h z))) (q.asFiber (h z)) := by
        refine Eq.symm ?_
        refine (topologicalKrullDimAt_eq_of_homeomorph (q.fiberHomeo (q (h z)))
          (q.asFiber (h z))).trans ?_
        congr 1
        exact Subtype.ext (q.fiberι_asFiber (h z))

end ClosedImmersion

end DCAG.AlgebraicGeometry.LimitFibreDimensionBound
