/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/ProjectiveCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Dominant.GenericPoints
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.Topology.Noetherian.GenericPointsDenseOpen
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stacks Tag 0BXV: the projective completion of a scheme of dimension at most one

[Stacks, Tag 0BXV] says that a separated scheme `X` of finite type over a field `k` with
`dim(X) ≤ 1` admits an open immersion `j : X ⟶ X̄` with

1. `X̄` H-projective over `k`, i.e. a closed subscheme of `ℙᵈ_k` for some `d`;
2. `j(X) ⊆ X̄` dense and scheme-theoretically dense;
3. `X̄ \ X = {x₁, …, xₙ}` a finite set of closed points of `X̄`.

## Implementation notes

H-projectivity is `AlgebraicGeometry.IsProjectiveMorphism`, clause (2) of [Stacks, Tag 01W8]: a
closed immersion into `AlgebraicGeometry.projectiveSpaceOver d S` over the base.

Scheme-theoretic density is `AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense` applied to
`AlgebraicGeometry.Scheme.Hom.opensRange` of the open immersion, and topological density is
`AlgebraicGeometry.IsDominant`.

Clause (3) is spelled as a pair: the complement of the range is finite, and every point outside
the range is closed.

## References

* [Stacks Project, Tag 0BXV](https://stacks.math.columbia.edu/tag/0BXV)
* [Stacks Project, Tag 0A25](https://stacks.math.columbia.edu/tag/0A25)
* [Stacks Project, Tag 01R7](https://stacks.math.columbia.edu/tag/01R7)
* [Stacks Project, Tag 01RG](https://stacks.math.columbia.edu/tag/01RG)
* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 09NZ](https://stacks.math.columbia.edu/tag/09NZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.CurveProjectiveCompletion

/-! ### Generic points and dense opens -/

/-- If `x ⤳ y` with `x ≠ y` in a T0 space, then `closure {y} < closure {x}` as irreducible closed
subsets. -/
theorem closureSingleton_lt_of_specializes {Z : Type*} [TopologicalSpace Z] [T0Space Z] {x y : Z}
    (hxy : x ⤳ y) (hne : x ≠ y) :
    IrreducibleCloseds.closureSingleton y < IrreducibleCloseds.closureSingleton x := by
  refine lt_of_le_of_ne ?_ ?_
  · rw [← SetLike.coe_subset_coe, IrreducibleCloseds.coe_closureSingleton,
      IrreducibleCloseds.coe_closureSingleton]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hxy)) isClosed_closure
  · intro heq
    have hclosures : closure ({y} : Set Z) = closure {x} := by
      simpa only [IrreducibleCloseds.coe_closureSingleton] using
        congrArg (fun C : IrreducibleCloseds Z => (C : Set Z)) heq
    have hyx : y ⤳ x := by
      rw [specializes_iff_mem_closure, hclosures]
      exact subset_closure rfl
    exact hne (hxy.antisymm hyx).eq

/-- In a quasi-sober T0 space, if `U` contains every generic point of an irreducible component,
then every point `z` is a specialization of some point of `U`. -/
theorem exists_specializes_mem_of_genericPoints_subset {Z : Type*} [TopologicalSpace Z]
    [T0Space Z] [QuasiSober Z] {U : Set Z} (hgeneric : genericPoints Z ⊆ U) (z : Z) :
    ∃ η : Z, η ⤳ z ∧ η ∈ U := by
  have hirr : IsIrreducible (irreducibleComponent z) := isIrreducible_irreducibleComponent
  refine ⟨hirr.genericPoint, ?_, hgeneric ?_⟩
  · exact (hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent).specializes
      mem_irreducibleComponent
  · change closure ({hirr.genericPoint} : Set Z) ∈ irreducibleComponents Z
    rw [(hirr.isGenericPoint_genericPoint isClosed_irreducibleComponent).def]
    exact irreducibleComponent_mem_irreducibleComponents z

/-- In a Noetherian quasi-sober T0 space of dimension at most one, the complement of an open
subset containing all the generic points is a finite set of closed points. -/
@[ega "II 7.4.3" "partial"]
theorem finite_compl_of_genericPoints_subset {Z : Type*} [TopologicalSpace Z] [T0Space Z]
    [QuasiSober Z] [NoetherianSpace Z] {U : Set Z} (hU : IsOpen U)
    (hdim : topologicalKrullDim Z ≤ 1) (hgeneric : genericPoints Z ⊆ U) :
    (Uᶜ).Finite ∧ ∀ z ∈ Uᶜ, IsClosed ({z} : Set Z) := by
  obtain ⟨S, hSfinite, hSclosed, hSirred, hScover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hU.isClosed_compl
  have hsingleton : ∀ C ∈ S, ∃ z, C = {z} := by
    intro C hC
    have hCirr : IsIrreducible C := hSirred C hC
    set η := hCirr.genericPoint
    have hηC : IsGenericPoint η C := hCirr.isGenericPoint_genericPoint (hSclosed C hC)
    have hnotU : η ∉ U := (hScover ▸ Set.mem_sUnion.mpr ⟨C, hC, hηC.mem⟩ : η ∈ Uᶜ)
    obtain ⟨ξ, hξη, hξU⟩ := exists_specializes_mem_of_genericPoints_subset hgeneric η
    have hξne : ξ ≠ η := fun h => hnotU (h ▸ hξU)
    have hEq : ∀ z ∈ C, z = η := by
      intro z hz
      by_contra hne
      have h01 := closureSingleton_lt_of_specializes (hηC.specializes hz) (Ne.symm hne)
      have h12 := closureSingleton_lt_of_specializes hξη hξne
      have hchain : (2 : WithBot ℕ∞) ≤ topologicalKrullDim Z := by
        unfold topologicalKrullDim Order.krullDim
        refine le_iSup_of_le
          (((RelSeries.singleton _ (IrreducibleCloseds.closureSingleton ξ)).cons
            (IrreducibleCloseds.closureSingleton η) h12).cons
              (IrreducibleCloseds.closureSingleton z) (by exact h01)) le_rfl
      exact absurd (hchain.trans hdim) (by norm_num)
    exact ⟨η, Set.eq_singleton_iff_unique_mem.mpr ⟨hηC.mem, hEq⟩⟩
  refine ⟨?_, ?_⟩
  · rw [hScover]
    refine hSfinite.sUnion fun C hC => ?_
    obtain ⟨z, rfl⟩ := hsingleton C hC
    exact Set.finite_singleton z
  · intro z hz
    obtain ⟨C, hC, hzC⟩ := Set.mem_sUnion.mp (hScover ▸ hz)
    obtain ⟨w, hw⟩ := hsingleton C hC
    rw [hw, Set.mem_singleton_iff] at hzC
    subst hzC
    exact hw ▸ hSclosed C hC

end DCAG.CurveProjectiveCompletion

end
