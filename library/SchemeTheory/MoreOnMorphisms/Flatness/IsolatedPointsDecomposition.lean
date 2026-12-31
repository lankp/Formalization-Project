/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/IsolatedPointsDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood

/-!
# Splitting off finitely many isolated points of a fibre by an étale base change

Let `f : X ⟶ S` be separated and locally of finite type and let `x₁, …, xₙ` be distinct isolated
points of one fibre of `f`. After an elementary étale base change of `S`, the source is the disjoint
union of open and closed subschemes `Vᵢ` and `W` such that `Vᵢ` is finite over the base with one
point over the distinguished point, which lies over `xᵢ` and has the same residue field, and no
point of `W` over the distinguished point lies over some `xᵢ`.

## References

* [Stacks Project, Lemma 37.41.2 (Tag 02LL)](https://stacks.math.columbia.edu/tag/02LL)
* [Stacks Project, Lemma 37.41.4 (Tag 02LN)](https://stacks.math.columbia.edu/tag/02LN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.Flatness

/-- A point isolated in its fibre has a preimage in the base change along an elementary étale
neighbourhood which lies over the distinguished point and is again isolated in its fibre. -/
lemma exists_isolated_point_pullback_of_elementary {X S : Scheme.{u}}
    (f : X ⟶ S) (s : S) (U : EtaleNeighborhood S s) (hU : U.IsElementary)
    (x : X) (hx : f x = s) (hxi : IsIsolatedPoint (f.asFiber x)) :
    ∃ y : ↑(pullback f U.toBase),
      pullback.fst f U.toBase y = x ∧ pullback.snd f U.toBase y = U.point ∧
      IsIsolatedPoint ((pullback.snd f U.toBase).asFiber y) := by
  obtain ⟨y, hyx, hyu⟩ :=
    Scheme.Pullback.exists_preimage_pullback x U.point (hx.trans U.map_point.symm)
  refine ⟨y, hyx, hyu, ?_⟩
  have : IsIso (U.toBase.residueFieldMap U.point) := U.isElementary_iff.1 hU
  let φ := baseChangeFiberMap f U.toBase U.point
  obtain ⟨a, rfl⟩ : y ∈ Set.range ((pullback.snd f U.toBase).fiberι U.point) := by
    rwa [Scheme.Hom.range_fiberι]
  have hφ : f.fiberι _ (φ a) = x := by
    rw [← hyx, ← Scheme.Hom.comp_apply, baseChangeFiberMap_comp_fiberι, Scheme.Hom.comp_apply]
  rw [← hφ, isIsolatedPoint_asFiber_fiberι_iff] at hxi
  rw [isIsolatedPoint_asFiber_fiberι_iff]
  have hset : φ ⁻¹' {φ a} = {a} := Set.ext fun _ ↦ φ.homeomorph.injective.eq_iff
  exact (hset ▸ hxi.preimage φ.continuous : IsOpen {a})

end DCAG.Flatness
