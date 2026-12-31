/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FieldSituation/FlatPullbackVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules and
proofs.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import Preliminaries.CommutativeAlgebra.Length.FlatLocalHom
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.Varieties.TwistedSheaf.Dimension
public import SchemeTheory.Varieties.Defs.Basic

/-!
# The dimension of a variety is finite

## Main results

* `AlgebraicGeometry.exists_topologicalKrullDim_eq_natCast_of_isVariety`: the dimension of a variety
  over a field is a natural number.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
* [Stacks Project, Tag 020D](https://stacks.math.columbia.edu/tag/020D)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The dimension of a variety -/

/-- **The dimension of a variety is a natural number.** It is not `⊥` because a variety is
nonempty, being integral, and not `⊤` because a scheme quasi-compact and locally of finite type
over a field has finite dimension. -/
theorem exists_topologicalKrullDim_eq_natCast_of_isVariety (k : Type u) [Field k]
    {X : Scheme.{u}} (sX : X ⟶ Spec (.of k)) [IsVariety k sX] :
    ∃ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace sX
  have hne : topologicalKrullDim X ≠ ⊤ :=
    topologicalKrullDim_ne_top_of_locallyOfFiniteType k sX
  have hnn : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X :=
    have : Nonempty (IrreducibleCloseds X) :=
      ⟨⟨closure {Classical.arbitrary X}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    Order.krullDim_nonneg
  have hbot : topologicalKrullDim X ≠ ⊥ := fun hb => by simp [hb] at hnn
  obtain ⟨y, hy⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hytop : y ≠ ⊤ := by
    intro ht
    apply hne
    exact hy.symm.trans (congrArg WithBot.some ht)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hytop
  exact ⟨n, hy.symm.trans (congrArg WithBot.some hn.symm)⟩

end AlgebraicGeometry

end
