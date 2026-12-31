/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/LocallyPrincipal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Preliminaries.Topology.Dimension.Krull
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension of proper closed subsets

* `topologicalKrullDim_le_pred_of_ssubset`: a closed set properly contained in an
  irreducible set of dimension at most `n` has dimension at most `n - 1`.

## References

* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- If a closed set `V` properly contained in an irreducible set `C` has a chain of irreducible
closed subsets of length `n`, then `n + 1 ≤ dim C`. -/
public theorem succ_le_topologicalKrullDim_of_ssubset {T : Type*} [TopologicalSpace T]
    {V C : Set T} (hV : IsClosed V) (hCirr : IsIrreducible C) (hVC : V ⊂ C)
    (p : LTSeries (IrreducibleCloseds (↥V))) :
    ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim (↥C) := by
  have hincC : Topology.IsInducing (Set.inclusion hVC.le) :=
    (Topology.IsEmbedding.inclusion hVC.le).isInducing
  have : IrreducibleSpace (↥C) := isIrreducible_iff_irreducibleSpace.mp hCirr
  let F : IrreducibleCloseds (↥V) → IrreducibleCloseds (↥C) :=
    IrreducibleCloseds.map (Set.inclusion hVC.le) hincC.continuous
  have hF : StrictMono F := IrreducibleCloseds.map_strictMono_of_isInducing hincC
  let top : IrreducibleCloseds (↥C) :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ (↥C), isClosed_univ⟩
  have hVset : IsClosed {x : ↥C | (x : T) ∈ V} := hV.preimage continuous_subtype_val
  obtain ⟨c, hcC, hcV⟩ := Set.exists_of_ssubset hVC
  have hlt : F p.last < top := by
    refine lt_of_le_of_ne (fun x _ => Set.mem_univ x) fun h => ?_
    have hc : (⟨c, hcC⟩ : ↥C) ∈ (F p.last : Set (↥C)) := by rw [h]; exact Set.mem_univ _
    have hsub : (F p.last : Set (↥C)) ⊆ {x : ↥C | (x : T) ∈ V} := by
      refine (IsClosed.closure_subset_iff hVset).mpr ?_
      rintro _ ⟨w, -, rfl⟩
      exact w.2
    exact hcV (hsub hc)
  have hq := Order.LTSeries.length_le_krullDim ((p.map F hF).snoc top hlt)
  have hlen : ((p.map F hF).snoc top hlt).length = p.length + 1 := by
    simp [RelSeries.snoc, RelSeries.append, RelSeries.singleton]
  rw [hlen] at hq
  simpa [topologicalKrullDim] using hq

/-- A closed set properly contained in an irreducible set of dimension at most `n` has dimension at
most `n - 1`. -/
public theorem topologicalKrullDim_le_pred_of_ssubset {T : Type*} [TopologicalSpace T]
    {V C : Set T} (hV : IsClosed V) (hCirr : IsIrreducible C) (hVC : V ⊂ C) {n : ℕ}
    (hn : topologicalKrullDim (↥C) ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim (↥V) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim, Order.krullDim]
  refine iSup_le fun p => ?_
  have h := (succ_le_topologicalKrullDim_of_ssubset hV hCirr hVC p).trans hn
  have h2 : ((p.length + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp h
  have h' : p.length + 1 ≤ n := by exact_mod_cast h2
  have h'' : ((p.length : ℕ) : ℕ∞) ≤ ((n - 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.le_sub_one_of_lt (by lia : p.length < n)
  exact WithBot.coe_le_coe.mpr h''

end
