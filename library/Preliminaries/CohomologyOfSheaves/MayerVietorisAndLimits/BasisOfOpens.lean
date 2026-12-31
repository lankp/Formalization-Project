/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/MayerVietorisAndLimits/InverseSystemsOnASpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# A basis of the topology and the site of opens

## Main results

* `TopologicalSpace.Opens.IsBasis.hasEnoughObjects`: every object of the site of opens is covered by
  members of a given basis of the topology.
-/

public section

open CategoryTheory

universe u

namespace TopologicalSpace.Opens.IsBasis

/-- Every open subset is covered by the members of a basis which it contains. -/
theorem hasEnoughObjects {X : Type u} [TopologicalSpace X] {B : Set (Opens X)}
    (hB : Opens.IsBasis B) : (Opens.grothendieckTopology X).HasEnoughObjects fun U ↦ U ∈ B := by
  intro U
  refine ⟨{V : Opens X // V ∈ B ∧ V ≤ U}, fun V ↦ V.1, fun V ↦ homOfLE V.2.2,
    (Opens.mem_grothendieckTopology X).2 fun x hx ↦ ?_, fun V ↦ V.2.1⟩
  obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 hB hx
  exact ⟨V, homOfLE hVU, (Sieve.mem_ofArrows_iff _ _ _).2 ⟨⟨V, hV, hVU⟩, 𝟙 V, by simp⟩, hxV⟩

end TopologicalSpace.Opens.IsBasis

end
