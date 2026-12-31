/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/QuasicoherentLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence

/-!
# Quasi-coherence is local

## Main results

* `DCAG.SheafOfModules.isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation`: a sheaf of
  modules is quasi-coherent if it has a global presentation on each member of a family of objects
  that covers the site.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v r m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- A sheaf of modules is quasi-coherent if it has a global presentation on each member of a family
of objects that covers the site. -/
theorem isQuasicoherentOnSite_of_coversTop_hasGlobalPresentation
    (M : SheafOfModules.{m} R) {I : Type*} {W : I → C} (hW : J.CoversTop W)
    (hP : ∀ i, (M.over (W i)).HasGlobalPresentation) :
    M.IsQuasicoherentOnSite := by
  classical
  refine ⟨fun U ↦ ⟨{f : Over U // Sieve.ofObjects W U f.hom}, fun a ↦ a.1.left,
    fun a ↦ a.1.hom, ?_, ?_⟩⟩
  · have hEq : Sieve.ofArrows (fun a : {f : Over U // Sieve.ofObjects W U f.hom} ↦ a.1.left)
        (fun a ↦ a.1.hom) = Sieve.ofObjects W U := by
      refine le_antisymm (fun Z g hg ↦ ?_) (fun Z g hg ↦ ?_)
      · obtain ⟨a, b, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
        exact (Sieve.ofObjects W U).downward_closed a.2 b
      · rw [Sieve.mem_ofArrows_iff]
        exact ⟨⟨Over.mk g, hg⟩, 𝟙 Z, by simp⟩
    rw [hEq]
    exact hW U
  · intro a
    obtain ⟨i, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff W a.1.hom).mp a.2
    exact hasGlobalPresentation_overMap M b (hP i)

end DCAG.SheafOfModules

end
