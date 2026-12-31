/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctionField/SectionsIntersectionStalks.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Sections of an integral scheme as an intersection of local rings

## Main results

* `AlgebraicGeometry.exists_germToFunctionField_eq_of_forall_mem_range`: on an integral scheme, a
  rational function that lies in the local ring of every point of a nonempty open `V` is a section
  over `V`.

## References

* [Stacks Project, Tag 0BD7](https://stacks.math.columbia.edu/tag/0BD7)
* [Stacks Project, Tag 0358](https://stacks.math.columbia.edu/tag/0358)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

/-- Let `X` be an integral scheme and `V` a nonempty open. A rational function that lies in the
local ring of every point of `V` is a section over `V`. -/
theorem exists_germToFunctionField_eq_of_forall_mem_range (X : Scheme.{u}) [IsIntegral X]
    (V : X.Opens) [Nonempty V] (z : X.functionField)
    (hz : ∀ x : V, ∃ a : X.presheaf.stalk x.1,
      algebraMap (X.presheaf.stalk x.1) X.functionField a = z) :
    ∃ a : Γ(X, V), X.germToFunctionField V a = z := by
  choose a ha using hz
  choose U hxU s hs using fun x : V ↦ X.presheaf.exists_germ_eq (a x)
  let W (x : V) : X.Opens := U x ⊓ V
  let t (x : V) : Γ(X, W x) := X.presheaf.map (homOfLE inf_le_left).op (s x)
  have hW (x : V) : genericPoint X ∈ W x :=
    ((genericPoint_spec X).mem_open_set_iff (W x).isOpen).mpr
      ⟨x.1, Set.mem_univ _, hxU x, x.2⟩
  have ht (x : V) : X.presheaf.germ (W x) (genericPoint X) (hW x) (t x) = z := by
    have : Nonempty (U x) := ⟨⟨x.1, hxU x⟩⟩
    rw [X.presheaf.germ_res_apply (homOfLE inf_le_left) (genericPoint X) (hW x) (s x), ← ha x,
      ← hs x]
    exact (X.algebraMap_germ_eq_germToFunctionField (hxU x) (s x)).symm
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W t := by
    intro x y
    refine germ_injective_of_isIntegral X (genericPoint X)
      (show genericPoint X ∈ W x ⊓ W y from ⟨hW x, hW y⟩) ?_
    rw [X.presheaf.germ_res_apply (Opens.infLELeft (W x) (W y)) (genericPoint X) ⟨hW x, hW y⟩,
      X.presheaf.germ_res_apply (Opens.infLERight (W x) (W y)) (genericPoint X) ⟨hW x, hW y⟩]
    exact (ht x).trans (ht y).symm
  obtain ⟨g, hg, -⟩ := X.sheaf.existsUnique_gluing' W V (fun x ↦ homOfLE inf_le_right)
    (fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩, hx⟩) t hcompat
  obtain ⟨x⟩ := ‹Nonempty V›
  exact ⟨g, (X.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint X) (hW x) g).symm.trans
    ((congrArg _ (hg x)).trans (ht x))⟩

end AlgebraicGeometry
