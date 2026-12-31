/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherentFrom/Affine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs

/-!
# Sheaves of modules which are locally zero

## Main results

* `AlgebraicGeometry.RingedSpace.isZero_of_restrictModules`: a sheaf of modules whose restrictions
  to the members of an open covering are zero is zero.
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u

namespace AlgebraicGeometry.RingedSpace

/-- A sheaf of modules on a ringed space is zero if its restrictions to the members of an open
covering are zero. -/
theorem isZero_of_restrictModules (X : RingedSpace.{u, u}) (M : OXMod.{u, u} X)
    {ι : Type*} (U : ι → Opens X.carrier) (hU : ∀ x : X.carrier, ∃ i, x ∈ U i)
    (hM : ∀ i, IsZero ((restrictModules.{u, u, u} X (U i)).obj M)) : IsZero M := by
  refine (IsZero.iff_id_eq_zero M).2 (SheafOfModules.hom_ext ?_)
  ext V s
  change s = 0
  apply (show TopCat.Presheaf.IsSheaf M.val.presheaf from M.isSheaf).section_ext
    (U := V) (s := s) (t := 0)
  intro x hx
  obtain ⟨i, hi⟩ := hU x
  refine ⟨V.unop ⊓ U i, inf_le_left, ⟨hx, hi⟩, ?_⟩
  have hW : (U i).isOpenEmbedding.functor.obj ((Opens.map (U i).inclusion').obj V.unop) =
      V.unop ⊓ U i := by
    ext y
    simp [Topology.IsOpenEmbedding.functor]
  have hZ : IsZero (M.val.obj (Opposite.op (V.unop ⊓ U i))) := by
    rw [← hW]
    exact (IsZero.iff_id_eq_zero _).2
      (congrArg (fun f : (restrictModules X (U i)).obj M ⟶ (restrictModules X (U i)).obj M ↦
        f.val.app (Opposite.op ((Opens.map (U i).inclusion').obj V.unop)))
        ((IsZero.iff_id_eq_zero _).1 (hM i)))
  exact @Subsingleton.elim _ (ModuleCat.isZero_iff_subsingleton.mp hZ) _ _

end AlgebraicGeometry.RingedSpace

end
