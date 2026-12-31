/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/LocalProperties/CohenMacaulay.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.Descent.LocalProperties.SerreCondition
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local

/-!
# Being Cohen–Macaulay is local in the syntomic topology

`AlgebraicGeometry.isCohenMacaulay_isLocal_syntomic`: being Cohen–Macaulay, which includes being
locally Noetherian, is local for coverings by syntomic morphisms.

## References

* [Stacks Project, Tag 036B](https://stacks.math.columbia.edu/tag/036B)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- Being Cohen–Macaulay is local Noetherianity together with Serre's condition `(Sₖ)` for
every `k`. -/
private lemma isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk (X : Scheme.{u}) :
    IsCohenMacaulay X ↔
      ∀ k : ℕ, ∃ h : IsLocallyNoetherian X, @HasPropertySk X h k := by
  refine ⟨fun h k ↦ ?_, fun h ↦ ?_⟩
  · let : IsLocallyNoetherian X := h.isLocallyNoetherian
    exact ⟨inferInstance, (isCohenMacaulay_iff_forall_hasPropertySk X).mp h k⟩
  · let : IsLocallyNoetherian X := (h 0).choose
    exact (isCohenMacaulay_iff_forall_hasPropertySk X).mpr fun k ↦ (h k).choose_spec

/-- Being Cohen–Macaulay is local for syntomic coverings. -/
@[stacks 036B]
instance isCohenMacaulay_isLocal_syntomic :
    ObjectProperty.IsLocal (fun X : Scheme.{u} ↦ IsCohenMacaulay X)
      (Scheme.precoverage @Syntomic) where
  of_iso e h := (isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).2 fun k ↦
    (isLocallyNoetherian_and_hasPropertySk_isLocal_syntomic k).of_iso e
      ((isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).1 h k)
  component {_X _R} hR {_Y} f hf h :=
    (isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).2 fun k ↦
      (isLocallyNoetherian_and_hasPropertySk_isLocal_syntomic k).component hR f hf
        ((isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).1 h k)
  of_presieve hR h := (isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).2 fun k ↦
    (isLocallyNoetherian_and_hasPropertySk_isLocal_syntomic k).of_presieve hR
      fun _ _ hf ↦ (isCohenMacaulay_iff_forall_noetherian_and_hasPropertySk _).1 (h hf) k

end AlgebraicGeometry
