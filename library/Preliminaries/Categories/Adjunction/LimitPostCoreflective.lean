/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/LimitPostCoreflective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# A fully faithful left adjoint and limits landing in its essential image

Let `L ⊣ R` with `L` fully faithful. The comparison `L (lim F) ⟶ lim (F ⋙ L)` is an isomorphism if
`lim (F ⋙ L)` lies in the essential image of `L` and `R` preserves this limit. -/

@[expose] public section

namespace CategoryTheory

open Limits

variable {C D J : Type*} [Category C] [Category D] [Category J] {L : C ⥤ D} {R : D ⥤ C}

/-- Let
`L ⊣ R` with `L` fully faithful, and let `F : J ⥤ C` have a limit such that `F ⋙ L` has a limit
preserved by `R`. If `lim (F ⋙ L)` lies in the essential image of `L`, the comparison
`L (lim F) ⟶ lim (F ⋙ L)` is an isomorphism. -/
theorem Adjunction.isIso_limit_post_of_mem_essImage (adj : L ⊣ R) [L.Full] [L.Faithful]
    (F : J ⥤ C) [HasLimit F] [HasLimit (F ⋙ L)] [PreservesLimit (F ⋙ L) R]
    (hmem : L.essImage (limit (F ⋙ L))) : IsIso (limit.post F L) := by
  have : IsIso (adj.counit.app (limit (F ⋙ L))) :=
    (adj.isIso_counit_app_iff_mem_essImage).mpr hmem
  let e : limit F ≅ limit ((F ⋙ L) ⋙ R) :=
    HasLimit.isoOfNatIso (F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.unit))
  have hφ : adj.homEquiv _ _ (limit.post F L) =
      e.hom ≫ (preservesLimitIso R (F ⋙ L)).inv := by
    rw [Iso.eq_comp_inv]
    ext j
    rw [Category.assoc, preservesLimitIso_hom_π, ← adj.homEquiv_naturality_right, limit.post_π,
      Adjunction.homEquiv_unit, HasLimit.isoOfNatIso_hom_π]
    simp
  have : IsIso (adj.homEquiv _ _ (limit.post F L)) := by rw [hφ]; infer_instance
  rw [← (adj.homEquiv _ _).symm_apply_apply (limit.post F L), Adjunction.homEquiv_counit]
  infer_instance

end CategoryTheory

end
