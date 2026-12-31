/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/SubsheafGlueProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.SubsheafRange

/-!
# Restrictions of the intersection of two submodules

Let `B` and `C` be submodules of a module `F` on a scheme.

## Main results

* `DCAG.AlgebraicGeometry.Subsheaf.isIso_restrict_inclusion_inf_left`: if `B` is contained in `C`
  over `W`, then the inclusion of the intersection in `B` is an isomorphism on `W`.
* `DCAG.AlgebraicGeometry.Subsheaf.isIso_restrict_inclusion_inf_right`: if `C` is contained in `B`
  over `V`, then the inclusion of the intersection in `C` is an isomorphism on `V`.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Subsheaf

variable {X : Scheme.{u}} {F : X.Modules}

/-- If `B` is contained in `C` over the opens of `W`, then the inclusion of their intersection in
`B` is an isomorphism on `W`. -/
lemma isIso_restrict_inclusion_inf_left {W : X.Opens} (B C : SheafOfModules.Submodule F)
    (h1 : ∀ T : X.Opens, T ≤ W → B.obj (op T) ≤ C.obj (op T)) :
    IsIso ((Scheme.Modules.restrictFunctor W.ι).map
      (inclusion (N := inter B C) (N' := B) (fun _ ↦ inf_le_left))) :=
  isIso_restrict_inclusion W _ fun _ hT ↦ (inter_obj_of_le_left W B C h1 hT).ge

/-- If `C` is contained in `B` over the opens of `V`, then the inclusion of their intersection in
`C` is an isomorphism on `V`. -/
lemma isIso_restrict_inclusion_inf_right {V : X.Opens} (B C : SheafOfModules.Submodule F)
    (h2 : ∀ T : X.Opens, T ≤ V → C.obj (op T) ≤ B.obj (op T)) :
    IsIso ((Scheme.Modules.restrictFunctor V.ι).map
      (inclusion (N := inter B C) (N' := C) (fun _ ↦ inf_le_right))) :=
  isIso_restrict_inclusion V _ fun _ hT ↦ (inter_obj_of_le_right V B C h2 hT).ge

end DCAG.AlgebraicGeometry.Subsheaf
