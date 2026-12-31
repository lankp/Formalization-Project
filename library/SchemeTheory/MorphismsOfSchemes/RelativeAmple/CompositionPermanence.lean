/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeAmple/CompositionPermanence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.LocalOnBase

/-!
# Relative ampleness for the first factor of a composition

* `DCAG.RelativeAmpleCompositionPermanence.isRelativelyAmple_of_comp`: if `L` is ample relative to
  `f ≫ g` and `f` is quasi-compact, `L` is ample relative to `f`.

## References

* [Stacks Project, Tag 0C4L](https://stacks.math.columbia.edu/tag/0C4L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.Ample

universe u

namespace DCAG.RelativeAmpleCompositionPermanence

/-- **Stacks 0C4L.** Let `f : X ⟶ Y` and `g : Y ⟶ S` be morphisms of schemes with `f` quasi-compact.
An invertible module on `X` ample relative to `f ≫ g` is ample relative to `f`. -/
@[stacks 0C4L]
theorem isRelativelyAmple_of_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S) (L : X.Modules)
    [IsInvertibleModule X L] (hL : DCAG.RelativeAmple.IsRelativelyAmple (f ≫ g) L)
    (hf : QuasiCompact f) :
    DCAG.RelativeAmple.IsRelativelyAmple f L := by
  refine DCAG.RelativeAmpleLocalOnBase.isRelativelyAmple_of_forall_exists_isAmple f L hf fun y => ?_
  obtain ⟨-, ⟨U, hU, rfl⟩, hgyU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.base y)) isOpen_univ
  obtain ⟨-, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (a := y) hgyU (g ⁻¹ᵁ U).isOpen
  have := hf
  exact ⟨V, hV, hyV, DCAG.RelativeAmpleComposition.isAmple_preimage_of_le_preimage f g L
    (U := U) hVU hV.isCompact (hL.2 U hU)⟩

end DCAG.RelativeAmpleCompositionPermanence

end
