/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/AlmostBlowUp/SupportedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.PropertiesOfSchemes.SupportedSections

/-!
# The ideal of sections supported on a subset

The sections of the structure sheaf whose germs vanish outside a subset $Z$ generate an ideal sheaf.
If $Z$ is closed, then a section of a module is supported on $Z$ if and only if its restriction to
the complement is zero.

## Main definitions

* `AlgebraicGeometry.supportedSectionsIdeal`: the ideal of sections supported on $Z$

## Main results

* `AlgebraicGeometry.supported_iff_restrict_eq_zero`: the sections supported on a closed subset

## References

* [Stacks Project, Tag 0EV6](https://stacks.math.columbia.edu/tag/0EV6)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The restriction of a section to a smaller open is zero if and only if its germs there are zero.
-/
lemma section_map_eq_zero_iff_germs {X : Scheme.{u}} (F : X.Modules)
    (U W : X.Opens) (hWU : W ≤ U) (s : Γ(F, U)) :
    F.presheaf.map (homOfLE hWU).op s = 0 ↔
      ∀ (x : X) (hx : x ∈ W),
        TopCat.Presheaf.germ F.presheaf U x (hWU hx) s = 0 := by
  refine ⟨fun hs x hx ↦ ?_, fun hs ↦
    TopCat.Presheaf.section_ext ⟨F.presheaf, F.isSheaf⟩ W _ 0 fun x hx ↦ ?_⟩
  · rw [← TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hWU) x hx s, hs, map_zero]
  · exact (TopCat.Presheaf.germ_res_apply F.presheaf (homOfLE hWU) x hx s).trans
      ((hs x hx).trans (map_zero _).symm)

/-- A section is supported on a closed subset if and only if its restriction to the complement is
zero. -/
lemma supported_iff_restrict_eq_zero {X : Scheme.{u}} (Z : Set X)
    (hZ : IsClosed Z) (F : X.Modules) (U : X.Opens) (s : Γ(F, U)) :
    s ∈ (Scheme.Modules.supportedSectionsSubmodule Z F).toSubmodule.obj (op U) ↔
      ((Scheme.Modules.restrictAdjunction
        (Scheme.Opens.ι (X := X) ⟨Zᶜ, hZ.isOpen_compl⟩)).unit.app F).app U s = 0 := by
  let V : X.Opens := ⟨Zᶜ, hZ.isOpen_compl⟩
  let j : V.toScheme ⟶ X := V.ι
  rw [Scheme.Modules.mem_supportedSectionsSubmodule_iff,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  let W : X.Opens := j ''ᵁ (j ⁻¹ᵁ U)
  have hW : W ≤ U := j.image_preimage_le U
  change (∀ (x : X) (hx : x ∈ U), x ∉ Z →
      TopCat.Presheaf.germ F.presheaf U x hx s = 0) ↔
    F.presheaf.map (homOfLE hW).op s = 0
  rw [section_map_eq_zero_iff_germs F U W hW s]
  have hWmem (x : X) : x ∈ W ↔ x ∈ U ∧ x ∉ Z := by
    change x ∈ Set.image j.base {y : V.toScheme | j.base y ∈ U} ↔ _
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by simpa [j] using hy, y.2⟩
    · exact fun ⟨hxU, hxZ⟩ ↦ ⟨⟨x, hxZ⟩, hxU, rfl⟩
  exact ⟨fun hs x hxW ↦ hs x ((hWmem x).1 hxW).1 ((hWmem x).1 hxW).2,
    fun hs x hxU hxZ ↦ hs x ((hWmem x).2 ⟨hxU, hxZ⟩)⟩

/-- The ideal sheaf of the sections of the structure sheaf supported on `Z`. -/
noncomputable def supportedSectionsIdeal {X : Scheme.{u}} (Z : Set X) :
    X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdeals fun U ↦
    (Scheme.Modules.supportedSectionsSubmodule Z
      (SheafOfModules.unit X.ringCatSheaf)).toSubmodule.obj (op U.1)

end AlgebraicGeometry
