/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover

/-!
# Subobjects of a sheaf of modules form a small set

## References

* [Stacks Project, Tag 040B](https://stacks.math.columbia.edu/tag/040B)
-/

@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory

open scoped TensorProduct

namespace SheafOfModules

universe v v₁ u₁ u

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

section Subobject

variable {M : SheafOfModules.{v} R}

/-- A monomorphism of sheaves of modules is one of presheaves of modules. -/
instance mono_val {M₁ M₂ : SheafOfModules.{v} R} (f : M₁ ⟶ M₂) [Mono f] : Mono f.val :=
  inferInstanceAs (Mono ((forget R).map f))

/-- One subobject of a sheaf of modules is contained in another if and only if its sections are. -/
lemma mk_le_mk_iff_range_le {M₁ M₂ : SheafOfModules.{v} R} (f : M₁ ⟶ M) (g : M₂ ⟶ M)
    [Mono f] [Mono g] :
    Subobject.mk f ≤ Subobject.mk g ↔
      PresheafOfModules.Submodule.range f.val ≤ PresheafOfModules.Submodule.range g.val := by
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have h : (Subobject.ofMkLEMk f g hle).val ≫ g.val = f.val :=
      congrArg Hom.val (Subobject.ofMkLEMk_comp hle)
    rw [← h]
    exact PresheafOfModules.Submodule.range_comp_le _ _
  · exact Subobject.mk_le_mk_of_comm ((fullyFaithfulForget R).preimage
      (show M₁.val ⟶ M₂.val from PresheafOfModules.factorThru f.val g.val hle))
      ((forget R).map_injective (PresheafOfModules.factorThru_comp f.val g.val hle))

/-- The sections of a subobject, as a submodule of the presheaf of modules. -/
noncomputable def rangeSubmodule (P : Subobject M) : M.val.Submodule :=
  PresheafOfModules.Submodule.range P.arrow.val

/-- The order of subobjects is that of their sections. -/
lemma rangeSubmodule_le_iff {P Q : Subobject M} :
    rangeSubmodule P ≤ rangeSubmodule Q ↔ P ≤ Q := by
  conv_rhs => rw [← Subobject.mk_arrow P, ← Subobject.mk_arrow Q]
  exact (mk_le_mk_iff_range_le P.arrow Q.arrow).symm

/-- The subobjects of `M` embed in the submodules of its presheaf. -/
noncomputable def subobjectSubmodule (M : SheafOfModules.{v} R) :
    Subobject M ↪o M.val.Submodule :=
  .ofMapLEIff rangeSubmodule fun _ _ ↦ rangeSubmodule_le_iff

/-- The category of sheaves of modules is well-powered. -/
instance wellPowered : WellPowered.{max u₁ v} (SheafOfModules.{v} R) where
  subobject_small M := small_of_injective (subobjectSubmodule M).injective

end Subobject

end SheafOfModules
