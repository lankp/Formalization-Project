/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOfModules.PullbackSections.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Global sections on a scheme with an open and closed point

## Main results

* `DCAG.Cohomology.AmpleH1.exists_sections_eval_eq_of_isClopen`: Let `X` be the disjoint union of
  the open sets `U` and `V`. A section over `U` extends to a global section that is zero on `V`.
* `DCAG.Cohomology.AmpleH1.exists_sections_nonvanishingLocus_eq_singleton`: Let `x` be an open and
  closed point. An invertible module has a global section that is nonzero exactly at `x`.
* `DCAG.Cohomology.AmpleH1.surjective_modulePullbackSection`: if the global sections of `P ⟶ i_* i^*
  P` are an epimorphism, then every global section of `i^* P` comes from one of `P`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules.TensorStalkRingedSpace (grpGerm ringStalk grpStalk)

universe u

namespace DCAG.Cohomology.AmpleH1

/-- Let `X` be the disjoint union of the open sets `U` and `V`.  A section over `U` extends to a
global section that is zero on `V`. -/
theorem exists_sections_eval_eq_of_isClopen {X : Scheme.{u}}
    (M : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    (U V : X.Opens) (hdisj : U ⊓ V = ⊥) (hcover : U ⊔ V = ⊤)
    (a : M.val.obj (op U)) :
    ∃ s : M.sections, s.eval (op U) = a ∧ s.eval (op V) = 0 := by
  classical
  let F : TopCat.Sheaf AddCommGrpCat.{u} X := ⟨M.val.presheaf, M.isSheaf⟩
  let W : Bool → X.Opens := fun b ↦ if b then U else V
  let t : ∀ b, F.obj.obj (op (W b)) := fun b ↦ by
    cases b
    · exact 0
    · exact a
  have hW : (⊤ : X.Opens) ≤ ⨆ b, W b := by
    rw [iSup_bool_eq]
    simpa [W, sup_comm] using le_of_eq hcover.symm
  have hempty : ∀ A : X.Opens, A = ⊥ → Subsingleton (F.obj.obj (op A)) := by
    rintro A rfl
    exact AddCommGrpCat.subsingleton_of_isZero (F.isTerminalOfEmpty).isZero
  have ht : TopCat.Presheaf.IsCompatible F.obj W t := by
    intro b c
    cases b <;> cases c <;> first
      | rfl
      | exact @Subsingleton.elim _ (hempty _ (by simpa [W, inf_comm] using hdisj)) _ _
  obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' W ⊤ (fun _ ↦ homOfLE le_top) hW t ht
  exact ⟨DCAG.SheafOfModules.sectionsOfTop M s, hs true, hs false⟩

/-- Let `x` be an open and closed point.  An invertible module has a global section that is nonzero
exactly at `x`. -/
theorem exists_sections_nonvanishingLocus_eq_singleton {X : Scheme.{u}}
    (L : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    [DCAG.SheafOfModules.IsInvertible X.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (x : X) (hopen : IsOpen ({x} : Set X)) (hclosed : IsClosed ({x} : Set X)) :
    ∃ s : L.sections,
      DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) L s = {x} := by
  classical
  obtain ⟨W, hxW, b, hb⟩ :=
    DCAG.SheafOfModules.exists_notMem_maximalIdeal_smul_top_of_isInvertible L x
  let U : X.Opens := ⟨{x}, hopen⟩
  let V : X.Opens := ⟨{x}ᶜ, hclosed.isOpen_compl⟩
  have hxU : x ∈ U := Set.mem_singleton x
  have hUW : U ≤ W := fun y hy ↦ Set.mem_singleton_iff.mp hy ▸ hxW
  obtain ⟨s, hsU, hsV⟩ := exists_sections_eval_eq_of_isClopen L U V
    (by ext y; simp [U, V]) (by ext y; simp [U, V])
    (L.val.map (homOfLE hUW).op b)
  have e : grpGerm X.toRingedSpace L.val x ⊤ (Opens.mem_top x) (s.eval (op ⊤))
      = grpGerm X.toRingedSpace L.val x W hxW b :=
    (DCAG.SheafOfModules.grpGerm_eval s x U hxU).symm.trans
      ((congrArg (grpGerm X.toRingedSpace L.val x U hxU) hsU).trans
        (DCAG.SheafOfModules.grpGerm_res (L := L) W U hUW x hxU b))
  have hkey : x ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) L s := by
    simp only [DCAG.SheafOfModules.nonvanishingLocus, Set.mem_ofPred_eq]
    exact e ▸ hb
  have hout : ∀ y ∈ DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) L s,
      y = x := by
    intro y hmem
    by_contra hyx
    simp only [DCAG.SheafOfModules.nonvanishingLocus, Set.mem_ofPred_eq] at hmem
    refine hmem ?_
    rw [← DCAG.SheafOfModules.grpGerm_eval s y V (show y ∈ V from hyx), hsV, map_zero]
    exact zero_mem _
  exact ⟨s, Set.eq_singleton_iff_unique_mem.mpr ⟨hkey, hout⟩⟩

/-- If the global sections of `P ⟶ i_* i^* P` are an epimorphism, then every global section of `i^*
P` comes from one of `P`. -/
theorem surjective_modulePullbackSection {Z X : Scheme.{u}} (i : Z ⟶ X)
    (P : _root_.SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf (X).sheaf)))
    (h : Epi ((moduleGlobalSections X).map
      ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction
        i.toLRSHom.toShHom).unit.app P))) :
    Function.Surjective (DCAG.SheafOfModules.modulePullbackSection i.toLRSHom P) := by
  intro t
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).mp h (t.eval (op ⊤))
  refine ⟨DCAG.SheafOfModules.sectionsOfTop P a, ?_⟩
  refine DCAG.SheafOfModules.sections_ext_of_eval_top _
    ((DCAG.SheafOfModules.modulePullbackSection_eval_top i.toLRSHom P
      (DCAG.SheafOfModules.sectionsOfTop P a)).trans ?_)
  rwa [DCAG.SheafOfModules.sectionsOfTop_eval_top P a]

end DCAG.Cohomology.AmpleH1

end
