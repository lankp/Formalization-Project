/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuasiCompactCoproductSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Spaces
public import Preliminaries.ModulesOnSites.Sites.QuasiCompact.ModuleSections

/-!
# Sections of direct sums over quasi-compact open sets

## Main results

* `DCAG.SheafOfModules.isQuasiCompactObject_of_isCompact`: a quasi-compact open set is a
  quasi-compact object of the site of open sets.
* `DCAG.SheafOfModules.preservesCoproducts_evaluation_of_isCompact`: the sections over a
  quasi-compact open set commute with direct sums of sheaves of modules.

## References

* [Stacks Project, Tag 01AI](https://stacks.math.columbia.edu/tag/01AI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w v u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{w}) {I : Type v}

/-- A quasi-compact open set is a quasi-compact object of the site of open sets. -/
theorem isQuasiCompactObject_of_isCompact (U : Opens X) (hU : IsCompact (U : Set X)) :
    (Opens.grothendieckTopology X).IsQuasiCompactObject U := by
  intro 𝒰 h𝒰
  obtain ⟨F, hF⟩ := hU.elim_finite_subcover (fun i ↦ (𝒰.X i : Set X))
    (fun i ↦ (𝒰.X i).isOpen) (by
      intro x hx
      change ∀ y ∈ U, ∃ (V : Opens X) (f : V ⟶ U), 𝒰.sieve₀ f ∧ y ∈ V at h𝒰
      obtain ⟨V, f, hf, hxV⟩ := h𝒰 x hx
      obtain ⟨i, g, hi⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
      exact Set.mem_iUnion.mpr ⟨i, g.le hxV⟩)
  refine ⟨𝒰.restrictIndex (fun i : F ↦ i.1),
    ⟨fun i ↦ i.1, fun _ ↦ 𝟙 _, fun _ ↦ Category.id_comp _⟩, ?_, ?_⟩
  · change ∀ x ∈ U, ∃ (V : Opens X) (f : V ⟶ U),
      (𝒰.restrictIndex (fun i : F ↦ i.1)).sieve₀ f ∧ x ∈ V
    intro x hx
    obtain ⟨i, hiF, hxi⟩ := Set.mem_iUnion₂.mp (hF hx)
    exact ⟨𝒰.X i, 𝒰.f i, (𝒰.restrictIndex (fun i : F ↦ i.1)).sieve₀_f ⟨i, hiF⟩, hxi⟩
  · exact (Set.toFinite F).subset (Set.range_subset_iff.2 fun j ↦ j.2)

/-- The sections over a quasi-compact open set commute with direct sums of sheaves of modules. -/
@[stacks 01AI]
theorem preservesCoproducts_evaluation_of_isCompact
    (U : Opens X) (hU : IsCompact (U : Set X)) :
    PreservesColimitsOfShape (Discrete I)
      (_root_.SheafOfModules.evaluation.{w} R (op U)) := by
  let G := CategoryTheory.forget₂ (ModuleCat.{max v w, w} (R.obj.obj (op U)))
    AddCommGrpCat.{max v w}
  let F := (_root_.SheafOfModules.evaluation.{w} R (op U)) ⋙
    ModuleCat.uliftFunctor.{v} (R.obj.obj (op U))
  have : ReflectsColimitsOfShape (Discrete I) G := by
    dsimp only [G]
    apply reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : PreservesColimitsOfShape (Discrete I) AddCommGrpCat.uliftFunctor.{v, w} :=
    ⟨inferInstance⟩
  have : PreservesColimitsOfShape (Discrete I) (F ⋙ G) := by
    change PreservesColimitsOfShape (Discrete I)
      ((_root_.SheafOfModules.toSheaf.{w} R ⋙
        (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj (op U)) ⋙
          AddCommGrpCat.uliftFunctor.{v, w})
    have : PreservesColimitsOfShape (Discrete I)
        (_root_.SheafOfModules.toSheaf.{w} R ⋙
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj (op U)) :=
      Sites.sheafOfModules_sections_preserves_coproducts
        (Opens.grothendieckTopology X) R U (isQuasiCompactObject_of_isCompact U hU) I
    infer_instance
  have : PreservesColimitsOfShape (Discrete I) F :=
    preservesColimitsOfShape_of_reflects_of_preserves (J := Discrete I) (F := F) (G := G)
  exact preservesColimitsOfShape_of_reflects_of_preserves
    (J := Discrete I) (F := _root_.SheafOfModules.evaluation.{w} R (op U))
    (G := ModuleCat.uliftFunctor.{v} (R.obj.obj (op U)))

end DCAG.SheafOfModules

end
