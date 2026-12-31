/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IsIsoLocalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.StalkRestrictOpen

/-!
# Isomorphisms of sheaves of modules are local on the base

## References

* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {Y : TopCat.{u}}
  {O : CategoryTheory.Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}

/-- A morphism is an isomorphism if and only if its stalk maps are. -/
theorem isIso_iff_isIso_stalkMap {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N) :
    IsIso g ↔ ∀ y : Y, IsIso (stalkMap O y g) :=
  (isIso_iff_bijective_stalkMap g).trans
    (forall_congr' fun y ↦ (ConcreteCategory.isIso_iff_bijective (stalkMap O y g)).symm)

/-- If `g` is an isomorphism on an open subspace, then its stalk maps there are bijective. -/
theorem bijective_stalkMap_of_isIso_restrict {Z : TopCat.{u}} {f : Z ⟶ Y}
    (hf : IsOpenEmbedding f) {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N) (z : Z)
    (hg : IsIso ((DCAG.SheafOfModules.restrictSheafOfModules hf O).map g)) :
    Function.Bijective (stalkMap O (f z) g).hom := by
  have := hg
  have hT : Function.Bijective
      ((stalkFunctor (DCAG.SheafOfModules.restrictSheafOfRings hf O) z).map
        ((DCAG.SheafOfModules.restrictSheafOfModules hf O).map g)) :=
    ConcreteCategory.bijective_of_isIso _
  have ha : Function.Bijective (DCAG.SheafOfModules.restrictStalkAddIso hf O z M).hom :=
    ConcreteCategory.bijective_of_isIso _
  have hb : Function.Bijective (DCAG.SheafOfModules.restrictStalkAddIso hf O z N).hom :=
    ConcreteCategory.bijective_of_isIso _
  have key : ∀ m, (DCAG.SheafOfModules.restrictStalkAddIso hf O z N).hom
      ((stalkFunctor (DCAG.SheafOfModules.restrictSheafOfRings hf O) z).map
        ((DCAG.SheafOfModules.restrictSheafOfModules hf O).map g) m) =
      (stalkMap O (f z) g).hom
        ((DCAG.SheafOfModules.restrictStalkAddIso hf O z M).hom m) :=
    DCAG.SheafOfModules.restrictStalkAddIso_hom_stalkMap hf O z g
  refine ⟨fun a b hab ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := ha.surjective a
    obtain ⟨m', rfl⟩ := ha.surjective b
    exact congrArg _ (hT.injective (hb.injective ((key m).trans (hab.trans (key m').symm))))
  · obtain ⟨w, rfl⟩ := hb.surjective n
    obtain ⟨m, rfl⟩ := hT.surjective w
    exact ⟨(DCAG.SheafOfModules.restrictStalkAddIso hf O z M).hom m, (key m).symm⟩

/-- A morphism that is an isomorphism near each point is an isomorphism. -/
theorem isIso_of_forall_exists_isIso_restrict {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (h : ∀ y : Y, ∃ U : Opens Y, ∃ _ : y ∈ U,
      IsIso ((DCAG.SheafOfModules.restrictSheafOfModules U.isOpenEmbedding O).map g)) :
    IsIso g := by
  rw [isIso_iff_bijective_stalkMap]
  intro y
  obtain ⟨U, hy, hiso⟩ := h y
  exact bijective_stalkMap_of_isIso_restrict U.isOpenEmbedding g ⟨y, hy⟩ hiso

/-- A morphism that is an isomorphism on the members of an open covering is an isomorphism. -/
theorem isIso_of_isIso_restrict_of_iSup_eq_top {ι : Type*} (U : ι → Opens Y)
    (hU : ⨆ i, U i = ⊤) {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (h : ∀ i, IsIso ((DCAG.SheafOfModules.restrictSheafOfModules
      (U i).isOpenEmbedding O).map g)) :
    IsIso g := by
  refine isIso_of_forall_exists_isIso_restrict g fun y ↦ ?_
  have hy : y ∈ (⨆ i, U i : Opens Y) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  exact ⟨U i, hi, h i⟩

/-- A morphism that is bijective on sections over the open subsets of `U` is an isomorphism on `U`.
-/
theorem isIso_restrict_of_bijective_app (U : Opens Y) {M N : _root_.SheafOfModules.{u} O}
    (g : M ⟶ N) (h : ∀ V : Opens Y, V ≤ U → Function.Bijective (g.val.app (op V))) :
    IsIso ((DCAG.SheafOfModules.restrictSheafOfModules U.isOpenEmbedding O).map g) := by
  refine DCAG.SheafOfModulesEvaluation.isIso_of_forall_isIso_evaluation _ _ fun V ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  refine h ((Opens.isOpenEmbedding U).functor.obj V.unop) ?_
  rintro y ⟨⟨y, hy⟩, -, rfl⟩
  exact hy

/-- A morphism that is bijective on sections over the open subsets of the members of an open
covering is an isomorphism. -/
theorem isIso_of_bijective_app_of_iSup_eq_top {ι : Type*} (U : ι → Opens Y)
    (hU : ⨆ i, U i = ⊤) {M N : _root_.SheafOfModules.{u} O} (g : M ⟶ N)
    (h : ∀ (i : ι) (V : Opens Y), V ≤ U i → Function.Bijective (g.val.app (op V))) :
    IsIso g :=
  isIso_of_isIso_restrict_of_iSup_eq_top U hU g fun i ↦
    isIso_restrict_of_bijective_app (U i) g (h i)

end AlgebraicGeometry.SheafOfModules
