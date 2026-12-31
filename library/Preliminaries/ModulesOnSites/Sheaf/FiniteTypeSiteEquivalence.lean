/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FiniteTypeSiteEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.Sheaf.SiteEquivalenceTransport
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Finite type along an equivalence of ringed sites

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w m

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {C' : Type u} [Category.{v} C']
  {J : GrothendieckTopology C} {J' : GrothendieckTopology C'}

/-- The left adjoint of a continuous functor is cocontinuous. -/
private theorem isCocontinuous_of_adjunction {D : Type u} [Category.{v} D]
    {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    [G.IsContinuous K J] : F.IsCocontinuous J K :=
  (adj.isCocontinuous_iff_coverPreserving J K).2 (CoverPreserving.of_isContinuous _ _ _)

/-- The inverse of an equivalence that is continuous in both directions is a dense subsite. -/
theorem isDenseSubsite_inverse_of_isContinuous (e : C' ≌ C)
    [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J'] :
    e.inverse.IsDenseSubsite J J' :=
  have : e.inverse.IsCocontinuous J J' :=
    isCocontinuous_of_adjunction (G := e.functor) e.symm.toAdjunction
  have : e.functor.IsCocontinuous J' J := isCocontinuous_of_adjunction e.toAdjunction
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous J' J e

/-- If a sheaf of modules is of finite type, then so is its direct image along an equivalence of
sites. -/
theorem isFiniteType_reindex (e : C' ≌ C) [e.functor.IsContinuous J' J]
    [e.inverse.IsContinuous J J'] (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{m} R)
    (h : PresheafOfModules.IsFiniteType J M.val) :
    PresheafOfModules.IsFiniteType J'
      ((reindexEquivalence.{w, m} (J' := J') e R).functor.obj M).val := by
  have : e.functor.IsCocontinuous J' J := isCocontinuous_of_adjunction e.toAdjunction
  obtain ⟨I, U, hU, hgen⟩ := h.exists_generators
  refine ⟨⟨I, fun i ↦ e.inverse.obj (U i), fun V' ↦ ?_, fun i ↦ ?_⟩⟩
  · refine J'.superset_covering ?_ (e.functor.cover_lift J' J (hU (e.functor.obj V')))
    rintro W g ⟨i, ⟨a⟩⟩
    exact ⟨i, ⟨(e.unitIso.app W).hom ≫ e.inverse.map a⟩⟩
  · obtain ⟨n, s, hs⟩ := hgen i
    refine ⟨n, fun k ↦ M.val.map (e.counit.app (U i)).op (s k), fun V' f t ↦ ?_⟩
    obtain ⟨S, hS, hloc⟩ := hs (e.functor.obj V') (e.functor.map f ≫ e.counit.app (U i)) t
    refine ⟨S.functorPullback e.functor, e.functor.cover_lift J' J hS, fun W' g hg ↦ ?_⟩
    obtain ⟨a, ha⟩ := hloc (e.functor.obj W') (e.functor.map g) hg
    refine ⟨a, Eq.trans ?_ ha⟩
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change a k • M.val.map (e.functor.map (g ≫ f)).op (M.val.map (e.counit.app (U i)).op (s k)) =
      a k • M.val.map (e.functor.map g ≫ e.functor.map f ≫ e.counit.app (U i)).op (s k)
    congr 1
    rw [← PresheafOfModules.map_comp_apply, ← op_comp, Functor.map_comp, Category.assoc]

end DCAG.SheafOfModules
