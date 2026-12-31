/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ModuleTypesUnderEquivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Sites.Abelian
import Preliminaries.ModulesOnSites.Colimits

/-!
# Finiteness conditions are invariant under isomorphism

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace DCAG.SheafOfModules.Intrinsic

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  [∀ U : C, HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
  [∀ U : C, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A sheaf of modules that is isomorphic to one of finite presentation is of finite presentation.
-/
theorem isFinitePresentation_of_iso {M N : _root_.SheafOfModules.{w} R} (e : M ≅ N)
    (hM : M.IsFinitePresentation) : N.IsFinitePresentation := by
  let _ : ∀ V : C, HasSheafify (J.over V) AddCommGrpCat.{w} :=
    fun _ ↦ AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  obtain ⟨q, hq⟩ := hM.exists_quasicoherentData
  have hfin : ∀ i, ((q.presentation i).ofIsIso
      ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom).IsFinite := fun i ↦ by
    have := hq.isFinite_presentation i
    infer_instance
  exact ⟨⟨{
    I := q.I
    X := q.X
    coversTop := q.coversTop
    presentation := fun i ↦ (q.presentation i).ofIsIso
      ((_root_.SheafOfModules.overFunctor R (q.X i)).mapIso e).hom }, ⟨hfin⟩⟩⟩

/-- A sheaf of modules that is isomorphic to one of finite type is of finite type. -/
theorem isFiniteType_of_iso {M N : _root_.SheafOfModules.{w} R} (e : M ≅ N)
    (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  have hfin : ∀ i : σ.I, ((σ.generators i).ofEpi
      ((_root_.SheafOfModules.overFunctor R (σ.X i)).map e.hom)).IsFiniteType := fun i ↦ by
    have := hσ.isFiniteType i
    infer_instance
  exact ⟨⟨{
    I := σ.I
    X := σ.X
    coversTop := σ.coversTop
    generators := fun i ↦
      (σ.generators i).ofEpi ((_root_.SheafOfModules.overFunctor R (σ.X i)).map e.hom) },
    ⟨hfin⟩⟩⟩

end DCAG.SheafOfModules.Intrinsic
