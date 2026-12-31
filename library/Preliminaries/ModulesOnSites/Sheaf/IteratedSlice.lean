/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IteratedSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree

/-!
# Sheaves of modules on an iterated localization

## References

* [Stacks Project, Tag 08FP](https://stacks.math.columbia.edu/tag/08FP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{w}) {U V : C} (f : V ⟶ U)

/-- The functor `C/V ⥤ (C/U)/(V ⟶ U)` is continuous. -/
instance isContinuous_iteratedSliceBackward :
    (Over.mk f).iteratedSliceBackward.IsContinuous (J.over V)
      ((J.over U).over (Over.mk f)) :=
  inferInstanceAs ((Over.mk f).iteratedSliceBackward.IsContinuous
    (J.over (Over.mk f).left) ((J.over U).over (Over.mk f)))

/-- The restriction of sheaves of modules on `(C/U)/(V ⟶ U)` to `C/V`. -/
def sliceBackward :
    SheafOfModules.{w} ((R.over U).over (Over.mk f)) ⥤ SheafOfModules.{w} (R.over V) :=
  SheafOfModules.pushforward (F := (Over.mk f).iteratedSliceBackward) (𝟙 _)

/-- `sliceBackward` is additive. -/
instance sliceBackward_additive : (sliceBackward R f).Additive :=
  inferInstanceAs (SheafOfModules.pushforward
    (F := (Over.mk f).iteratedSliceBackward) (𝟙 _)).Additive

/-- The restriction to `(C/U)/(V ⟶ U)` followed by `sliceBackward` is the restriction from `C/U` to
`C/V`. -/
def sliceBackwardIso :
    SheafOfModules.overFunctor.{w} (R.over U) (Over.mk f) ⋙ sliceBackward R f ≅
      SheafOfModules.overMap.{w} R f :=
  Iso.refl _

/-- `sliceBackwardIso` for complexes. -/
def sliceBackwardComplexIso :
    (SheafOfModules.overFunctor.{w} (R.over U) (Over.mk f)).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
      (sliceBackward R f).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (SheafOfModules.overMap.{w} R f).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (sliceBackwardIso R f) (ComplexShape.up ℤ)

/-- The restriction of complexes to `C/U` and then to `C/V` is that to `C/V`. -/
def overFunctorMapComplexIso :
    (SheafOfModules.overFunctor.{w} R U).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      (SheafOfModules.overMap.{w} R f).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      (SheafOfModules.overFunctor.{w} R V).mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (SheafOfModules.overFunctorMap.{w} R f)
    (ComplexShape.up ℤ)

end DCAG.SheafOfModules
