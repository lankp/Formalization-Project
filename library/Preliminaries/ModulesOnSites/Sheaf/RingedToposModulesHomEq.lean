/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposModulesHomEq.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic

/-!
# The two forms of a morphism of ringed topoi for modules agree

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.RingedToposModules

universe v u w v' u' w'

namespace AlgebraicGeometry.RingedToposHom

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]

/-- The morphisms of topoi with sheaves of rings `f.toRingedToposModulesHom` and `f.toModulesHom` of
a morphism `f` of ringed topoi are equal. -/
theorem toRingedToposModulesHom_eq_toModulesHom (f : RingedToposHom X Y) :
    f.toRingedToposModulesHom = f.toModulesHom := by
  have hinv : f.ringFsharpInverseImage = f.fSharpInverseImageRing :=
    ((((ringImageAdjunction f.toToposHom).homEquiv (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
            (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm_apply_apply
              f.ringFsharpInverseImage).symm).trans
      (congrArg ((ringImageAdjunction f.toToposHom).homEquiv
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O)).symm f.ringFsharp_eq_structureRingMap)
  have hdir : f.ringFsharp = f.structureRingMap := f.ringFsharp_eq_structureRingMap
  unfold toRingedToposModulesHom toModulesHom
  congr 1

variable [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

variable [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [X.J.HasSheafCompose (forget AddCommGrpCat)] in
/-- The inverse images of modules along `f.toRingedToposModulesHom` and `f.toModulesHom` are equal.
-/
theorem pullbackModules_toRingedToposModulesHom (f : RingedToposHom X Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules f.toRingedToposModulesHom =
      f.toModulesHom.pullbackModules := by
  rw [f.toRingedToposModulesHom_eq_toModulesHom]

end AlgebraicGeometry.RingedToposHom
