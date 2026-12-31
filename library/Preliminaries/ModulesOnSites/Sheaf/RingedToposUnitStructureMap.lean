/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposUnitStructureMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.BaseChangeUnitor
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction

/-!
# The structure morphism of a morphism of ringed topoi on unit modules

## References

* [Stacks Project, Tag 01D3](https://stacks.math.columbia.edu/tag/01D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback

namespace DCAG.SheafOfModules.ChangeOfRings

open _root_.SheafOfModules

universe v u w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{w}} (α : R ⟶ R')

/-- The morphism `R ⟶ R'` of `R`-modules is `α` on sections. -/
lemma unitToRestrictScalarsUnit_val_app (U : Cᵒᵖ) (a : R.obj.obj U) :
    (show R'.obj.obj U from
      PresheafOfModules.Hom.app (unitToRestrictScalarsUnit α).val U a) = α.hom.app U a := by
  have h : (show R'.obj.obj U from
        PresheafOfModules.Hom.app (unitToRestrictScalarsUnit α).val U a) =
      (α.hom.app U) a * (1 : R'.obj.obj U) := rfl
  rw [h, mul_one]

variable [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

/-- The morphism `R ⟶ R'` of `R`-modules is `α` on the sheaves of sets. -/
lemma moduleSheafFunctor_map_unitToRestrictScalarsUnit :
    (Sheaf.moduleSheafFunctor R).map (unitToRestrictScalarsUnit α) =
      (sheafCompose J (forget RingCat.{w})).map α :=
  Sheaf.hom_ext_sections fun U a ↦ unitToRestrictScalarsUnit_val_app α U a

end DCAG.SheafOfModules.ChangeOfRings

namespace AlgebraicGeometry.RingedToposHom

open DCAG.Sheaves.RingedToposModules

universe v u w v' u' w' v'' u'' w''

section Pushforward

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]

/-- The structure morphism `O_D ⟶ f_* O_C` as a morphism of `O_D`-modules. -/
noncomputable def unitStructureMap (f : RingedToposHom X Y) :
    SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O) ⟶
      (pushforwardModules f).obj
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) :=
  DCAG.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit f.structureRingMap

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- `unitStructureMap` is `f♯` on sections. -/
lemma unitStructureMap_val_app (f : RingedToposHom X Y) (U : Y.Cᵒᵖ) (a : Y.O.obj.obj U) :
    (show (pushforwardRingSheaf f.toToposHom
          ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).obj.obj U from
      PresheafOfModules.Hom.app (unitStructureMap f).val U a) = f.fSharp.hom.app U a :=
  DCAG.SheafOfModules.ChangeOfRings.unitToRestrictScalarsUnit_val_app f.structureRingMap U a

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})] in
/-- `unitStructureMap` is `f♯` on the sheaves of sets. -/
lemma moduleSheafFunctor_map_unitStructureMap (f : RingedToposHom X Y) :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map
        (unitStructureMap f) =
      (sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap :=
  DCAG.SheafOfModules.ChangeOfRings.moduleSheafFunctor_map_unitToRestrictScalarsUnit
    f.structureRingMap

end Pushforward

section Pullback

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposHom X Y)

/-- The morphism `f^* O_D ⟶ O_C` adjoint to `O_D ⟶ f_* O_C`. -/
noncomputable def pullbackUnitStructureMap :
    (f.toModulesHom.pullbackModules).obj
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) ⟶
      SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  ((pullbackAdjPushforwardModules f).homEquiv _ _).symm (unitStructureMap f)

/-- The adjoint of `pullbackUnitStructureMap` is `unitStructureMap`. -/
lemma homEquiv_pullbackUnitStructureMap :
    (pullbackAdjPushforwardModules f).homEquiv
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))
        (SheafOfModules.unit ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))
        (pullbackUnitStructureMap f) =
      unitStructureMap f :=
  ((pullbackAdjPushforwardModules f).homEquiv _ _).apply_symm_apply _

end Pullback

end AlgebraicGeometry.RingedToposHom
