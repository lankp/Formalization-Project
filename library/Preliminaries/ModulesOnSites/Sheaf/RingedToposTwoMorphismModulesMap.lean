/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedToposTwoMorphismModulesMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackModulesComp
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Direct images of modules along a 2-morphism of morphisms of ringed topoi

## References

* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
  DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry.RingedToposHom.TwoMorphism

universe v u w v' u' w'

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget RingCat.{w})]
  [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  {f g : RingedToposHom X Y} (t : TwoMorphism f g)
  (F : SheafOfModules.{w} ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O))

/-- The morphism `f_* F ⟶ g_* F` of sheaves of sets of a 2-morphism. -/
def pushforwardSheafMap :
    Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F) ⟶
      Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
          ((pushforwardModules g).obj F) :=
  t.t.app (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] in
/-- The 2-morphism takes `f♯` to `g♯` on sections. -/
theorem sectionsFunctor_map_t_app_fSharpRing (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O))) :
    (Sheaf.sectionsFunctor Y.J Z).map
        (t.t.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)))
        ((Sheaf.sectionsFunctor Y.J Z).map
          ((sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap) r) =
      (Sheaf.sectionsFunctor Y.J Z).map
        ((sheafCompose Y.J (forget RingCat.{w'})).map g.structureRingMap) r :=
  have h : (sheafCompose Y.J (forget RingCat.{w'})).map f.structureRingMap ≫
      t.t.app (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)) =
      (sheafCompose Y.J (forget RingCat.{w'})).map g.structureRingMap := t.commutes
  ((Sheaf.sectionsFunctor Y.J Z).map_comp_apply _ _ r).symm.trans
    (congrArg (fun m ↦ (Sheaf.sectionsFunctor Y.J Z).map m r) h)

/-- `pushforwardSheafMap` is additive on sections. -/
theorem sectionsFunctor_map_pushforwardSheafMap_add (Z : Y.Cᵒᵖ)
    (x y : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) (x + y) =
      (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x +
        (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) y :=
  (congrArg ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F))
      (f.pushforwardModules_add F Z x y)).trans
    ((Sheaf.moduleAddObj_naturality ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
          (Functor.whiskerRight t.t (Sheaf.sectionsFunctor Y.J Z)) x y).trans
      (g.pushforwardModules_add F Z _ _).symm)

/-- `pushforwardSheafMap` is linear on sections. -/
theorem sectionsFunctor_map_pushforwardSheafMap_smul (Z : Y.Cᵒᵖ)
    (r : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.ringSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)))
    (x : (Sheaf.sectionsFunctor Y.J Z).obj
      (Sheaf.moduleSheaf ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)
        ((pushforwardModules f).obj F))) :
    (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) (r • x) =
      r • (Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x :=
  (congrArg ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F))
      (f.pushforwardModules_smul F Z r x)).trans
    ((Sheaf.moduleSMulObj_naturality ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
          (Functor.whiskerRight t.t (Sheaf.sectionsFunctor Y.J Z)) _ x).trans
      ((congrArg (fun s ↦
            Sheaf.moduleSMulObj ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O) F
              (g.toToposHom.pushforward ⋙ Sheaf.sectionsFunctor Y.J Z) s
              ((Sheaf.sectionsFunctor Y.J Z).map (t.pushforwardSheafMap F) x))
          (t.sectionsFunctor_map_t_app_fSharpRing Z r)).trans
        (g.pushforwardModules_smul F Z r _).symm))

/-- The morphism `f_* F ⟶ g_* F` of sheaves of modules of a 2-morphism. -/
def pushforwardModulesMapApp : (pushforwardModules f).obj F ⟶ (pushforwardModules g).obj F :=
  ofSheafHom (t.pushforwardSheafMap F)
    (t.sectionsFunctor_map_pushforwardSheafMap_add F)
    (t.sectionsFunctor_map_pushforwardSheafMap_smul F)

/-- The natural transformation `f_* ⟶ g_*` of a 2-morphism, on sheaves of modules. -/
def pushforwardModulesMap : pushforwardModules f ⟶ pushforwardModules g where
  app M := t.pushforwardModulesMapApp M
  naturality M N φ :=
    hom_ext_moduleSheafFunctor
      (((Sheaf.moduleSheafFunctor
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map_comp
            ((pushforwardModules f).map φ) (t.pushforwardModulesMapApp N)).trans
        ((t.t.naturality ((Sheaf.moduleSheafFunctor
            ((DCAG.SheafOfModules.Tensor.ringSheaf (J := X.J)) X.O)).map φ)).trans
          ((Sheaf.moduleSheafFunctor
              ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map_comp
            (t.pushforwardModulesMapApp M) ((pushforwardModules g).map φ)).symm))

/-- `pushforwardModulesMap` is the 2-morphism on the sheaves of sets. -/
@[simp]
theorem moduleSheafFunctor_map_pushforwardModulesMap :
    (Sheaf.moduleSheafFunctor ((DCAG.SheafOfModules.Tensor.ringSheaf (J := Y.J)) Y.O)).map
        (t.pushforwardModulesMap.app F) =
      t.pushforwardSheafMap F :=
  rfl

end AlgebraicGeometry.RingedToposHom.TwoMorphism
