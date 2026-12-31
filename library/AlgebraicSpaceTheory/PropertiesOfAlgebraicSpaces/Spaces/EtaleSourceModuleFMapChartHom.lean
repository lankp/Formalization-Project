/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSourceModuleFMapChartHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSourceModulePullbackComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdentity

/-!
# Morphisms of modules along an étale morphism

Let `pU : X' ⟶ X` be an étale morphism of algebraic spaces, `P` an `𝒪_X`-module and `N` an
`𝒪_{X'}`-module. A chart diagram over `pU` is a morphism of étale charts of `X`. Hence morphisms
`P|_{X'} ⟶ N` correspond to morphisms from `P` to `N` along `pU`.

## Main definitions

* `AlgebraicGeometry.Space.ChartDiagram.etaleSourceMap`: the morphism of charts of `X` that a chart
  diagram over `pU` defines.
* `AlgebraicGeometry.Space.moduleFMapEtaleRestrictHomEquiv`: the bijection above.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS} (pU : X' ⟶ X) (hU : IsEtale B S hS pU.hom)

/-- A chart diagram `d` over an étale morphism `pU : X' ⟶ X`, as a morphism of étale charts of `X`
from `d.U` to `d.V`. -/
def ChartDiagram.etaleSourceMap (d : ChartDiagram B S hS X'.1 X.1 pU.hom) :
    (smallEtalePostcomp B S hS pU hU).obj d.U ⟶ d.V :=
  ObjectProperty.homMk (CostructuredArrow.homMk d.g d.comm.symm)

/-- The morphism `ChartDiagram.etaleSourceMap` is natural in the chart diagram. -/
theorem ChartDiagram.etaleSourceMap_naturality
    (d d' : ChartDiagram B S hS X'.1 X.1 pU.hom) (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V)
    (h : (SmallEtale.toOver B S hS X'.1).map i ≫ d.g =
      d'.g ≫ (SmallEtale.toOver B S hS X.1).map j) :
    (smallEtalePostcomp B S hS pU hU).map i ≫
        ChartDiagram.etaleSourceMap B S hS pU hU d =
      ChartDiagram.etaleSourceMap B S hS pU hU d' ≫ j :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ h)

section Equiv

variable (N : Modules.{u, u} B S hS X'.1 X'.2) (P : Modules.{u, u} B S hS X.1 X.2)

/-- The maps `P(d.V) ⟶ N(d.U)` that a morphism `P|_{X'} ⟶ N` defines are natural in the chart
diagram `d`. -/
private theorem val_app_map_etaleSourceMap_naturality
    (u : (etaleModulePullback B S hS pU hU).obj P ⟶ N)
    (d d' : ChartDiagram B S hS X'.1 X.1 pU.hom) (i : d'.U ⟶ d.U) (j : d'.V ⟶ d.V)
    (h : (SmallEtale.toOver B S hS X'.1).map i ≫ d.g =
      d'.g ≫ (SmallEtale.toOver B S hS X.1).map j) (t : P.val.obj (op d.V)) :
    u.val.app (op d'.U) (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d').op
        (P.val.map j.op t)) =
      N.val.map i.op (u.val.app (op d.U)
        (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t)) := by
  have e : j.op ≫ (ChartDiagram.etaleSourceMap B S hS pU hU d').op =
      (ChartDiagram.etaleSourceMap B S hS pU hU d).op ≫
        ((smallEtalePostcomp B S hS pU hU).map i).op := by
    rw [← op_comp, ← op_comp, ChartDiagram.etaleSourceMap_naturality B S hS pU hU d d' i j h]
  refine Eq.trans (congrArg (fun x ↦ u.val.app (op d'.U) x)
    (PresheafOfModules.map_comp_apply P.val j.op
      (ChartDiagram.etaleSourceMap B S hS pU hU d').op t).symm) ?_
  refine Eq.trans (congrArg (fun x ↦ u.val.app (op d'.U) x)
    (PresheafOfModules.congr_map_apply P.val e t)) ?_
  refine Eq.trans (congrArg (fun x ↦ u.val.app (op d'.U) x)
    (PresheafOfModules.map_comp_apply P.val (ChartDiagram.etaleSourceMap B S hS pU hU d).op
      ((smallEtalePostcomp B S hS pU hU).map i).op t)) ?_
  refine Eq.trans (congrArg (fun x ↦ u.val.app (op d'.U) x)
    (QuasiCoherentDescent.etaleModulePullback_val_map_apply B S hS pU hU P i
      (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t)).symm) ?_
  exact PresheafOfModules.naturality_apply u.val i.op
    (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t)

/-- The morphism along `pU` that a morphism `P|_{X'} ⟶ N` defines: a section of `P` over `d.V` is
restricted to `d.U` and then mapped to `N`. -/
noncomputable def moduleFMapOfEtaleRestrictHom
    (u : (etaleModulePullback B S hS pU hU).obj P ⟶ N) :
    ModuleFMap B S hS pU N P where
  app d t := u.val.app (op d.U)
    (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t)
  naturality d d' i j h t := by
    exact val_app_map_etaleSourceMap_naturality B S hS pU hU N P u d d' i j h t
  map_add d s t :=
    Eq.trans (congrArg (fun x ↦ u.val.app (op d.U) x)
        ((P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op).hom.map_add s t))
      ((u.val.app (op d.U)).hom.map_add _ _)
  map_smul d r s :=
    Eq.trans (congrArg (fun x ↦ u.val.app (op d.U) x)
        (PresheafOfModules.map_smul P.val
          (ChartDiagram.etaleSourceMap B S hS pU hU d).op r s))
      ((u.val.app (op d.U)).hom.map_smul _ _)

/-- The values of `moduleFMapOfEtaleRestrictHom`. -/
theorem moduleFMapOfEtaleRestrictHom_app
    (u : (etaleModulePullback B S hS pU hU).obj P ⟶ N)
    (d : ChartDiagram B S hS X'.1 X.1 pU.hom) (t : P.val.obj (op d.V)) :
    (moduleFMapOfEtaleRestrictHom B S hS pU hU N P u).app d t =
      u.val.app (op d.U)
        (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t) :=
  rfl

/-- At the diagram of the identity of `W`, `moduleFMapOfEtaleRestrictHom` is the given morphism on
the sections over `W`. -/
theorem moduleFMapOfEtaleRestrictHom_app_etaleUnit
    (u : (etaleModulePullback B S hS pU hU).obj P ⟶ N) (W : SmallEtale B S hS X'.1)
    (t : P.val.obj (op ((smallEtalePostcomp B S hS pU hU).obj W))) :
    (moduleFMapOfEtaleRestrictHom B S hS pU hU N P u).app
        (ChartDiagram.etaleUnit B S hS pU hU W) t =
      u.val.app (op W) t := by
  refine Eq.trans (moduleFMapOfEtaleRestrictHom_app B S hS pU hU N P u
    (ChartDiagram.etaleUnit B S hS pU hU W) t) ?_
  refine congrArg (fun x ↦ u.val.app (op W) x) ?_
  have h : (ChartDiagram.etaleSourceMap B S hS pU hU
      (ChartDiagram.etaleUnit B S hS pU hU W)).op =
      𝟙 (op ((smallEtalePostcomp B S hS pU hU).obj W)) := rfl
  refine Eq.trans (PresheafOfModules.congr_map_apply P.val h t) ?_
  exact congrArg (fun k ↦ (ConcreteCategory.hom k) t)
    (P.val.map_id (op ((smallEtalePostcomp B S hS pU hU).obj W)))

include hU in
/-- A chart diagram over the identity of `X'` as a chart diagram over `pU`. -/
def ChartDiagram.etaleSourceOfId (d : ChartDiagram B S hS X'.1 X'.1 (𝟙 X'.1)) :
    ChartDiagram B S hS X'.1 X.1 pU.hom where
  U := d.U
  V := (smallEtalePostcomp B S hS pU hU).obj d.V
  g := d.g
  comm := by
    change d.U.1.hom ≫ pU.hom = yoneda.map d.g ≫ d.V.1.hom ≫ pU.hom
    rw [← Category.assoc, ← d.comm, Category.comp_id]

/-- A morphism from `P` to `N` along `pU` as a morphism from `P|_{X'}` to `N` along the identity of
`X'`. -/
def moduleFMapIdOfEtaleSource (η : ModuleFMap B S hS pU N P) :
    ModuleFMap B S hS (𝟙 X') N ((etaleModulePullback B S hS pU hU).obj P) where
  app d := η.app (ChartDiagram.etaleSourceOfId B S hS pU hU d)
  naturality d d' i j h s := η.naturality
    (ChartDiagram.etaleSourceOfId B S hS pU hU d)
    (ChartDiagram.etaleSourceOfId B S hS pU hU d') i
    ((smallEtalePostcomp B S hS pU hU).map j) h s
  map_add d := η.map_add (ChartDiagram.etaleSourceOfId B S hS pU hU d)
  map_smul d := η.map_smul (ChartDiagram.etaleSourceOfId B S hS pU hU d)

/-- The morphism `P|_{X'} ⟶ N` that a morphism from `P` to `N` along `pU` defines. -/
noncomputable def etaleRestrictHomOfModuleFMap (η : ModuleFMap B S hS pU N P) :
    (etaleModulePullback B S hS pU hU).obj P ⟶ N :=
  moduleHomOfModuleFMapId B S hS (moduleFMapIdOfEtaleSource B S hS pU hU N P η)

/-- The values of `etaleRestrictHomOfModuleFMap` are those of the given morphism at the diagrams of
the identities. -/
theorem etaleRestrictHomOfModuleFMap_val_app (η : ModuleFMap B S hS pU N P)
    (W : (SmallEtale B S hS X'.1)ᵒᵖ)
    (t : ((etaleModulePullback B S hS pU hU).obj P).val.obj W) :
    (etaleRestrictHomOfModuleFMap B S hS pU hU N P η).val.app W t =
      η.app (ChartDiagram.etaleUnit B S hS pU hU W.unop) t :=
  moduleHomOfModuleFMapId_app B S hS (moduleFMapIdOfEtaleSource B S hS pU hU N P η) W t

/-- The map `etaleRestrictHomOfModuleFMap` is a left inverse of `moduleFMapOfEtaleRestrictHom`. -/
theorem etaleRestrictHom_moduleFMapOfEtaleRestrictHom
    (u : (etaleModulePullback B S hS pU hU).obj P ⟶ N) :
    etaleRestrictHomOfModuleFMap B S hS pU hU N P
        (moduleFMapOfEtaleRestrictHom B S hS pU hU N P u) = u := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_)
  refine Eq.trans (etaleRestrictHomOfModuleFMap_val_app B S hS pU hU N P
    (moduleFMapOfEtaleRestrictHom B S hS pU hU N P u) W t) ?_
  exact moduleFMapOfEtaleRestrictHom_app_etaleUnit B S hS pU hU N P u W.unop t

/-- The map `etaleRestrictHomOfModuleFMap` is a right inverse of `moduleFMapOfEtaleRestrictHom`. -/
theorem moduleFMapOfEtaleRestrictHom_etaleRestrictHom
    (η : ModuleFMap B S hS pU N P) :
    moduleFMapOfEtaleRestrictHom B S hS pU hU N P
        (etaleRestrictHomOfModuleFMap B S hS pU hU N P η) = η := by
  refine ModuleFMap.ext B S hS (funext fun d ↦ funext fun t ↦ ?_)
  refine Eq.trans (moduleFMapOfEtaleRestrictHom_app B S hS pU hU N P
    (etaleRestrictHomOfModuleFMap B S hS pU hU N P η) d t) ?_
  refine Eq.trans (etaleRestrictHomOfModuleFMap_val_app B S hS pU hU N P η (op d.U)
    (P.val.map (ChartDiagram.etaleSourceMap B S hS pU hU d).op t)) ?_
  refine Eq.trans (η.naturality d (ChartDiagram.etaleUnit B S hS pU hU d.U) (𝟙 d.U)
    (ChartDiagram.etaleSourceMap B S hS pU hU d)
    ((Category.id_comp _).trans (Category.comp_id _).symm) t) ?_
  exact congrArg (fun k ↦ (ConcreteCategory.hom k) (η.app d t)) (N.val.map_id (op d.U))

/-- For an étale morphism `pU : X' ⟶ X`, morphisms `P|_{X'} ⟶ N` correspond to morphisms from `P` to
`N` along `pU`. -/
noncomputable def moduleFMapEtaleRestrictHomEquiv :
    ((etaleModulePullback B S hS pU hU).obj P ⟶ N) ≃ ModuleFMap B S hS pU N P where
  toFun := moduleFMapOfEtaleRestrictHom B S hS pU hU N P
  invFun := etaleRestrictHomOfModuleFMap B S hS pU hU N P
  left_inv := etaleRestrictHom_moduleFMapOfEtaleRestrictHom B S hS pU hU N P
  right_inv := moduleFMapOfEtaleRestrictHom_etaleRestrictHom B S hS pU hU N P

end Equiv

end AlgebraicGeometry.Space
