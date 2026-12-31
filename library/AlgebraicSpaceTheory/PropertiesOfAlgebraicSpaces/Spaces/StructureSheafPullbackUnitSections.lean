/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSheafPullbackUnitSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafification
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.SitesAndSheaves.GlobalSections.PushforwardTerminalSectionsComposition

/-!
# The pullback of the structure sheaf on the unit section

Let $f$ be a morphism of ringed topoi from $X$ to $Y$. The morphism $𝒪_Y → f_*𝒪_X$ adjoint to the
isomorphism $f^*𝒪_Y ≅ 𝒪_X$ sends the section $1$ to the image of the section $1$ of $𝒪_X$ under
$f_*$.

## Main definitions

* `MorphismOfTopoi.pushforwardTerminalSection`: the morphism from the terminal sheaf to the direct
  image of the terminal sheaf.

## Main results

* `DCAG.Sheaves.RingedToposModules.pushforwardModulesUnitHomEquiv_symm_val_app_one`: the value at
  $1$ of a morphism from $𝒪_Y$ to a direct image.
* `DCAG.Sheaves.RingedToposModules.pullbackModulesObjUnitIso_inv_adjunct_val_app_one`: the value at
  $1$ of the morphism adjoint to $f^*𝒪_Y ≅ 𝒪_X$.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry

universe w w' v u v' u'

namespace MorphismOfTopoi

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
  (g : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

/-- The morphism from the terminal sheaf to the direct image of the terminal sheaf. -/
noncomputable def pushforwardTerminalSection :
    ⊤_ (Sheaf K (Type w')) ⟶ g.pushforward.obj (⊤_ (Sheaf J (Type w))) :=
  g.adj.unit.app _ ≫ g.pushforward.map (inverseImageTerminalIso g).hom

end MorphismOfTopoi

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A morphism from the free module of rank one, on the section $1$: the corresponding global
section. -/
theorem unitHomEquiv_symm_val_app_one
    [J.HasSheafCompose (forget₂ RingCat.{w} AddCommGrpCat.{w})]
    {R : Sheaf J RingCat.{w}} (M : SheafOfModules.{w} R) (s : M.sections) (W : Cᵒᵖ) :
    ((SheafOfModules.unitHomEquiv M).symm s).val.app W (1 : R.obj.obj W) = s.val W :=
  congrArg (fun z : M.sections ↦ z.val W) ((SheafOfModules.unitHomEquiv M).apply_symm_apply s)

variable [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The morphism from the free module of rank one given by a morphism `b` from the terminal sheaf
has at $1$ the value of `b`. -/
theorem unitTerminalHomEquiv_symm_val_app_one (R : Sheaf J RingCat.{w})
    (M : SheafOfModules.{w} R) (b : ⊤_ (Sheaf J (Type w)) ⟶ moduleSheaf R M) (W : Cᵒᵖ) :
    ((unitTerminalHomEquiv R M).symm b).val.app W (1 : R.obj.obj W)
      = b.hom.app W (terminalSheafSection J W) :=
  unitHomEquiv_symm_val_app_one M (terminalHomEquivSections (moduleSheaf R M) b) W

omit [J.HasSheafCompose (forget RingCat.{w})] in
/-- The morphism from the terminal sheaf corresponding to the identity of the free module of rank
one is the section $1$. -/
theorem unitTerminalHomEquiv_id_app_apply (R : Sheaf J RingCat.{w}) (W : Cᵒᵖ)
    (p : (⊤_ (Sheaf J (Type w))).obj.obj W) :
    (unitTerminalHomEquiv R (SheafOfModules.unit R) (𝟙 _)).hom.app W p
      = (1 : R.obj.obj W) :=
  rfl

end CategoryTheory.Sheaf

namespace DCAG.Sheaves.RingedToposModules

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The morphism from $𝒪_Y$ to $f_*N$ given by a global section `c` of $N$ has at $1$ the value of
the direct image of `c`. -/
theorem pushforwardModulesUnitHomEquiv_symm_val_app_one (f : RingedToposHom X Y)
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (c : ⊤_ (Sheaf X.J (Type w)) ⟶ moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)
    (W : Y.Cᵒᵖ) :
    ((pushforwardModulesUnitHomEquiv f N).symm c).val.app W
        (1 : (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj.obj W)
      = (f.toToposHom.pushforward.map c).hom.app W
          ((MorphismOfTopoi.pushforwardTerminalSection f.toToposHom).hom.app W
            (terminalSheafSection Y.J W)) :=
  (unitTerminalHomEquiv_symm_val_app_one (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)
      ((pushforwardModules f).obj N)
      ((f.toToposHom.pushforwardTerminalHomEquiv
        (moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N)).symm c) W).trans
    (congrArg (fun m : ⊤_ (Sheaf Y.J (Type w')) ⟶
          f.toToposHom.pushforward.obj
            (moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf X.O) N) ↦
        m.hom.app W (terminalSheafSection Y.J W))
      (MorphismOfTopoi.pushforwardTerminalHomEquiv_symm_eq f.toToposHom _ c _))

/-- The morphism $𝒪_Y → f_*𝒪_X$ adjoint to $f^*𝒪_Y ≅ 𝒪_X$ sends $1$ to the image of the section $1$
of $𝒪_X$ under $f_*$. -/
theorem pullbackModulesObjUnitIso_inv_adjunct_val_app_one (f : RingedToposHom X Y)
    (W : Y.Cᵒᵖ) :
    ((pullbackAdjPushforwardModules f).homEquiv
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
          (pullbackModulesObjUnitIso f).inv).val.app W
        (1 : (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj.obj W)
      = (f.toToposHom.pushforward.map
            (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
              (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) (𝟙 _))).hom.app W
          ((MorphismOfTopoi.pushforwardTerminalSection f.toToposHom).hom.app W
            (terminalSheafSection Y.J W)) := by
  have h1 : (unitTerminalHomEquiv (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O))).symm
        ((pushforwardModulesUnitHomEquiv f
            (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
          ((pullbackAdjPushforwardModules f).homEquiv _ _
            (pullbackModulesObjUnitIso f).inv))
      = 𝟙 (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
    (pullbackModulesObjUnitIso_hom_comp f _ _).symm.trans (Iso.hom_inv_id _)
  have h2 := (Equiv.eq_symm_apply _).mpr ((Equiv.symm_apply_eq _).mp h1)
  exact (congrArg (fun m : SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⟶
        (pushforwardModules f).obj
          (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ↦
      m.val.app W (1 : (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).obj.obj W)) h2).trans
    (pushforwardModulesUnitHomEquiv_symm_val_app_one f _ _ W)

end DCAG.Sheaves.RingedToposModules

end
