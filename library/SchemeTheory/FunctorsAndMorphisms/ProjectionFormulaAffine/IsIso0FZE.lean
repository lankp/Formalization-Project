/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormulaAffine/IsIso0FZE.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso

/-!
# Tensor products and pullbacks of modules on schemes

## Main definitions

* `DCAG.ProjectionFormula.tensorSheafIsoMk`: the tensor product of two isomorphisms of sheaves of
  modules.
* `DCAG.ProjectionFormula.pullbackTensorIso`: the isomorphism `j^*(F ⊗ G) ≅ j^*F ⊗ j^*G` for a
  morphism `j` of schemes.
* `DCAG.ProjectionFormula.restrictTensorIso`: the restriction of a tensor product to an open
  subscheme is the tensor product of the restrictions.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FZE](https://stacks.math.columbia.edu/tag/0FZE)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped CategoryTheory.Prod

namespace DCAG.ProjectionFormula

universe u

/-- The tensor product of two isomorphisms of sheaves of modules. -/
def tensorSheafIsoMk {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F)).obj
        (G)) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj (F')).obj
        (G')) :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf, X.IsSheaf⟩)).mapIso (X := (F, G)) (Y := (F', G')) (e.prod d)

/-- The map `tensorSheafIsoMk e d` is `e.hom ⊗ d.hom`. -/
@[simp]
lemma tensorSheafIsoMk_hom {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (tensorSheafIsoMk e d).hom =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((e.hom, d.hom) : (_, _) ⟶ (_, _))) := rfl

/-- The inverse of `tensorSheafIsoMk e d` is `e.inv ⊗ d.inv`. -/
@[simp]
lemma tensorSheafIsoMk_inv {X : RingedSpace.{u, u}}
    {F F' G G' : SheafOfModules.{u} (structureSheafRing X)} (e : F ≅ F') (d : G ≅ G') :
    (tensorSheafIsoMk e d).inv =
      ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X)).presheaf, ((X)).IsSheaf⟩)).map ((e.inv, d.inv) : (_, _) ⟶ (_, _))) := rfl

/-- The isomorphism `j^*(F ⊗ G) ≅ j^*F ⊗ j^*G` for a morphism `j` of schemes. See [Stacks Project,
Tag 01CD]. -/
def pullbackTensorIso {X Y : Scheme.{u}} (j : X ⟶ Y) (F G : Y.Modules) :
    (Scheme.Modules.pullback j).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.pullback j).obj F))).obj (((Scheme.Modules.pullback j).obj G))) :=
  (DCAG.RingedSpace.comparisonBifunctorIso j.toLRSHom.toShHom).app (F, G)

/-- The isomorphism `pullbackTensorIso` is the canonical map. -/
@[simp]
lemma pullbackTensorIso_hom {X Y : Scheme.{u}} (j : X ⟶ Y) (F G : Y.Modules) :
    (pullbackTensorIso j F G).hom =
      (DCAG.RingedSpace.comparisonNatTrans j.toLRSHom.toShHom).app (F, G) := rfl

/-- The restriction of a tensor product to an open subscheme is the tensor product of the
restrictions. -/
def restrictTensorIso {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (F G : Y.Modules) :
    (Scheme.Modules.restrictFunctor j).obj ((((DCAG.SheafOfModules.Tensor.sheafTensor
      ⟨((Y.toRingedSpace)).presheaf, ((Y.toRingedSpace)).IsSheaf⟩).obj (F)).obj (G))) ≅
      (((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          (((Scheme.Modules.restrictFunctor j).obj F))).obj
        (((Scheme.Modules.restrictFunctor j).obj G))) :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫ pullbackTensorIso j F G ≪≫
    tensorSheafIsoMk ((Scheme.Modules.restrictFunctorIsoPullback j).app F).symm
      ((Scheme.Modules.restrictFunctorIsoPullback j).app G).symm

end DCAG.ProjectionFormula
