/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Coherent/HomColimit/TensorSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHom
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealProductTensor
public import SchemeTheory.PropertiesOfSchemes.Coherent.SheafHomQuasicoherent

/-!
# Morphisms out of a tensor product from morphisms into a sheaf Hom

A morphism `ψ : A ⟶ SheafHom(G, F)` of modules on a scheme `X` gives the morphism
`A ⊗ G ⟶ F`, `a ⊗ g ↦ ψ(a)(g)`.

## Main definitions

* `DCAG.AlgebraicGeometry.InternalHomModules.evalTensorModules`: the evaluation
  `SheafHom(G, F) ⊗ G ⟶ F`.
* `DCAG.AlgebraicGeometry.InternalHomModules.tensorHomToModule`: the morphism `A ⊗ G ⟶ F` attached
  to `ψ`.

## Main results

* `DCAG.AlgebraicGeometry.InternalHomModules.tensorHomToModule_app_toTensorSheafSection`: its value
  on a local section `a ⊗ g`.

## References

* [Stacks Project, Tag 01CN](https://stacks.math.columbia.edu/tag/01CN)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open DCAG.AlgebraicGeometry.IdealProduct
open DCAG.SheafOfModules

universe u

namespace DCAG.AlgebraicGeometry.InternalHomModules

variable {X : Scheme.{u}}

/-- The evaluation `α ⊗ g ↦ α(g)` from the presheaf tensor product of `SheafHom(G, F)` and `G` to
`F`. -/
def evalTensorPresheaf (G F : X.Modules) :
    (PresheafOfModules.tensorObj (O := (X.toRingedSpace).presheaf) ((sheafHomModules G F).val)
      (G.val)) ⟶ F.val :=
  evalPresheaf X.sheaf.obj (structureSheafRing X.toRingedSpace).property G F

/-- The evaluation `SheafHom(G, F) ⊗ G ⟶ F`. -/
def evalTensorModules (G F : X.Modules) :
    tensorModules (sheafHomModules G F) G ⟶ F :=
  (Tensor.sheafification X.sheaf).map (evalTensorPresheaf G F) ≫
    (DCAG.SheafOfModules.sheafificationCounitIso X.sheaf F).hom

/-- The isomorphism of a sheaf of modules with its sheafification sends the image of a section to
the section. -/
private theorem sheafificationCounitIso_hom_unit_apply (F : X.Modules) (V : X.Opens)
    (x : F.val.obj (op V)) :
    (DCAG.SheafOfModules.sheafificationCounitIso X.sheaf F).hom.val.app (op V)
        (((Tensor.sheafificationAdjunction X.sheaf).unit.app F.val).app (op V) x) = x :=
  (congrArg _ (Tensor.sheafificationForgetAdjunction_unit_app_app_apply X.sheaf F.val (op V)
    x)).symm.trans (congrArg (fun k ↦ PresheafOfModules.Hom.app k (op V) x)
      ((Tensor.sheafificationForgetAdjunction X.sheaf).right_triangle_components F))

/-- The evaluation sends a local section `α ⊗ g` to `α(g)`. -/
theorem evalTensorModules_app_toTensorSheafSection (G F : X.Modules) (V : X.Opens)
    (α : Γ(sheafHomModules G F, V)) (g : Γ(G, V)) :
    (evalTensorModules G F).app V (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
        X.toRingedSpace (sheafHomModules G F) G (op V) (α ⊗ₜ[X.presheaf.obj (op V)] g))
      = evalSection X.sheaf.obj G.val F.val (op V) α g :=
  (congrArg _ (Tensor.unit_naturality_apply (evalTensorPresheaf G F) (op V)
    (α ⊗ₜ[X.presheaf.obj (op V)] g))).trans (sheafificationCounitIso_hom_unit_apply F V _)

/-- The morphism `A ⊗ G ⟶ F`, `a ⊗ g ↦ ψ(a)(g)`, attached to `ψ : A ⟶ SheafHom(G, F)`. -/
def tensorHomToModule {A G F : X.Modules}
    (ψ : A ⟶ sheafHomModules G F) : tensorModules A G ⟶ F :=
  (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).map
    (X := (A, G)) (Y := (sheafHomModules G F, G)) (ψ, 𝟙 G) ≫
    evalTensorModules G F

/-- The morphism `A ⊗ G ⟶ F` attached to `ψ` sends a local section `a ⊗ g` to `ψ(a)(g)`. -/
theorem tensorHomToModule_app_toTensorSheafSection {A G F : X.Modules}
    (ψ : A ⟶ sheafHomModules G F) (V : X.Opens) (a : Γ(A, V)) (g : Γ(G, V)) :
    (tensorHomToModule ψ).app V (DCAG.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
        X.toRingedSpace A G (op V) (a ⊗ₜ[X.presheaf.obj (op V)] g))
      = evalSection X.sheaf.obj G.val F.val (op V) (ψ.app V a) g :=
  (congrArg (ConcreteCategory.hom ((evalTensorModules G F).app V))
    (DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheafMap_app_toTensorSheafSection
      X.toRingedSpace A G (sheafHomModules G F) G ψ (𝟙 G) V a g)).trans
    (evalTensorModules_app_toTensorSheafSection G F V (ψ.app V a) g)

end DCAG.AlgebraicGeometry.InternalHomModules
