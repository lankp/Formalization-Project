/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackTensorAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionUnconditional
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAlgebraConstruction
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Pullback of tensor products of sheaves of modules along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The comparison
`h^*(A ⊗ B) ⟶ h^* A ⊗ h^* B` for sheaves of modules is compatible with the isomorphism
`g^* ⋙ f^* ≅ (f ≫ g)^*`.

## Main results

* `DCAG.PullbackTensorComposition.modulePullbackComp_hom_app_pullbackUnit`: the isomorphism
  `f^* g^* M ≅ (f ≫ g)^* M` on the pullback of a local section of `M`.
* `DCAG.PullbackTensorComposition.comparison_comp`: the compatibility.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace

open scoped TensorProduct

universe u

namespace DCAG.PullbackTensorComposition

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf TopCat.Sheaf
  CategoryTheory.sheafCompose AlgebraicGeometry.SheafedSpace.sheaf
  PresheafOfModules.tensorObj DCAG.SheafOfModules.Tensor.sheafTensor
  _root_.SheafOfModules.forget PresheafOfModules.restrictScalars
  PresheafOfModules.restrictScalarsObj ModuleCat.restrictScalars ModuleCat.RestrictScalars.obj'

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Two morphisms from the pullback of a tensor product of sheaves of modules are equal if they
agree on the pullbacks of the local pure tensors. -/
private lemma pullback_tensorSheaf_hom_ext {W : RingedSpace.{u, u}} (h : W ⟶ Z)
    {A B : SheafOfModules.{u} (structureRingSheaf Z)}
    {N : SheafOfModules.{u} (structureRingSheaf W)}
    {θ₁ θ₂ : (pullbackFunctor h).obj
      (((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj (A, B)) ⟶ N}
    (hyp : ∀ (U : (Opens Z.carrier)ᵒᵖ) (a : A.val.obj U) (b : B.val.obj U),
      θ₁.val.app ((opensMap h).op.obj U)
          (pullbackUnit h (((Functor.uncurry.obj
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj (A, B)) U
            (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Z.sheaf).unit.app
                (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)).app U (a ⊗ₜ b))) =
        θ₂.val.app ((opensMap h).op.obj U)
          (pullbackUnit h (((Functor.uncurry.obj
              (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj (A, B)) U
            (((DCAG.SheafOfModules.Tensor.sheafificationAdjunction Z.sheaf).unit.app
                (PresheafOfModules.tensorObj (O := Z.presheaf) A.val B.val)).app U (a ⊗ₜ b)))) :
    θ₁ = θ₂ := by
  refine ((pullbackAdjunction h).homEquiv (((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj (A, B))
      N).injective ?_
  refine PresheafOfModules.tensorSheaf_hom_ext (Osharp := Z.sheaf) (F := A) (G := B)
    (Q := (pushforwardFunctor h).obj N) fun U a b ↦ ?_
  exact (homEquiv_val_app h _ _ θ₁ U _).trans
    ((hyp U a b).trans (homEquiv_val_app h _ _ θ₂ U _).symm)

/-- The unit of `(f ≫ g)^* ⊣ (f ≫ g)_*` corresponds to the unit of the composite of the adjunctions
`g^* ⊣ g_*` and `f^* ⊣ f_*`, under the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*`. -/
theorem modulePullbackComp_unit (M : SheafOfModules.{u} (structureSheafRing Z)) :
    (modulePullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
        (RingedSpaceModuleAdjunction.modulePushforwardComp f g).inv.app
          ((modulePullback (f ≫ g)).obj M) =
      ((modulePullbackPushforwardAdjunction g).comp
            (modulePullbackPushforwardAdjunction f)).unit.app M ≫
        (modulePushforward f ⋙ modulePushforward g).map
          ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app M) := by
  have h := CategoryTheory.unit_conjugateEquiv_symm
    (modulePullbackPushforwardAdjunction (f ≫ g))
    ((modulePullbackPushforwardAdjunction g).comp (modulePullbackPushforwardAdjunction f))
    (RingedSpaceModuleAdjunction.modulePushforwardComp f g).inv M
  rw [DCAG.DerivedPullback.Composition.modulePullbackComp, Adjunction.leftAdjointCompIso_hom,
    Adjunction.leftAdjointCompNatTrans]
  exact h

/-- The isomorphism `f^* g^* M ≅ (f ≫ g)^* M` carries the pullback along `f` of the pullback along
`g` of a local section of `M` to its pullback along `f ≫ g`. -/
theorem modulePullbackComp_hom_app_pullbackUnit
    (M : SheafOfModules.{u} (structureRingSheaf Z)) (U : (Opens Z.carrier)ᵒᵖ)
    (x : M.val.obj U) :
    ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app M).val.app
        ((opensMap f).op.obj ((opensMap g).op.obj U))
        (pullbackUnit f ((pullbackFunctor g).obj M) ((opensMap g).op.obj U)
          (pullbackUnit g M U x)) =
      pullbackUnit (f ≫ g) M U x :=
  (congrArg (fun k : M ⟶ (modulePushforward f ⋙ modulePushforward g).obj
      ((modulePullback (f ≫ g)).obj M) => k.val.app U x)
    (modulePullbackComp_unit f g M)).symm

/-- The section of `f^* g^*(A ⊗ B)` given by a section `x` of `A ⊗ B` is carried by `f^*` of the
comparison for `g` to the section given by the image of `x`. -/
private lemma map_comparison_modulePullbackComp_inv_pullbackUnit
    (A B : SheafOfModules.{u} (structureRingSheaf Z)) (U : (Opens Z.carrier)ᵒᵖ)
    (x : ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A, B)).val.obj U) :
    ((pullbackFunctor f).map (comparison g A B)).val.app
        ((opensMap f).op.obj ((opensMap g).op.obj U))
        (((DCAG.DerivedPullback.Composition.modulePullbackComp f g).app
          ((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj (A, B))).inv.val.app
            ((opensMap f).op.obj ((opensMap g).op.obj U)) (pullbackUnit (f ≫ g) _ U x)) =
      pullbackUnit f _ ((opensMap g).op.obj U)
        ((comparison g A B).val.app ((opensMap g).op.obj U) (pullbackUnit g _ U x)) :=
  (congrArg (((pullbackFunctor f).map (comparison g A B)).val.app
      ((opensMap f).op.obj ((opensMap g).op.obj U)))
    ((congrArg (((DCAG.DerivedPullback.Composition.modulePullbackComp f g).app
      ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf)).obj
          (A, B))).inv.val.app ((opensMap f).op.obj ((opensMap g).op.obj U)))
      (modulePullbackComp_hom_app_pullbackUnit f g _ U x).symm).trans
      (SheafOfModules.iso_inv_hom_app_apply _ _ _))).trans
    (pullbackUnit_naturality f (comparison g A B) _ _)

/-- Let `c_h : h^*(A ⊗ B) ⟶ h^* A ⊗ h^* B` be the comparison for sheaves of `O_Z`-modules `A` and
`B`. The isomorphism `f^* g^* ≅ (f ≫ g)^*` followed by `c_{f ≫ g}` is `f^*(c_g) ≫ c_f` followed by
the isomorphism in each factor. -/
theorem comparison_comp (A B : SheafOfModules.{u} (structureRingSheaf Z)) :
    (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app
          (((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj (A, B)) ≫
        comparison (f ≫ g) A B =
      (pullbackFunctor f).map (comparison g A B) ≫
        comparison f ((pullbackFunctor g).obj A) ((pullbackFunctor g).obj B) ≫
          ((Functor.uncurry.obj
            (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
            (((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app A,
              (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app B) :
              (((pullbackFunctor f).obj ((pullbackFunctor g).obj A),
                (pullbackFunctor f).obj ((pullbackFunctor g).obj B)) : _ × _) ⟶
                ((pullbackFunctor (f ≫ g)).obj A, (pullbackFunctor (f ≫ g)).obj B)) := by
  refine ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).app
    (((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Z.sheaf))).obj
        (A, B))).eq_inv_comp.mp ?_
  refine pullback_tensorSheaf_hom_ext (f ≫ g) fun U a b ↦ ?_
  have comparedUnit :=
    (congrArg ((comparison f ((pullbackFunctor g).obj A) ((pullbackFunctor g).obj B)).val.app
        ((opensMap f).op.obj ((opensMap g).op.obj U)))
      (map_comparison_modulePullbackComp_inv_pullbackUnit f g A B U _)).trans
      ((congrArg (fun value ↦ (comparison f ((pullbackFunctor g).obj A)
          ((pullbackFunctor g).obj B)).val.app ((opensMap f).op.obj ((opensMap g).op.obj U))
          (pullbackUnit f _ ((opensMap g).op.obj U) value))
        (comparison_pullbackUnit_unit_tmul g A B U a b)).trans
        (comparison_pullbackUnit_unit_tmul f _ _ _ _ _))
  have tensorComparedUnit :=
    (congrArg (((Functor.uncurry.obj
          (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)).map
            ((DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app A,
              (DCAG.DerivedPullback.Composition.modulePullbackComp f g).hom.app B)).val.app
          ((opensMap f).op.obj ((opensMap g).op.obj U))) comparedUnit).trans
      ((tensorSheaf_map_unit_tmul X _ _ _ _ _).trans
        (congrArg₂ (fun leftValue rightValue ↦
            ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
                (PresheafOfModules.tensorObj (O := X.sheaf.obj)
                  ((modulePullback (f ≫ g)).obj A).val
                  ((modulePullback (f ≫ g)).obj B).val)).app
              ((opensMap f).op.obj ((opensMap g).op.obj U)) (leftValue ⊗ₜ rightValue))
          (modulePullbackComp_hom_app_pullbackUnit f g A U a)
          (modulePullbackComp_hom_app_pullbackUnit f g B U b)))
  exact (comparison_pullbackUnit_unit_tmul (f ≫ g) A B U a b).trans tensorComparedUnit.symm

end DCAG.PullbackTensorComposition

end
