/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/NoetherianExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.DerivedExtension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.DerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.NoetherianCoherator.InjectiveAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedAcyclicPushforward
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# The derived direct image of quasi-coherent modules on Noetherian algebraic spaces

Let `f : X ⟶ Y` be a morphism of Noetherian algebraic spaces. Injective quasi-coherent modules are
acyclic for `f_*`, and `Rf_*` raises upper bounds by a bounded amount. So `Rf_* I` is `f_* I` for a
complex `I` of injective quasi-coherent modules.

## Main results

* `AlgebraicGeometry.Space.isIso_app_quotient_of_termwise_injective_of_isNoetherian`: the theorem.

## References

* [Stacks Project, Tag 09TM](https://stacks.math.columbia.edu/tag/09TM)
* [Stacks Project, Tag 09TL](https://stacks.math.columbia.edu/tag/09TL)
* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 015E](https://stacks.math.columbia.edu/tag/015E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 2000] HasDerivedCategory.standard

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `f` be a morphism of Noetherian algebraic spaces and `I` a complex of injective
quasi-coherent modules. For every right derived functor `Rf_*` of the direct image, the map `f_* I ⟶
Rf_* I` is an isomorphism. -/
theorem isIso_app_quotient_of_termwise_injective_of_isNoetherian {X Y : AlgebraicSpaces B S hS}
    (hX : IsNoetherian B S hS X.1) (hY : IsNoetherian B S hS Y.1) (f : X ⟶ Y)
    (RF : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (K : CochainComplex (QuasicoherentSheaves.{u, u} B S hS X.1 X.2) ℤ)
    (hK : ∀ n, Injective (K.X n)) :
    IsIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
      (ComplexShape.up ℤ)).obj
        (((quasicoherentSheavesι B S hS X).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) := by
  obtain ⟨N, hN⟩ := exists_isLE_rightDerivedFunctor_obj_modulePushforward B S hS f hX.1 hX.2.1
    hY.1 hY.2.1
  have := preservesFiniteLimits_modulePushforward B S hS f
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS X.1 X.2
  refine isIso_to_rightDerived_of_termwise_acyclic B S hS f _ (fun n => (K.X n).2)
    (fun n => ?_) RF α N (fun E d hE hd => hN RF α inferInstance E hE d hd)
  refine (DCAG.DerivedIndexing.rightAcyclic_iff_forall_nat _ _).2 fun m hm => ?_
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact isZero_rightDerived_modulePushforward_of_injective B S hS hX f hY.1 hY.2.1 (K.X n)
    (hK n) p

end AlgebraicGeometry.Space

end
