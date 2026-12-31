/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineDerivedQuasicoherentPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardUpperBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedAcyclicPushforward

/-!
# The derived direct image of a complex of quasi-coherent modules along an affine morphism

## Main results

* `AlgebraicGeometry.Space.isIso_derivedModulePushforwardUnit_app_of_isQuasicoherentOnSite`: for an
  affine morphism $f$ of algebraic spaces and a complex $K$ of quasi-coherent modules, $f_*K \cong
  Rf_*K$.

## References

* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
* [Stacks Project, Tag 073H](https://stacks.math.columbia.edu/tag/073H)
-/

public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] isGrothendieckAbelian_modules
attribute [local instance] enoughInjectives_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

variable (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
  (Rf : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
    DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
  (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ Rf)
  [Rf.IsRightDerivedFunctor α
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]

include hf in
/-- For an affine morphism $f \colon X \to Y$ of algebraic spaces and a complex $K$ of
quasi-coherent modules on $X$, the map $f_*K \to Rf_*K$ is an isomorphism ([Stacks, Tag 0G9N] for an
affine morphism). -/
theorem isIso_derivedModulePushforwardUnit_app_of_isQuasicoherentOnSite
    (K : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hqc : ∀ n, (K.X n).IsQuasicoherentOnSite) :
    IsIso (α.app ((HomotopyCategory.quotient (Modules.{u, u} B S hS X.1 X.2)
      (ComplexShape.up ℤ)).obj K)) :=
  isIso_to_rightDerived_of_termwise_acyclic B S hS f K hqc
    (fun n ↦ rightAcyclic_modulePushforward_of_isQuasicoherentOnSite B S hS f hf _ (hqc n))
    Rf α 1 fun E d hcoh hE ↦ by
      have h := isLE_derivedModulePushforward_obj_of_isAffineHom B S hS f hf Rf α E hcoh d hE
      simpa using h

end AlgebraicGeometry.Space
