/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.ModulesLinearOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsUnitHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedGlobalSectionsCohomology
public import Preliminaries.DerivedCategories.Modules.RightDerivedScalars
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.KoszulDetection

/-!
# The zeroth cohomology of a complex on an algebraic space over a ring

Let `X` be an algebraic space over a scheme over $\operatorname{Spec}(k)$, for a commutative ring
`k`, and `K` in $D(X)$.  The cohomology $H^0(X_{\textrm{et}}, K)$ of
$\mathbf{R}\Gamma(X_{\textrm{et}}, K)$ is a `k`-module, and isomorphic to
$\operatorname{Hom}_{D(X)}(\mathcal{O}_X, K)$, naturally in `K`.  AxiomMath has the isomorphism of
abelian groups.  The functor is
`AlgebraicGeometry.Space.cohomologyZero`, defined in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Modules/ModulesLinearOver/Defs.lean`.

## Main definitions

* `AlgebraicGeometry.Space.cohomologyZeroEquiv`: the `k`-linear isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped IsMulCommutative

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

namespace AlgebraicGeometry.Space

attribute [local instance] isGrothendieckAbelian_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (k : Type u) [CommRing k] {P : BigFppfOver B S hS}
  (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k)) {X : AlgebraicSpaces B S hS}
  (h : X ⟶ schemeSpace P)

/-- The scalar `r` of `k` acts on $H^0(X, K)$ through the endomorphism `r` of `K`. -/
theorem cohomologyZero_map_smul_id (r : k) (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (x : (cohomologyZero k p h).obj K) :
    letI : Linear k (Modules.{u, u} B S hS X.1 X.2) := modulesLinearOver k p h
    ((cohomologyZero k p h).map (r • 𝟙 K)).hom x = r • x := by
  let _ : Linear k (Modules.{u, u} B S hS X.1 X.2) := modulesLinearOver k p h
  let Γ := moduleGlobalSectionsSmallEtale.{u, u} B S hS X.1 X.2
  exact Functor.homology_rightDerived_map_smul_id (scalarsOver k p h) Γ
    (fun f r ↦ Functor.Linear.map_smul (F := Γ)
      (R := globalSectionRingSmallEtale B S hS X.1 X.2) f (scalarsOver k p h r)) _
    ((Γ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) 0 r K x

/-- The additive isomorphism
$H^0(X_{\textrm{et}}, K) \cong \operatorname{Hom}_{D(X)}(\mathcal{O}_X, K)$, by AxiomMath's
`AlgebraicGeometry.Space.globalSectionsZeroHomologyIsoUnitHom`. -/
def cohomologyZeroAddEquiv (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    (cohomologyZero k p h).obj K ≃+
      ((DerivedCategory.singleFunctor _ 0).obj (unitModuleSmallEtale X) ⟶ K) :=
  AddEquiv.ulift.symm.trans
    (((globalSectionsZeroHomologyIsoUnitHom X).app K).addCommGroupIsoToAddEquiv.trans
      AddEquiv.ulift)

/-- `cohomologyZeroAddEquiv` is natural in `K`. -/
theorem cohomologyZeroAddEquiv_map {K L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (f : K ⟶ L) (x : (cohomologyZero k p h).obj K) :
    cohomologyZeroAddEquiv k p h L (((cohomologyZero k p h).map f).hom x) =
      cohomologyZeroAddEquiv k p h K x ≫ f :=
  congrArg (fun g ↦ (g.hom (ULift.up x)).down)
    ((globalSectionsZeroHomologyIsoUnitHom X).hom.naturality f)

/-- **$H^0(X_{\textrm{et}}, K) \cong \operatorname{Hom}_{D(X)}(\mathcal{O}_X, K)$ as `k`-modules**,
for an algebraic space `X` over a scheme over $\operatorname{Spec}(k)$. -/
def cohomologyZeroEquiv (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    letI : Linear k (Modules.{u, u} B S hS X.1 X.2) := modulesLinearOver k p h
    (cohomologyZero k p h).obj K ≃ₗ[k]
      ((DerivedCategory.singleFunctor _ 0).obj (unitModuleSmallEtale X) ⟶ K) :=
  letI : Linear k (Modules.{u, u} B S hS X.1 X.2) := modulesLinearOver k p h
  { cohomologyZeroAddEquiv k p h K with
    map_smul' r x := by
      refine (congrArg (cohomologyZeroAddEquiv k p h K)
        (cohomologyZero_map_smul_id k p h r K x).symm).trans
          ((cohomologyZeroAddEquiv_map k p h _ x).trans ?_)
      rw [Linear.comp_smul, Category.comp_id]
      rfl }

/-- `cohomologyZeroEquiv` is natural in `K`. -/
theorem cohomologyZeroEquiv_map {K L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (f : K ⟶ L) (x : (cohomologyZero k p h).obj K) :
    letI : Linear k (Modules.{u, u} B S hS X.1 X.2) := modulesLinearOver k p h
    cohomologyZeroEquiv k p h L (((cohomologyZero k p h).map f).hom x) =
      cohomologyZeroEquiv k p h K x ≫ f :=
  cohomologyZeroAddEquiv_map k p h f x

end AlgebraicGeometry.Space
