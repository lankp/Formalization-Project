/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperExtFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFiniteAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedGlobalSectionsAtModel
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ObjectRingHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelSlices
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.LinearStructures
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective

/-!
# The linear structure on the modules of an algebraic space over a ring: definitions

Let `P` be a scheme over `Spec k`, for a commutative ring `k`, and `h : X ⟶ P` a morphism from an
algebraic space. Then `k` acts on the `𝒪_X`-modules by multiplication by the functions pulled back
from `Spec k`, and on the cohomology of the complexes on `X`.  The API is in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Modules/ModulesLinearOver.lean` and
`library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/CohomologyZero.lean`.

## Main definitions

* `AlgebraicGeometry.Space.scalarsOver`: the ring homomorphism `k →+* Γ(X, 𝒪_X)`.
* `AlgebraicGeometry.Space.modulesLinearOver`: the `k`-linear structure on the `𝒪_X`-modules.
* `AlgebraicGeometry.Space.cohomologyZero`: $H^0(X_{\textrm{et}}, -)$ with values in `k`-modules.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] ModuleCat.hasDerivedCategory

namespace AlgebraicGeometry.Space

attribute [local instance] isGrothendieckAbelian_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (k : Type u) [CommRing k]
  {P : BigFppfOver B S hS} (p : (BigFppfOver.toScheme B S hS).obj P ⟶ Spec (.of k))
  {X : AlgebraicSpaces B S hS}

/-- The ring homomorphism `k →+* Γ(X, 𝒪_X)` of a morphism `h : X ⟶ P` to a scheme `P` over
`Spec k`. -/
def scalarsOver (h : X ⟶ schemeSpace P) :
    k →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) :=
  (objectRingHom P h).comp ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom

/-- The `k`-linear structure on the `𝒪_X`-modules of an algebraic space `X` with a morphism
`h : X ⟶ P` to a scheme `P` over `Spec k`: a scalar acts by multiplication by the function it
pulls back to. -/
@[instance_reducible]
def modulesLinearOver (h : X ⟶ schemeSpace P) :
    Linear k (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  DCAG.SheafOfModules.linearOver _ (scalarsOver k p h)

/-- The cohomology $H^0(X_{\textrm{et}}, K)$ of an algebraic space over a scheme over
$\operatorname{Spec}(k)$, as a `k`-module: $H^0$ of $\mathbf{R}\Gamma(X_{\textrm{et}}, K)$ in the
derived category of $\Gamma(X, \mathcal{O}_X)$-modules, with scalars restricted to `k`. -/
def cohomologyZero (h : X ⟶ schemeSpace P) :
    DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤ ModuleCat.{u + 1} k :=
  derivedModuleGlobalSectionsSmallEtaleAtModel B S hS X.1 X.2 ⋙
    DerivedCategory.homologyFunctor _ 0 ⋙ ModuleCat.restrictScalars (scalarsOver k p h)

end AlgebraicGeometry.Space
