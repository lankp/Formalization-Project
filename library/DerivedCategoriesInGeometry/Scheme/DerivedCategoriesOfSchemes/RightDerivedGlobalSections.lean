/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedGlobalSectionsToSpecGamma
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedFunctorSingleRightDerived
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Derived global sections and the cohomology of a module

For a scheme $X$ and a module $M$ on $X$, the cohomology of $R\Gamma(X, M)$ is the cohomology of $M$
computed by an injective resolution, and, for $X$ over a field $k$, it is the cohomology over $k$
after restriction of scalars.

## Main definitions

* `AlgebraicGeometry.homologyRightDerivedGlobalSectionsSingleIso`: $H^p(R\Gamma(X, M))$ is the
  classical right derived functor of the global sections.
* `AlgebraicGeometry.restrictScalarsIsoCohomologyOverField`: the comparison with the cohomology over
  a field.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry

variable (X : Scheme.{u})
  (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (Scheme.Modules.globalSections X).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RΓ)
  (hα : RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))

/-- For a right derived functor $R\Gamma$ of the global sections of a scheme $X$ and a module $M$ in
degree zero, $H^p(R\Gamma(M))$ is the classical right derived functor of the global sections at $M$,
computed by an injective resolution. -/
def homologyRightDerivedGlobalSectionsSingleIso (p : ℕ) (M : X.Modules) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) p).obj
      (RΓ.obj ((DerivedCategory.singleFunctor X.Modules 0).obj M)) ≅
      ((Scheme.Modules.globalSections X).rightDerived p).obj M :=
  have := hα
  (DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived
    (Scheme.Modules.globalSections X) RΓ α (Scheme.Modules.exists_quasiIso_isKInjective X) p).app M

/-- For a scheme $X$ over a field $k$, the cohomology $H^p(X, M)$ over $\Gamma(X, \mathcal{O}_X)$,
with its scalars restricted to $k$, is the cohomology over $k$. -/
def restrictScalarsIsoCohomologyOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (M : X.Modules) (p : ℕ) :
    (ModuleCat.restrictScalars.{u} ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom).obj
      (((Scheme.Modules.globalSections X).rightDerived p).obj M) ≅ cohomologyOverField k f M p :=
  (ModuleCat.restrictScalarsCongr (congrArg
    (fun m : Γ(Spec (.of k), ⊤) ⟶ Γ(X, ⊤) ↦ ((Scheme.ΓSpecIso (.of k)).inv ≫ m).hom)
      (Scheme.Hom.app_eq_appLE f (U := ⊤)))).app _

end AlgebraicGeometry
