/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyGlobalSectionScalar/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear
public import Preliminaries.MoreOnAlgebra.DerivedLinear
public import SchemeTheory.Schemes.ModuleGlobalSections

/-!
# Multiplication by a global function on sheaves of modules and on cohomology

Let `X` be a scheme and `a ∈ Γ(X, 𝒪_X)`. Multiplication by `a` is an endomorphism of every sheaf of
modules, natural in the sheaf. The category of `𝒪_X`-modules is therefore `Γ(X, 𝒪_X)`-linear, and so
are the functor of global sections and its right derived functors.

## Main definitions

* `AlgebraicGeometry.globalSmul`: multiplication of a sheaf of modules by a global function.

## Main results

* `AlgebraicGeometry.linearModules`: the category of `𝒪_X`-modules is `Γ(X, 𝒪_X)`-linear.
* `AlgebraicGeometry.rightDerived_moduleGlobalSections_linear`: the functors `Hᵖ(X, -)` are
  `Γ(X, 𝒪_X)`-linear.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-- The restriction of a global function to an open. -/
def restrictTop (a : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) :=
  X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a

/-- The compatible family of restrictions of a global function to all opens. -/
def globalRestrictFamily (a : Γ(X, ⊤)) :
    (X.ringCatSheaf.obj ⋙ forget RingCat).sections where
  val U := restrictTop a U.unop
  property {U V} i := by
    have h : (homOfLE (le_top : U.unop ≤ ⊤)).op ≫ i = (homOfLE (le_top : V.unop ≤ ⊤)).op :=
      Subsingleton.elim _ _
    change (X.presheaf.map i) (restrictTop a U.unop) = restrictTop a V.unop
    unfold restrictTop
    conv_rhs => rw [← h, X.presheaf.map_comp]
    rfl

/-- Restricting a global function to the whole space gives it back. -/
theorem restrictTop_top (a : Γ(X, ⊤)) : restrictTop a (⊤ : X.Opens) = a := by
  simp [restrictTop]

/-- Multiplication of a sheaf of modules by a global function `a`, an endomorphism. -/
def globalSmul (a : Γ(X, ⊤)) (M : X.Modules) : M ⟶ M :=
  (DCAG.SheafOfModules.globalSectionToEnd X.ringCatSheaf (globalRestrictFamily a)).asHom.app M

/-- On sections over `U`, `globalSmul a M` is multiplication by the restriction of `a` to `U`. -/
theorem globalSmul_app (a : Γ(X, ⊤)) (M : X.Modules) (U : X.Opens) (x : Γ(M, U)) :
    (globalSmul a M).app U x = restrictTop a U • x :=
  DCAG.SheafOfModules.globalSectionToEnd_apply X.ringCatSheaf (globalRestrictFamily a) M
    (op U) x

/-- On global sections, `globalSmul a M` is multiplication by `a`. -/
theorem globalSmul_app_top (a : Γ(X, ⊤)) (M : X.Modules) (x : Γ(M, ⊤)) :
    (globalSmul a M).app ⊤ x = a • x := by
  rw [globalSmul_app, restrictTop_top]

/-- Multiplication by a global function is natural in the sheaf of modules. -/
theorem comp_globalSmul (a : Γ(X, ⊤)) {M N : X.Modules} (φ : M ⟶ N) :
    φ ≫ globalSmul a N = globalSmul a M ≫ φ :=
  (DCAG.SheafOfModules.globalSectionToEnd X.ringCatSheaf
    (globalRestrictFamily a)).asHom.naturality φ

/-- Multiplication by `1` is the identity. -/
theorem globalSmul_one (M : X.Modules) : globalSmul (1 : Γ(X, ⊤)) M = 𝟙 M := by
  ext U x
  have h : restrictTop (1 : Γ(X, ⊤)) U = 1 := map_one _
  exact (globalSmul_app _ _ _ _).trans (h ▸ one_smul _ x)

/-- Multiplication by `a * b` is multiplication by `a` followed by multiplication by `b`. -/
theorem globalSmul_mul (a b : Γ(X, ⊤)) (M : X.Modules) :
    globalSmul (a * b) M = globalSmul a M ≫ globalSmul b M := by
  ext U x
  have h : restrictTop (a * b) U = restrictTop a U * restrictTop b U := map_mul _ _ _
  change _ = (globalSmul b M).app U ((globalSmul a M).app U x)
  rw [globalSmul_app, globalSmul_app, globalSmul_app, h, mul_comm, mul_smul]

/-- Multiplication by a global function is additive in the function. -/
theorem globalSmul_add (a b : Γ(X, ⊤)) (M : X.Modules) :
    globalSmul (a + b) M = globalSmul a M + globalSmul b M := by
  ext U x
  have h : restrictTop (a + b) U = restrictTop a U + restrictTop b U := map_add _ _ _
  change _ = (globalSmul a M).app U x + (globalSmul b M).app U x
  rw [globalSmul_app, globalSmul_app, globalSmul_app, h, add_smul]

/-- Multiplication by `0` is the zero morphism. -/
theorem globalSmul_zero (M : X.Modules) : globalSmul (0 : Γ(X, ⊤)) M = 0 := by
  ext U x
  have h : restrictTop (0 : Γ(X, ⊤)) U = 0 := map_zero _
  exact (globalSmul_app _ _ _ _).trans (h ▸ zero_smul _ x)

/-- Morphisms of `𝒪_X`-modules are a module over the ring of global functions. -/
instance homModule (M N : X.Modules) : Module ↥Γ(X, ⊤) (M ⟶ N) where
  smul a φ := globalSmul a M ≫ φ
  one_smul φ := by
    change globalSmul (1 : Γ(X, ⊤)) M ≫ φ = φ
    rw [globalSmul_one, Category.id_comp]
  mul_smul a b φ := by
    change globalSmul (a * b) M ≫ φ = globalSmul a M ≫ globalSmul b M ≫ φ
    rw [globalSmul_mul, Category.assoc]
  smul_zero a := by
    change globalSmul a M ≫ (0 : M ⟶ N) = 0
    simp
  smul_add a φ ψ := by
    change globalSmul a M ≫ (φ + ψ) = globalSmul a M ≫ φ + globalSmul a M ≫ ψ
    simp
  add_smul a b φ := by
    change globalSmul (a + b) M ≫ φ = globalSmul a M ≫ φ + globalSmul b M ≫ φ
    rw [globalSmul_add, Preadditive.add_comp]
  zero_smul φ := by
    change globalSmul (0 : Γ(X, ⊤)) M ≫ φ = 0
    rw [globalSmul_zero, Limits.zero_comp]

/-- The category of `𝒪_X`-modules is `Γ(X, ⊤)`-linear. -/
instance linearModules : Linear ↥Γ(X, ⊤) X.Modules where
  smul_comp M N P a φ ψ := by
    change (globalSmul a M ≫ φ) ≫ ψ = globalSmul a M ≫ φ ≫ ψ
    rw [Category.assoc]
  comp_smul M N P φ a ψ := by
    change φ ≫ globalSmul a N ≫ ψ = globalSmul a M ≫ φ ≫ ψ
    rw [← Category.assoc, comp_globalSmul, Category.assoc]

/-- Global sections is a `Γ(X, ⊤)`-linear functor. -/
instance moduleGlobalSections_linear (X : Scheme.{u}) :
    Functor.Linear ↥Γ(X, ⊤) (moduleGlobalSections X) where
  map_smul {M N} φ a := by
    change (moduleGlobalSections X).map (globalSmul a M ≫ φ) = _
    rw [Functor.map_comp]
    have h : (moduleGlobalSections X).map (globalSmul a M) = a • 𝟙 _ := by
      ext x
      exact globalSmul_app_top a M x
    rw [h, Linear.smul_comp, Category.id_comp]

/-- The right derived functors of global sections are `Γ(X, ⊤)`-linear. -/
instance rightDerived_moduleGlobalSections_linear (X : Scheme.{u}) (p : ℕ) :
    Functor.Linear ↥Γ(X, ⊤) ((moduleGlobalSections X).rightDerived p) :=
  DCAG.DerivedLinear.rightDerived_linear _ p

end AlgebraicGeometry

end
