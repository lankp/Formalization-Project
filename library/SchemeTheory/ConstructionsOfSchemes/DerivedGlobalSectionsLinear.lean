/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedGlobalSectionsLinear.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.DerivedGlobalSections
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.ModulesOnSites.Sheaf.BaseRingLinear

/-!
# Derived global sections over a ring are linear

Let `X` be a scheme over a commutative ring `A`. Then the category of `𝒪_X`-modules and its derived
category are `A`-linear, and the functors `Γ(X, -)` and `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` are `A`-linear.

## Main definitions

* `AlgebraicGeometry.Scheme.linearOver`: the `A`-linear structure on `𝒪_X`-modules.

## Main results

* `AlgebraicGeometry.globalSectionsOver_linearOver`: global sections are `A`-linear.
* `AlgebraicGeometry.derivedGlobalSectionsOver_linearOver`: derived global sections are `A`-linear.
-/

-- The locally small models of `D(A)` and `D(𝒪_X)` are not global instances
-- (`Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`).
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The `A`-linear structure on the category of `𝒪_X`-modules of a scheme `f : X ⟶ Spec A`: scalars
act through `A ⟶ Γ(X, 𝒪_X)`. -/
@[instance_reducible]
def Scheme.linearOver : Linear A X.Modules :=
  Scheme.linearOfRingHom.{u, u} X A ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom

/-- The functor of global sections over `A` is `A`-linear for the structure
`AlgebraicGeometry.Scheme.linearOver`. -/
theorem globalSectionsOver_linearOver :
    letI := Scheme.linearOver f
    Functor.Linear A (globalSectionsOver f) := by
  let := Scheme.linearOver f
  refine ⟨fun {M N} g a ↦ ?_⟩
  ext x
  exact Scheme.smul_val_app_top X A ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a g x

/-- The unbounded derived functor of global sections over `A` is `A`-linear for the structure
`AlgebraicGeometry.Scheme.linearOver`. -/
theorem derivedGlobalSectionsOver_linearOver :
    letI := Scheme.linearOver f
    Functor.Linear A (derivedGlobalSectionsOver f) := by
  let := Scheme.linearOver f
  have := globalSectionsOver_linearOver f
  exact Functor.IsRightDerivedFunctor.linear A (derivedGlobalSectionsOver f)
    (derivedGlobalSectionsOverUnit f) (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

end AlgebraicGeometry
