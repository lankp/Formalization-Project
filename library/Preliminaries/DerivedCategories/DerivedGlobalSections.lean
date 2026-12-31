/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTilde.Basic
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall

/-!
# Derived global sections of a scheme over a ring

Let `f : X ⟶ Spec A` be a scheme over a commutative ring `A`. Every complex of `𝒪_X`-modules has a
K-injective resolution, so the derived functor of the global sections exists on the unbounded
derived category.

## Main definitions

* `AlgebraicGeometry.derivedUnitObject`: the structure sheaf in degree `0`, as an object of
  `D(𝒪_X)`.
* `AlgebraicGeometry.globalSectionsOver`: the functor of global sections with values in `A`-modules.
* `AlgebraicGeometry.derivedGlobalSectionsOver`: its right derived functor
  `RΓ(X, -) : D(𝒪_X) ⥤ D(A)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_quasiIso_isKInjective`: every complex of `𝒪_X`-modules
  has a K-injective resolution.
* `AlgebraicGeometry.Scheme.Modules.hasRightDerivedFunctor`: every functor on `K(𝒪_X)` has a right
  derived functor.

## Implementation notes

The two derived categories are arbitrary models with independent universes of morphisms.

## References

* [Stacks Project, Tag 0D5W](https://stacks.math.columbia.edu/tag/0D5W)
* [Stacks Project, Tag 079P](https://stacks.math.columbia.edu/tag/079P)
* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite

universe w₁ w₂ w v u

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Every complex of sheaves of modules on a scheme has a K-injective resolution. -/
theorem exists_quasiIso_isKInjective (X : Scheme.{u}) (K : CochainComplex X.Modules ℤ) :
    ∃ (I : CochainComplex X.Modules ℤ) (f : K ⟶ I), I.IsKInjective ∧ QuasiIso f :=
  ⟨_, (DCAG.Injectives.kInjectiveResolutionInclusion X.Modules).app K,
    inferInstance, inferInstance⟩

/-- Every functor on the homotopy category of complexes of `𝒪_X`-modules has a right derived functor
with respect to the quasi-isomorphisms. -/
theorem hasRightDerivedFunctor (X : Scheme.{u}) {H : Type v} [Category.{w} H]
    (F : HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ H) :
    F.HasRightDerivedFunctor (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  have : F.HasPointwiseRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
    (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{u, w,
      0, u + 1, v, 0} F (exists_quasiIso_isKInjective X)).1
  inferInstance

end Scheme.Modules

/-- The structure sheaf `𝒪_W` in degree `0`, as an object of `D(𝒪_W)`. -/
abbrev derivedUnitObject (W : Scheme.{u}) [HasDerivedCategory.{w₁} W.Modules] :
    DerivedCategory W.Modules :=
  (DerivedCategory.singleFunctor W.Modules 0).obj (SheafOfModules.unit W.ringCatSheaf)

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
  [HasDerivedCategory.{w₁} X.Modules] [HasDerivedCategory.{w₂} (ModuleCat.{u} A)]

/-- The global sections of a sheaf of `𝒪_X`-modules as an `A`-module, for a scheme `X` over `A`. -/
abbrev globalSectionsOver : X.Modules ⥤ ModuleCat.{u} A :=
  SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom)

/-- The functor of global sections is additive. -/
instance globalSectionsOver_additive : (globalSectionsOver f).Additive where
  map_add := rfl

/-- The functor `K(𝒪_X) ⥤ D(A)` given by the global sections in each degree. -/
abbrev homotopyGlobalSectionsOver :
    HomotopyCategory X.Modules (ComplexShape.up ℤ) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (globalSectionsOver f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The global sections of a scheme over `A` have a right derived functor on `D(𝒪_X)`. -/
instance homotopyGlobalSectionsOver_hasRightDerivedFunctor :
    (homotopyGlobalSectionsOver f).HasRightDerivedFunctor
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  Scheme.Modules.hasRightDerivedFunctor X _

/-- The derived global sections `RΓ(X, -) : D(𝒪_X) ⥤ D(A)` of a scheme over `A`. -/
abbrev derivedGlobalSectionsOver :
    DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (homotopyGlobalSectionsOver f).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The natural transformation from the global sections in each degree to the derived global
sections. -/
abbrev derivedGlobalSectionsOverUnit :
    homotopyGlobalSectionsOver f ⟶ DerivedCategory.Qh ⋙ derivedGlobalSectionsOver f :=
  (homotopyGlobalSectionsOver f).totalRightDerivedUnit DerivedCategory.Qh
    (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))

/-- The functor `derivedGlobalSectionsOver` is the right derived functor of the global sections. -/
instance derivedGlobalSectionsOver_isRightDerivedFunctor :
    (derivedGlobalSectionsOver f).IsRightDerivedFunctor (derivedGlobalSectionsOverUnit f)
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)) :=
  inferInstance

end AlgebraicGeometry

end
