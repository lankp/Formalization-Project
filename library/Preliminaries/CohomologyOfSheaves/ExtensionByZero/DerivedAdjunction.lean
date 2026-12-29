/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
import Preliminaries.Tags.StacksAttribute

/-!
# Extension by zero and restriction on unbounded derived categories

Let `X` be a ringed space and `U ⊆ X` an open subset, with `j_! ⊣ j^*` the
extension-by-zero/restriction adjunction between sheaves of `O|_U`-modules on `U` and sheaves of
`O`-modules on `X`. Both functors are exact, and the induced functors on the unbounded derived
categories are again adjoint: `D(j_!) ⊣ D(j^*)`.

## Main definitions

* `CategoryTheory.Adjunction.mapDerivedCategory`: the derived form of an adjunction between
  exact additive functors of abelian categories with derived categories.

## Main results

* `CategoryTheory.mapDerivedCategoryAdjunction_unit_app_Q`: the unit of the derived adjunction
  on the image of a complex.
* `DCAG.ExtensionByZero.jStar_additive_and_exact`: restriction to an open subset is exact.
* `DCAG.ExtensionByZero.jShriek_additive_and_exact`: extension by zero from an open subset is
  exact.

## References

* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
* [Stacks Project, Tag 00A7](https://stacks.math.columbia.edu/tag/00A7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace CategoryTheory.Adjunction

/-- An adjunction between exact additive functors of abelian categories with derived
categories induces an adjunction between the derived functors. -/
@[sga "4 XVII 5.1.3" "more general"]
noncomputable def mapDerivedCategory
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  let : CatCommSq (F.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q F.mapDerivedCategory :=
    ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (ComplexShape.up ℤ))
      DerivedCategory.Q DerivedCategory.Q G.mapDerivedCategory :=
    ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (adj.mapHomologicalComplex (ComplexShape.up ℤ)).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (ComplexShape.up ℤ)) _ _

end CategoryTheory.Adjunction

namespace CategoryTheory

/-- The unit of the derived adjunction, on the image of a complex. -/
theorem mapDerivedCategoryAdjunction_unit_app_Q
    {A B : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [Category* B] [Abelian B] [HasDerivedCategory B]
    {F : A ⥤ B} {G : B ⥤ A} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G) (X : CochainComplex A ℤ) :
    (CategoryTheory.Adjunction.mapDerivedCategory adj).unit.app
        (DerivedCategory.Q.obj X) =
      DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex adj.unit (ComplexShape.up ℤ)).app X) ≫
        G.mapDerivedCategoryFactors.inv.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X) ≫
          G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app X) := by
  simp only [CategoryTheory.Adjunction.mapDerivedCategory,
    Adjunction.localization_unit_app]
  rfl

end CategoryTheory

namespace DCAG.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Restriction to an open subset is exact: it is additive and preserves finite limits and
finite colimits. -/
public lemma jStar_additive_and_exact {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) :
    (ExtensionByZeroModules.jStar V O).Additive ∧
      PreservesFiniteLimits (ExtensionByZeroModules.jStar V O) ∧
      PreservesFiniteColimits (ExtensionByZeroModules.jStar V O) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Extension by zero from an open subset is exact: it is additive and preserves finite limits
and finite colimits. -/
@[sga "4 XVII 5.1.3" "partial"]
public lemma jShriek_additive_and_exact {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) :
    (ExtensionByZeroModules.jShriek V O).Additive ∧
      PreservesFiniteLimits (ExtensionByZeroModules.jShriek V O) ∧
      PreservesFiniteColimits (ExtensionByZeroModules.jShriek V O) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end DCAG.ExtensionByZero
