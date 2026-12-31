/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.DerivedCategories.DerivedCategory.ExactDerivedHomologyComposition
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact

/-!
# Extension by zero and restriction on unbounded derived categories

Let `X` be a ringed space and `U ⊆ X` an open subset. Extension by zero `j_!` and restriction `j^*`
of sheaves of modules are exact and adjoint, so the functors `D(j_!)` and `D(j^*)` on unbounded
derived categories are adjoint ([Stacks, Tag 08BT]).

## Main definitions

* `CategoryTheory.Adjunction.mapDerivedCategory`: an adjunction between exact functors gives one
  between the induced functors on derived categories.
* `CategoryTheory.Adjunction.fullyFaithfulMapDerivedCategory`: if the unit is an isomorphism, then
  the left adjoint is fully faithful on derived categories.
* `DCAG.ExtensionByZero.fullyFaithfulMapDerivedCategoryJShriek`: extension by zero is fully faithful
  on derived categories.

## Main results

* `CategoryTheory.mapDerivedCategoryAdjunction_unit_app_Q`: the unit of the derived adjunction at
  the image of a complex.
* `DCAG.ExtensionByZero.jStar_additive_and_exact`,
  `DCAG.ExtensionByZero.jShriek_additive_and_exact`: restriction to an open subset and extension by
  zero are exact.

## References

* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
* [Stacks Project, Tag 00A7](https://stacks.math.columbia.edu/tag/00A7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace CategoryTheory.Adjunction

/-- An adjunction between exact additive functors of abelian categories induces an adjunction
between the functors on the derived categories. -/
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

/-- Let $F$ be left adjoint to $G$, both exact.  If the unit is an isomorphism, then $F$ is fully
faithful on derived categories. -/
noncomputable def fullyFaithfulMapDerivedCategory
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (adj : F ⊣ G) [IsIso adj.unit] :
    F.mapDerivedCategory.FullyFaithful :=
  haveI := comp_preservesFiniteLimits F G
  haveI := comp_preservesFiniteColimits F G
  haveI := adj.mapDerivedCategory.isIso_unit_of_iso
    (DCAG.DerivedFunctor.mapDerivedCategoryCompIso F G ≪≫
      DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ (asIso adj.unit).symm ≪≫
      DCAG.Homology.mapDerivedCategoryIdIso)
  adj.mapDerivedCategory.fullyFaithfulLOfIsIsoUnit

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
  simp only [CategoryTheory.Adjunction.mapDerivedCategory, Adjunction.localization_unit_app,
    CatCommSq.iso, Iso.symm_hom]
  exact congrArg (DerivedCategory.Q.map · ≫ _) (HomologicalComplex.hom_ext _ _ fun _ ↦ rfl)

end CategoryTheory

namespace DCAG.ExtensionByZero

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts
  preservesBinaryBiproducts_of_preservesBinaryProducts

/-- Restriction to an open subset is additive and preserves finite limits and finite colimits. -/
lemma jStar_additive_and_exact {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) :
    (ExtensionByZeroModules.jStar V O).Additive ∧
      PreservesFiniteLimits (ExtensionByZeroModules.jStar V O) ∧
      PreservesFiniteColimits (ExtensionByZeroModules.jStar V O) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Extension by zero from an open subset is additive and preserves finite limits and finite
colimits. -/
@[sga "4 XVII 5.1.3" "partial"]
lemma jShriek_additive_and_exact {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (V : Opens X) :
    (ExtensionByZeroModules.jShriek V O).Additive ∧
      PreservesFiniteLimits (ExtensionByZeroModules.jShriek V O) ∧
      PreservesFiniteColimits (ExtensionByZeroModules.jShriek V O) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Extension by zero from an open subset is fully faithful on derived categories. -/
noncomputable def fullyFaithfulMapDerivedCategoryJShriek {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X) :
    (ExtensionByZeroModules.jShriek U O).mapDerivedCategory.FullyFaithful :=
  haveI := ExtensionByZeroModules.isIso_jShriekAdjunction_unit U O
  (ExtensionByZeroModules.jShriekAdjunction U O).fullyFaithfulMapDerivedCategory

end DCAG.ExtensionByZero
