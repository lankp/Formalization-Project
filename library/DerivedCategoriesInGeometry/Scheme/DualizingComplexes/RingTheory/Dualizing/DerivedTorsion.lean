/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.MoreOnAlgebra.IPowerTorsion

/-!
# Complexes with power torsion cohomology

Let `I` be a finitely generated ideal of a ring `A`. The `I`-power torsion modules form a Serre
class, and the complexes with `I`-power torsion cohomology form a full subcategory of `D(A)`.

## Main definitions

* `Dualizing.powerTorsionModuleProperty`: the `I`-power torsion modules.
* `Dualizing.PowerTorsionDerivedCategory`: the complexes with `I`-power torsion cohomology.
* `Dualizing.mapDerivedCategoryHomologyIso`: an exact functor commutes with cohomology.

## References

* [Stacks Project, Tag 0A6L](https://stacks.math.columbia.edu/tag/0A6L)
* [Stacks Project, Tag 0A6N](https://stacks.math.columbia.edu/tag/0A6N)
* [Stacks Project, Tag 0A6P](https://stacks.math.columbia.edu/tag/0A6P)
* [Stacks Project, Tag 06UR](https://stacks.math.columbia.edu/tag/06UR)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w w' t t'

namespace Dualizing

/-- The functor on derived categories induced by an exact functor commutes with cohomology. -/
noncomputable def mapDerivedCategoryHomologyIso
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F]
    [Limits.PreservesFiniteColimits F] (i : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i ≅
      DerivedCategory.homologyFunctor C i ⋙ F := by
  let e : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) i ≅
      HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) i ⋙ F :=
    NatIso.ofComponents (fun P ↦ (P.sc i).mapHomologyIso F) (fun φ ↦
      ShortComplex.mapHomologyIso_hom_naturality
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) i).map φ) F)
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D i))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor C i ⋙ F)) _ _
    (Functor.isoWhiskerRight F.mapDerivedCategoryFactors (DerivedCategory.homologyFunctor D i) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors D i) ≪≫ e ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C i).symm F)

section Comparison

open Limits ZeroObject

/-- The property of an `A`-module to be `I`-power torsion. The generation hypothesis is an argument
so that the Serre class below is an instance. -/
def powerTorsionModuleProperty (A : Type u) [CommRing A] (I : Ideal A) (_hI : I.FG) :
    ObjectProperty (ModuleCat.{v} A) :=
  fun M ↦ Module.IsIPowerTorsion A M I

/-- The `I`-power torsion modules form a Serre class if `I` is finitely generated. -/
instance powerTorsionModuleProperty_isSerreClass
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (powerTorsionModuleProperty A I hI).IsSerreClass where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _, by
      intro m
      exact ⟨1, Nat.zero_lt_one, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [powerTorsionModuleProperty,
      Module.isIPowerTorsion_iff_support_subset A S.X₂ I hI]
    rw [Module.support_of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      hS.moduleCat_injective_f hS.moduleCat_surjective_g]
    exact Set.union_subset
      ((Module.isIPowerTorsion_iff_support_subset A S.X₁ I hI).mp h₁)
      ((Module.isIPowerTorsion_iff_support_subset A S.X₃ I hI).mp h₃)
  prop_of_mono {X Y} f _ hY := by
    rw [powerTorsionModuleProperty,
      Module.isIPowerTorsion_iff_support_subset A X I hI]
    exact (Module.support_subset_of_injective f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance)).trans
      ((Module.isIPowerTorsion_iff_support_subset A Y I hI).mp hY)
  prop_of_epi {X Y} f _ hX := by
    rw [powerTorsionModuleProperty,
      Module.isIPowerTorsion_iff_support_subset A Y I hI]
    exact (Module.support_subset_of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp inferInstance)).trans
      ((Module.isIPowerTorsion_iff_support_subset A X I hI).mp hX)

/-- The inclusion of the `I`-power torsion modules preserves finite limits. -/
instance powerTorsionModuleProperty_preservesFiniteLimits
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    PreservesFiniteLimits (powerTorsionModuleProperty A I hI).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of the `I`-power torsion modules preserves finite colimits. -/
instance powerTorsionModuleProperty_preservesFiniteColimits
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    PreservesFiniteColimits (powerTorsionModuleProperty A I hI).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The property of an object of `D(A)` that its cohomology modules are `I`-power torsion. -/
def derivedPowerTorsionProperty (A : Type u) [CommRing A] (I : Ideal A) (_hI : I.FG) :
    ObjectProperty (DerivedCategory (ModuleCat.{v} A)) :=
  fun K ↦ ∀ i : ℤ,
    Module.IsIPowerTorsion A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K) I

/-- The full subcategory of `D(A)` of the complexes with `I`-power torsion cohomology. It is
reducible so that the structure of a full subcategory applies. -/
abbrev PowerTorsionDerivedCategory
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :=
  (derivedPowerTorsionProperty A I hI).FullSubcategory

end Derived

end Comparison

end Dualizing
