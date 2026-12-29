/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedTorsion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Derived torsion for a finitely generated ideal (Stacks chapter Dualizing Complexes)

Let `I` be a finitely generated ideal of a commutative ring `A`. The modules that are
`I`-power torsion — every element is annihilated by some positive power of `I` — form a Serre
subcategory of `A`-modules, so they are an abelian category with an exact inclusion into
`Mod(A)`. This file assembles the derived picture.

First, the inclusion induces a canonical comparison functor from the derived category of
`I`-power-torsion modules to the full subcategory of `D(A)` cut out by the objects all of
whose cohomology modules are `I`-power torsion. That comparison is an isomorphism on `Hom`
and on `Ext¹` between modules placed in degree zero: an extension of two `I`-power-torsion
modules is again `I`-power torsion, so the two categories compute the same `Ext¹`. These are
parts (1) and (2) of Stacks 0A6P.

In degree `2` the comparison is no longer surjective, which is part (3) of Stacks 0A6P, and the
comparison functor is therefore not an equivalence, which is part (4). The counterexample is in
`StacksFrontier.RingTheory.Dualizing.TorsionExtCounterexample`; what this file contributes to it is
the implication between the two parts, `Extⁿ` being bijective in every degree whenever the
comparison functor is an equivalence.

Second, the `I`-power-torsion submodule functor `Γ_I` (Mathlib's `Ideal.primaryComponent`) is
right adjoint to the inclusion, and this adjunction derives: the total right derived functor
`RΓ_I`, which is local cohomology, is right adjoint to the derived inclusion.

## Main definitions

* `Dualizing.powerTorsionModuleProperty` — the property of an `A`-module of being `I`-power
  torsion, indexed by a finite-generation witness so that the Serre structure is canonical.
* `Dualizing.derivedPowerTorsionProperty` — the property that every cohomology module of an
  object of `D(A)` is `I`-power torsion.
* `Dualizing.PowerTorsionDerivedCategory` — the corresponding full subcategory of `D(A)`.
The normalized derived adjunction itself, and the canonical derived map `RΓ_I → id` it supplies,
are `Dualizing.derivedPowerTorsionAdjunction` and `Dualizing.derivedPowerTorsionCounit` in
`StacksFrontier.RingTheory.Dualizing.DerivedTorsionCounit`.

## Implementation notes

The finite-generation witness is an argument of `powerTorsionModuleProperty` and
`derivedPowerTorsionProperty`. Their values do not depend on it, but retaining it in the type
lets Lean infer the Serre structure that the source derived category needs; proof irrelevance
makes the choice immaterial.

`powerTorsionComparison` is the lift of the derived functor of the Serre inclusion, so its
composite with the inclusion of the target full subcategory is definitionally the usual
derived functor; `powerTorsionComparisonCompInclusionIso` records that factorization. The
`Hom` comparison is phrased as the map on morphisms of that derived functor, which records its
canonical, natural character.

For `RΓ_I` the module universe is enlarged to `max u v`, as required by the available
construction of enough injectives, and the existence of the total right derived functor comes
from K-injective resolutions of unbounded complexes.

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

/-- An exact functor read on derived categories commutes with cohomology degree by degree. -/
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

/-- The object property on `A`-modules of being `I`-power torsion. The finite-generation
hypothesis is retained as an index so that the associated Serre structure is canonical. -/
def powerTorsionModuleProperty (A : Type u) [CommRing A] (I : Ideal A) (_hI : I.FG) :
    ObjectProperty (ModuleCat.{v} A) :=
  fun M ↦ IsIPowerTorsion A M I

/-- For a finitely generated ideal `I`, the `I`-power-torsion modules form a Serre subcategory. -/
instance powerTorsionModuleProperty_isSerreClass
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    (powerTorsionModuleProperty A I hI).IsSerreClass where
  exists_zero := ⟨ModuleCat.of A PUnit, ModuleCat.isZero_of_subsingleton _, by
      intro m
      exact ⟨1, Nat.zero_lt_one, fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    rw [powerTorsionModuleProperty,
      isIPowerTorsion_iff_support_subset A S.X₂ I hI]
    rw [Module.support_of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact)
      hS.moduleCat_injective_f hS.moduleCat_surjective_g]
    exact Set.union_subset
      ((isIPowerTorsion_iff_support_subset A S.X₁ I hI).mp h₁)
      ((isIPowerTorsion_iff_support_subset A S.X₃ I hI).mp h₃)
  prop_of_mono {X Y} f _ hY := by
    rw [powerTorsionModuleProperty,
      isIPowerTorsion_iff_support_subset A X I hI]
    exact (Module.support_subset_of_injective f.hom
      ((ModuleCat.mono_iff_injective f).mp inferInstance)).trans
      ((isIPowerTorsion_iff_support_subset A Y I hI).mp hY)
  prop_of_epi {X Y} f _ hX := by
    rw [powerTorsionModuleProperty,
      isIPowerTorsion_iff_support_subset A Y I hI]
    exact (Module.support_subset_of_surjective f.hom
      ((ModuleCat.epi_iff_surjective f).mp inferInstance)).trans
      ((isIPowerTorsion_iff_support_subset A X I hI).mp hX)

/-- The inclusion of `I`-power-torsion `A`-modules into all `A`-modules preserves finite limits. -/
instance powerTorsionModuleProperty_preservesFiniteLimits
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    PreservesFiniteLimits (powerTorsionModuleProperty A I hI).ι :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of `I`-power-torsion `A`-modules into all `A`-modules preserves finite colimits.
-/
instance powerTorsionModuleProperty_preservesFiniteColimits
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :
    PreservesFiniteColimits (powerTorsionModuleProperty A I hI).ι :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- The property on `D(A)` that every cohomology module is `I`-power torsion. -/
def derivedPowerTorsionProperty (A : Type u) [CommRing A] (I : Ideal A) (_hI : I.FG) :
    ObjectProperty (DerivedCategory (ModuleCat.{v} A)) :=
  fun K ↦ ∀ i : ℤ,
    IsIPowerTorsion A ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K) I

/-- The full subcategory of `D(A)` whose objects have `I`-power-torsion cohomology. -/
abbrev PowerTorsionDerivedCategory
    (A : Type u) [CommRing A] (I : Ideal A) (hI : I.FG) :=
  (derivedPowerTorsionProperty A I hI).FullSubcategory

end Derived

end Comparison

end Dualizing
