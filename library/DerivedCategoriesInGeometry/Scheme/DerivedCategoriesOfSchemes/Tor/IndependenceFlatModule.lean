/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/IndependenceFlatModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.KFlat.Single
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Tor.DerivedBaseChangeComparison
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
import all Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Tor-independent base change of a module that is flat over the base

Let `T = A ⊗_R B` with `A` and `B` Tor independent over `R`. If an `A`-module `M` is flat over `R`,
then `M ⊗ᴸ_A T = M ⊗_A T`. The same holds for a complex of `A`-modules that is K-flat over `R`.

## Main results

* `RingTheory.TorIndependence.isIso_comparison_of_kFlat_restrictScalars`: the statement for
  complexes.
* `RingTheory.TorIndependence.isIso_comparison_single_of_flat`: the statement for modules.

## References

* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex.DerivedExtensionScalars
open AlgebraicGeometry.BaseChangeTorAmplitude
open scoped TensorProduct ChangeOfRings

universe u

namespace RingTheory.TorIndependence

attribute [local instance_reducible] CochainComplex.extendScalarsLarge
attribute [local instance] HasDerivedCategory.standard

/-- If `a ≫ b ≫ c` is an isomorphism and `a` and `c` are, then so is `b`. -/
private theorem isIso_mid_of_eq {C : Type*} [Category C] {W X Y Z : C}
    {a : W ⟶ X} {b : X ⟶ Y} {c : Y ⟶ Z} {u : W ⟶ Z} (h : a ≫ b ≫ c = u)
    (ha : IsIso a) (hc : IsIso c) (hu : IsIso u) : IsIso b := by
  subst h
  have := IsIso.of_isIso_comp_left a (b ≫ c)
  exact IsIso.of_isIso_comp_right b c

variable {R A B T : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing T]
  [Algebra R A] [Algebra R B] [Algebra R T] [Algebra A T] [Algebra B T]
  [IsScalarTower R A T] [IsScalarTower R B T] [Algebra.IsPushout R A B T]

/-- Let `A` and `B` be Tor independent over `R` and `T = A ⊗_R B`. If a complex `K` of `A`-modules
is K-flat over `R`, then `K ⊗ᴸ_A T ⟶ K ⊗_A T` is an isomorphism. -/
theorem isIso_comparison_of_kFlat_restrictScalars
    (hTor : TorIndependent R A B) (KM : CochainComplex (ModuleCat.{u} A) ℤ)
    (hKM : CochainComplex.KFlat
      (((ModuleCat.restrictScalars (algebraMap R A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj KM)) :
    IsIso ((totalDerivedExtensionScalars (algebraMap A T)).comparison.app KM) := by
  let Dbase := totalDerivedExtensionScalars.{u, u, u} (algebraMap R B)
  let Dtop := totalDerivedExtensionScalars.{u, u, u} (algebraMap A T)
  let sq : (algebraMap A T).comp (algebraMap R A) = (algebraMap B T).comp (algebraMap R B) :=
    (IsScalarTower.algebraMap_eq R A T).symm.trans (IsScalarTower.algebraMap_eq R B T)
  let cmp := @derivedBaseChangeComparison.{u, u, u, u, u, u + 1, u + 1, u + 1, u + 1}
    R A B T _ _ _ _ _ _ _ _
    (algebraMap R A) (algebraMap R B) (algebraMap A T) (algebraMap B T)
    sq Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
    Dbase.isLeftDerived Dtop.isLeftDerived
  have hcmp : IsIso cmp.2.1 :=
    @isIso_derivedBaseChangeComparison_of_torIndependent.{u, u, u, u, u, u + 1, u + 1, u + 1,
        u + 1}
      R A B T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hTor Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
      Dbase.isLeftDerived Dtop.isLeftDerived
  have : IsIso cmp.1 := isIso_baseChange_of_isPushout cmp.1 cmp.2.2.1
  have : IsIso ((NatTrans.mapHomologicalComplex cmp.1 (ComplexShape.up ℤ)).app KM) :=
    ((NatIso.mapHomologicalComplex (asIso cmp.1) (ComplexShape.up ℤ)).app KM).isIso_hom
  have heq := @derivedBaseChangeComparison_snd_app_comp_counit.{u, u, u, u, u, u + 1, u + 1,
      u + 1, u + 1}
    R A B T _ _ _ _ _ _ _ _
    (algebraMap R A) (algebraMap R B) (algebraMap A T) (algebraMap B T)
    sq Dbase.functor Dtop.functor Dbase.comparison Dtop.comparison
    Dbase.isLeftDerived Dtop.isLeftDerived KM
  have : IsIso ((ModuleCat.restrictScalars (algebraMap B T)).mapDerivedCategory.map
      (Dtop.comparison.app KM)) := isIso_mid_of_eq heq inferInstance (NatIso.hom_app_isIso _ _)
    (IsIso.comp_isIso' inferInstance
      (IsIso.comp_isIso' (Dbase.comparison_isIso_of_kFlat _ hKM) inferInstance))
  exact isIso_of_reflects_iso (Dtop.comparison.app KM)
    (ModuleCat.restrictScalars (algebraMap B T)).mapDerivedCategory

/-- Let `A` and `B` be Tor independent over `R` and `T = A ⊗_R B`. If an `A`-module `M` is flat over
`R`, then `M ⊗ᴸ_A T ⟶ M ⊗_A T` is an isomorphism. -/
@[sga "3 VIB 12.7" "more general"]
theorem isIso_comparison_single_of_flat
    (hTor : TorIndependent R A B) (M : ModuleCat.{u} A)
    (hM : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)) :
    IsIso ((totalDerivedExtensionScalars (algebraMap A T)).comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj M)) := by
  refine isIso_comparison_of_kFlat_restrictScalars (T := T) hTor _
    (CochainComplex.KFlat.of_iso
      ((HomologicalComplex.singleMapHomologicalComplex
        (ModuleCat.restrictScalars (algebraMap R A)) (ComplexShape.up ℤ) 0).app M).symm
      (CochainComplex.DerivedTensor.kFlat_single_of_flat _))

end RingTheory.TorIndependence

end
