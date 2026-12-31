/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/RelativeExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalizationTransportModels
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.OpenLocus
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.AtPrime.Criterion
public import Preliminaries.CommutativeAlgebra.EssentialFiniteness.Defs
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjectiveLocalize
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.FiniteTypeModel
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.ModulesOnSites.ExtendScalarsBaseRing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Devissage.DerivedHomCoproductsLargeUniverse
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizedExt
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.DerivedHomology
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import Preliminaries.MoreOnAlgebra.Perfect.Duality.TensorHom
public import Preliminaries.MoreOnAlgebra.PerfectPresentation
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Tensor
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.BaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Representative
public import Preliminaries.MoreOnAlgebra.TensorBaseChangeMorEqLax.LaxIdentification
public import Preliminaries.MoreOnAlgebra.TensorComparisonChainIdentityVanishing
public import Preliminaries.MoreOnAlgebra.TensorComparisonFactors
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsTotalComp
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorFunctoriality
public import Preliminaries.MoreOnAlgebra.Tor.IteratedDerivedChangeOfRings
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Noetherian models of flat ring maps

## Main results

* `Dualizing.exists_noetherianFlatModel`: a flat ring map of finite presentation is the base change
  of a flat ring map of finite presentation of Noetherian rings.

## References

* [Stacks Project, Tag 0E2F](https://stacks.math.columbia.edu/tag/0E2F)
* [Stacks Project, Tag 0E2C](https://stacks.math.columbia.edu/tag/0E2C)
* [Stacks Project, Tag 0E2E](https://stacks.math.columbia.edu/tag/0E2E)
* [Stacks Project, Tag 0E1U](https://stacks.math.columbia.edu/tag/0E1U)
* [Stacks Project, Tag 0BZV](https://stacks.math.columbia.edu/tag/0BZV)
* [Stacks Project, Tag 00R1](https://stacks.math.columbia.edu/tag/00R1)
* [Stacks Project, Tag 02JO](https://stacks.math.columbia.edu/tag/02JO)
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct
attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- A flat ring map `R → A` of finite presentation is the base change along a ring map `R₁ → R` of a
flat ring map `R₁ → A₁` of finite presentation of Noetherian rings. -/
@[sga "1 VIII 3.6" "(ii) ⇒ (i), partial"]
theorem exists_noetherianFlatModel (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] [Algebra.FinitePresentation R A] :
    ∃ (R₁ A₁ : Type u) (_ : CommRing R₁) (_ : CommRing A₁) (_ : Algebra R₁ A₁)
      (_ : Algebra R₁ R),
      IsNoetherianRing R₁ ∧ IsNoetherianRing A₁ ∧ Module.Flat R₁ A₁ ∧
        Algebra.FinitePresentation R₁ A₁ ∧
        letI : Algebra R (A₁ ⊗[R₁] R) := Algebra.TensorProduct.rightAlgebra
        Nonempty (A₁ ⊗[R₁] R ≃ₐ[R] A) := by
  classical
  obtain ⟨R₀, A₀, M₀, _, _, _, _, _, _, _, _, f, hftR₀, hftA₀, _, hpush, hbase⟩ :=
    Algebra.exists_subring_finiteType_int_isPushout_isBaseChange (R := R) (S := A) A
  obtain ⟨i, hi⟩ := by
    let : Module A₀ A := (Algebra.toModule : Module A₀ A)
    let : IsScalarTower A₀ A A :=
      IsScalarTower.of_algebraMap_smul fun _ _ ↦ by simp [Algebra.smul_def]
    have hflat (q : PrimeSpectrum A) :
        Module.Flat R (TensorProduct A₀ (Localization.AtPrime q.asIdeal) A₀) :=
      (Module.flat_localizedModule_atPrime_iff_of_isBaseChange (Algebra.linearMap A₀ A)
          (IsBaseChange.linearMap A₀ A) q.asIdeal).mp
        (Module.Flat.of_isLocalizedModule_of_tower (R := R) q.asIdeal.primeCompl
          (LocalizedModule.mkLinearMap q.asIdeal.primeCompl A))
    exact Algebra.FiniteTypeSystem.exists_flat_stage R₀ A₀ A₀ hflat
  let R₁ := Algebra.FiniteTypeSystem.Base R₀ i
  let A₁ := Algebra.FiniteTypeSystem.Ring R₀ A₀ i
  have : Algebra.IsPushout R₁ R A₁ A := Algebra.FiniteTypeSystem.ringToRing_isPushout R₀ A₀ i
  let : Algebra R (A₁ ⊗[R₁] R) := Algebra.TensorProduct.rightAlgebra
  let : Algebra A₀ A₁ := Algebra.TensorProduct.rightAlgebra
  have : Module.Flat R₁ A₁ :=
    have : Module.Flat R₁ (A₁ ⊗[A₀] A₀) := hi
    .of_linearEquiv ((Algebra.TensorProduct.rid A₀ A₁ A₁).toLinearEquiv.restrictScalars R₁).symm
  have : IsNoetherianRing R₁ := Algebra.FiniteType.isNoetherianRing ℤ R₁
  exact ⟨R₁, A₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Algebra.FiniteType.isNoetherianRing R₁ A₁, inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance,
    ⟨(Algebra.TensorProduct.commRight R₁ R A₁).symm.trans (Algebra.IsPushout.equiv R₁ R A₁ A)⟩⟩

end Dualizing
