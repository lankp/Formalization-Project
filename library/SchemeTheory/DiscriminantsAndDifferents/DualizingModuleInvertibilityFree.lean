/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleInvertibilityFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteCase
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.LocalStructure
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.TargetAway
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteProjectiveTarget
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.Bijective
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.PairingIndependence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Smooth.Flat
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.TensorProduct.Pi
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.Algebra.FiveLemma
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationIndependence
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule0BVG
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Ideal.Maximal
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Preliminaries.SheavesOfModules.InvertibleTrivialization.Basic
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus

/-!
# Further results

Results complementing `StacksFrontier.AlgebraicGeometry.Discriminant.DualizingModuleInvertibility`.
-/

@[expose] public section

universe u v w z

namespace DCAG.Discriminant

open scoped TensorProduct

/-- **Local criterion at a prime.** A finite module over the target which is flat over the base
becomes free after localizing at a prime `q` as soon as its fibre `T ⊗ M_q` over
`T = B_q / 𝔭 B_q`, `𝔭 = q ∩ A`, is free. This is the local criterion for flatness over `A_𝔭`. -/
theorem free_localizedModule_of_free_quotient
    {A B M : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsNoetherianRing B]
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [Module.Finite B M] [Module.Flat A M] (q : Ideal B) [q.IsPrime]
    (hfree : Module.Free (Localization.AtPrime q ⧸ (q.under A).map
        (algebraMap A (Localization.AtPrime q)))
      ((Localization.AtPrime q ⧸ (q.under A).map (algebraMap A (Localization.AtPrime q)))
        ⊗[Localization.AtPrime q] LocalizedModule.AtPrime q M)) :
    Module.Free (Localization.AtPrime q) (LocalizedModule.AtPrime q M) := by
  let p := q.under A
  let S := Localization.AtPrime q
  let N := LocalizedModule.AtPrime q M
  let J := p.map (algebraMap A S)
  let T := S ⧸ J
  let : Algebra (Localization.AtPrime p) S := Ideal.algebraLocalizationAtPrimeUnder q
  let : IsScalarTower A (Localization.AtPrime p) S :=
    Ideal.isScalarTower_localizationAtPrimeUnder q
  let : IsLocalHom (algebraMap (Localization.AtPrime p) S) :=
    Ideal.isLocalHom_algebraMap_localizationAtPrimeUnder q
  let : Module (Localization.AtPrime p) N :=
    Module.compHom N (algebraMap (Localization.AtPrime p) S)
  let : IsScalarTower (Localization.AtPrime p) S N :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A (Localization.AtPrime p) N :=
    IsScalarTower.of_algebraMap_smul fun a n => by
      change algebraMap (Localization.AtPrime p) S
        (algebraMap A (Localization.AtPrime p) a) • n = a • n
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_smul]
  have : Module.Flat A N := Module.Flat.of_isLocalizedModule_of_tower q.primeCompl
    (LocalizedModule.mkLinearMap q.primeCompl M)
  have : Module.Flat (Localization.AtPrime p) N :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl N).mpr
      inferInstance
  have : Module.Free T (T ⊗[S] N) := hfree
  rcases subsingleton_or_nontrivial N with _ | _
  · exact Module.Free.of_subsingleton _ _
  refine (Module.Flat.free_and_flat_of_free_maximalIdeal
    (R := Localization.AtPrime p) ?_).1
  rw [Ideal.map_maximalIdeal_eq_map_under q]
  exact Module.Free.of_equiv (LinearEquiv.extendScalarsOfSurjective
    Ideal.Quotient.mk_surjective (TensorProduct.quotTensorEquivQuotSMul N J))

section Schemes

open _root_.AlgebraicGeometry _root_.CategoryTheory
open scoped _root_.AlgebraicGeometry

noncomputable section

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### The scheme version -/

section Fibres

variable {X Y : Scheme.{u}} (f : Y ⟶ X)
  [IsNoetherian X] [IsNoetherian Y]
  [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f] [Flat f]

end Fibres

end

end Schemes

end DCAG.Discriminant

end
