/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CechKunneth/BoxSectionsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.TotalComplexQuasiIsoShift
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.DerivabilityStructureInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Factorizations.CM5a
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Mathlib.Algebra.Homology.Embedding.Basic
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.InjectiveQuasiIso
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.ComparisonToDerivedSections
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Tactic.Abel
public import Preliminaries.DerivedCategories.Resolution.InjectiveResolution
public import Preliminaries.SitesAndSheaves.CechComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.Algebra.Homology.TotalComplex
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Mathlib.Algebra.Homology.Refinements
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.DerivedCategories.StupidTruncation
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Preliminaries.ModulesOnSites.Sheaf.Algebras
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsCoextension
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.SliceSiteComparison
public import Preliminaries.CohomologyOfSheaves.InvertibleDerivedIdempotentSplitting
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.HomogeneousProdLeft
public import Preliminaries.SheavesOfModules.Differentials
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionRestriction
public import SchemeTheory.MorphismsOfSchemes.Differentials.BoxProductFunctor
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration

/-!
# The sections of a box product over a product of affine opens

Let `S` be affine, `a : X ⟶ S`, `b : Y ⟶ S`, let `ℱ` and `𝒢` be quasi-coherent, and let
`ψ : k ⟶ Γ(S, 𝒪_S)` be an isomorphism of rings. For affine opens `A ⊆ X` and `B ⊆ Y` the map
`Γ(A, ℱ) ⊗_k Γ(B, 𝒢) ⟶ Γ(pr₁⁻¹A ∩ pr₂⁻¹B, ℱ ⊠ 𝒢)`, `s ⊗ t ↦ s ⊠ t`, is bijective. This is the
statement "the result is true when `X` and `Y` are affine by the definitions (of pullbacks of
quasi-coherent modules and tensor products of quasi-coherent modules)" in the proof of
[Stacks, Tag 0BED], in degree zero; it is what identifies the Čech complex of the product covering
with the Čech complex of the presheaf `(A, B) ↦ Γ(A, ℱ) ⊗_k Γ(B, 𝒢)`.

## Main results

* `DCAG.FibreProductAffineChart.Chart.bijective_modulesPullbackUnitTop_left` and `_right`: the
  sections of `ℱ` over the first factor of a chart are the global sections of its inverse image.

## Implementation notes

The proof goes through the chart of `X ×_S Y` whose three opens are `⊤ ⊆ S`, `A` and `B`, where
`DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor` identifies the sections of `ℱ ⊠ 𝒢` with
`Γ(Spec Γ(A), ℱ) ⊗_{Γ(S)} Γ(Spec Γ(B), 𝒢)`. The tensor product over `k` and the one over `Γ(S)`
are compared by hand, along the inverse of `ψ`, as maps of abelian groups: only bijectivity is
claimed, and the two module structures never have to be identified.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct
open DCAG.ExternalTensorPullback
open CommRingCat (ofHom)

universe u

namespace DCAG.FibreProductAffineChart.Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

/-- The component at an open of an isomorphism of modules is injective. -/
private theorem injective_hom_app_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) : Function.Injective (Scheme.Modules.Hom.app e.hom U) :=
  Function.LeftInverse.injective (g := Scheme.Modules.Hom.app e.inv U)
    fun y => congrArg (fun φ : M ⟶ M ↦ Scheme.Modules.Hom.app φ U y) e.hom_inv_id

/-- Restriction between two opens that are each contained in the other is bijective. -/
private theorem bijective_presheaf_map_of_le_of_le {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Bijective (M.presheaf.map (homOfLE h).op) :=
  ⟨fun w w' hw => (presheaf_map_map_self M _ (homOfLE h') w).symm.trans
    ((congrArg (M.presheaf.map (homOfLE h').op) hw).trans (presheaf_map_map_self M _ _ w')),
    fun w => ⟨M.presheaf.map (homOfLE h').op w, presheaf_map_map_self M _ _ w⟩⟩

/-- The global section of the inverse image along `Spec Γ(X, U) ⟶ X` attached to a section over
`U` is bijective as soon as it is surjective. -/
private theorem bijective_modulesPullbackUnitTop_fromSpec {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (F : X.Modules) (h : hU.fromSpec ⁻¹ᵁ U = ⊤)
    (himg : hU.fromSpec ''ᵁ ⊤ = U)
    (hs : Function.Surjective (modulesPullbackUnitTop hU.fromSpec F U h)) :
    Function.Bijective (modulesPullbackUnitTop hU.fromSpec F U h) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  refine ⟨fun s s' hss => (bijective_presheaf_map_of_le_of_le F himg.le himg.ge).1 ?_, hs⟩
  have e := fun s => modulesPullbackUnitTop_restrictFunctorIsoPullback hU.fromSpec F U h s himg.le
  exact injective_hom_app_of_iso _ ⊤ (((e s).symm.trans hss).trans (e s'))

/-- **The sections of a module over the first factor of a chart are the global sections of its
inverse image.** -/
theorem bijective_modulesPullbackUnitTop_left (F : X.Modules) :
    Function.Bijective
      (modulesPullbackUnitTop c.fromSpecLeft F c.left c.preimage_fromSpecLeft_left) :=
  bijective_modulesPullbackUnitTop_fromSpec _ F _ c.image_fromSpecLeft_top
    (c.surjective_modulesPullbackUnitTop_left F)

/-- **The sections of a module over the second factor of a chart are the global sections of its
inverse image.** -/
theorem bijective_modulesPullbackUnitTop_right (G : Y.Modules) :
    Function.Bijective
      (modulesPullbackUnitTop c.fromSpecRight G c.right c.preimage_fromSpecRight_right) :=
  bijective_modulesPullbackUnitTop_fromSpec _ G _ c.image_fromSpecRight_top
    (c.surjective_modulesPullbackUnitTop_right G)

attribute [local instance] DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] leftModuleAlg leftModuleBase leftTower
attribute [local instance] rightModuleAlg rightModuleBase rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower
attribute [local instance] boxModuleAlg boxModuleBase boxTower

/-- The inverse of the comparison of the restriction along a chart with the inverse image along
it, followed by the comparison, is the identity on the global sections of the inverse image. -/
theorem restrictFunctorIsoPullback_app_hom_inv [Algebra Γ(S, c.base) Γ(X, c.left)]
    [Algebra Γ(S, c.base) Γ(Y, c.right)]
    (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
    (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)
    (M : (pullback a b).Modules)
    (y : Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤)) :
    Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctorIsoPullback ((c.specIso hl hr).inv ≫ c.ι)).app M).hom ⊤
        (Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctorIsoPullback
            ((c.specIso hl hr).inv ≫ c.ι)).app M).inv ⊤ y) = y :=
  congrArg
    (fun φ : (Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M ⟶
        (Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M ↦
      Scheme.Modules.Hom.app φ ⊤ y)
    ((Scheme.Modules.restrictFunctorIsoPullback ((c.specIso hl hr).inv ≫ c.ι)).app M).inv_hom_id

end DCAG.FibreProductAffineChart.Chart

end
