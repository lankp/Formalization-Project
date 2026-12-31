/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/CechKunneth/BoxSectionsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.Categories.Abelian.DeltaFunctor.ComponentIso
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.Limits.CoproductOffDiagonal
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOfSheaves.Cech.ComplexComparison
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.SliceSiteComparison
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AcyclicCovering
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.InjectiveQuasiIso
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedSingleTensorIso
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorShiftCancel
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.LocalStalk
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.FiniteFreeRepresentation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.LocalApproximation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicGlobalSections
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftUnitorNaturality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Preliminaries.CommutativeAlgebra.LocalRing.IdempotentElem
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.DerivedCategories.TotalComplexQuasiIsoShift
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.HomologicalAlgebra.Homology.AlternatingCofaceMapComplex
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsCoextension
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorLimit
public import Preliminaries.ModulesOnSites.Sheaf.SheafifiedDirectSum
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.SheavesOfModules.Differentials.Stalk
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import Preliminaries.SheavesOfModules.TensorAndDuals.FlatPullback
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import SchemeTheory.ConstructionsOfSchemes.MeromorphicGenericPointDecomposition.Quasicoherent
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Additivity
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections

/-!
# Sections of an external tensor product on affine opens

Let `S` be affine and `a : X ⟶ S`, `b : Y ⟶ S`.  For a chart of `X ×_S Y` given by affine opens
`A ⊆ X` and `B ⊆ Y`, the sections of a module over `A` are the global sections of its inverse image
on the affine scheme of `Γ(A, 𝒪_X)`, and likewise for `B`.

## Main results

* `bijective_modulesPullbackUnitTop_left`, `bijective_modulesPullbackUnitTop_right`: these
  statements.
* `restrictFunctorIsoPullback_app_hom_inv`: the comparison of restriction and inverse image along a
  chart.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BEC
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry TensorProduct
open DCAG.ExternalTensorPullback
open CommRingCat (ofHom)

universe u

namespace DCAG.FibreProductAffineChart.Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

/-- An isomorphism of modules is injective on sections. -/
private theorem injective_hom_app_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (U : X.Opens) : Function.Injective (Scheme.Modules.Hom.app e.hom U) :=
  Function.LeftInverse.injective (g := Scheme.Modules.Hom.app e.inv U)
    fun y ↦ congrArg (fun φ : M ⟶ M ↦ Scheme.Modules.Hom.app φ U y) e.hom_inv_id

/-- The restriction between two equal opens is bijective. -/
private theorem bijective_presheaf_map_of_le_of_le {X : Scheme.{u}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) (h' : U ≤ V) :
    Function.Bijective (M.presheaf.map (homOfLE h).op) :=
  ⟨fun w w' hw ↦ (presheaf_map_map_self M _ (homOfLE h') w).symm.trans
    ((congrArg (M.presheaf.map (homOfLE h').op) hw).trans (presheaf_map_map_self M _ _ w')),
    fun w ↦ ⟨M.presheaf.map (homOfLE h').op w, presheaf_map_map_self M _ _ w⟩⟩

/-- For an affine open `U` the map from `Γ(U, F)` to the global sections of the inverse image of `F`
on the spectrum of `Γ(U, 𝒪_X)` is bijective if it is surjective. -/
private theorem bijective_modulesPullbackUnitTop_fromSpec {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (F : X.Modules) (h : hU.fromSpec ⁻¹ᵁ U = ⊤)
    (himg : hU.fromSpec ''ᵁ ⊤ = U)
    (hs : Function.Surjective (modulesPullbackUnitTop hU.fromSpec F U h)) :
    Function.Bijective (modulesPullbackUnitTop hU.fromSpec F U h) := by
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  refine ⟨fun s s' hss ↦ (bijective_presheaf_map_of_le_of_le F himg.le himg.ge).1 ?_, hs⟩
  have e := fun s ↦ modulesPullbackUnitTop_restrictFunctorIsoPullback hU.fromSpec F U h s himg.le
  exact injective_hom_app_of_iso _ ⊤ (((e s).symm.trans hss).trans (e s'))

/-- The sections of a module over the first factor of a chart are the global sections of its inverse
image. -/
theorem bijective_modulesPullbackUnitTop_left (F : X.Modules) :
    Function.Bijective
      (modulesPullbackUnitTop c.fromSpecLeft F c.left c.preimage_fromSpecLeft_left) :=
  bijective_modulesPullbackUnitTop_fromSpec _ F _ c.image_fromSpecLeft_top
    (c.surjective_modulesPullbackUnitTop_left F)

/-- The sections of a module over the second factor of a chart are the global sections of its
inverse image. -/
theorem bijective_modulesPullbackUnitTop_right (G : Y.Modules) :
    Function.Bijective
      (modulesPullbackUnitTop c.fromSpecRight G c.right c.preimage_fromSpecRight_right) :=
  bijective_modulesPullbackUnitTop_fromSpec _ G _ c.image_fromSpecRight_top
    (c.surjective_modulesPullbackUnitTop_right G)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] leftModuleAlg leftModuleBase leftTower
attribute [local instance] rightModuleAlg rightModuleBase rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower
attribute [local instance] boxModuleAlg boxModuleBase boxTower

/-- The comparison of the restriction along a chart with the inverse image is invertible on global
sections. -/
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
