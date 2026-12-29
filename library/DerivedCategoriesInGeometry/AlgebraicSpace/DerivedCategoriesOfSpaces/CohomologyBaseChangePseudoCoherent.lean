/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangePseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.StupidTruncation
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Quot.QuotFunctorPresheaf
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineGenerator
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperSupportSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QcqsOverAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedTensorClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackBounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactness
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.GenerationStep
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ExcisionDerived
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.ApproximationQcqsRestrict
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompact
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedSubset
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import Preliminaries.DerivedCategories.LocallySmallRoof
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import Preliminaries.CohomologyOnSites.Perfect.DistinguishedTrianglesGeneral

/-!
# Cohomology and base change: the pseudo-coherent case

Let `f : X ⟶ Y` be a morphism of algebraic spaces. This file proves the pseudo-coherence part of
Stacks 0CTL from the perfectness part of Stacks 0A1P by approximation by perfect complexes
(Stacks 08HP) and the cohomological dimension of `Rf_*` on `D_QCoh` (Stacks 08FA).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

/-- Approximations from `m` compose. -/
theorem DerivedCategory.ApproximatesFrom.comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {P K L : DerivedCategory C} {φ : P ⟶ K} {ψ : K ⟶ L} {m : ℤ}
    (hφ : DerivedCategory.ApproximatesFrom φ m) (hψ : DerivedCategory.ApproximatesFrom ψ m) :
    DerivedCategory.ApproximatesFrom (φ ≫ ψ) m := by
  refine ⟨fun j hj => ?_, ?_⟩ <;> rw [Functor.map_comp]
  · exact IsIso.comp_isIso' (hφ.1 j hj) (hψ.1 j hj)
  · exact epi_comp' hφ.2 hψ.2

/-- A morphism approximates its target from `m` as soon as a cone of it is in `D^{≤ m - 1}`. -/
theorem DerivedCategory.approximatesFrom_of_isLE {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (m : ℤ)
    (h : T.obj₃.IsLE (m - 1)) : DerivedCategory.ApproximatesFrom T.mor₁ m :=
  (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ T hT m).2 fun i hi =>
    T.obj₃.isZero_of_isLE (m - 1) i (by omega)

/-- A cone of an approximation from `m` is in `D^{≤ m - 1}`. -/
theorem DerivedCategory.ApproximatesFrom.isLE_obj₃ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {m : ℤ}
    (h : DerivedCategory.ApproximatesFrom T.mor₁ m) : T.obj₃.IsLE (m - 1) := by
  rw [DerivedCategory.isLE_iff]
  exact fun i hi =>
    (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ T hT m).1 h i (by omega)

/-- A triangulated functor preserving `D^{≤ n}` for every `n` preserves approximations from `m`. -/
theorem DerivedCategory.ApproximatesFrom.map {C D : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] [Category* D] [Abelian D] [HasDerivedCategory D]
    (F : DerivedCategory C ⥤ DerivedCategory D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : ∀ (E : DerivedCategory C) (n : ℤ), E.IsLE n → (F.obj E).IsLE n)
    {P K : DerivedCategory C} {φ : P ⟶ K} {m : ℤ} (hφ : DerivedCategory.ApproximatesFrom φ m) :
    DerivedCategory.ApproximatesFrom (F.map φ) m := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle φ
  exact DerivedCategory.approximatesFrom_of_isLE _ (F.map_distinguished _ hT) m
    (hF _ _ (DerivedCategory.ApproximatesFrom.isLE_obj₃ _ hT hφ))

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- A complex of quasi-coherent modules has quasi-coherent cohomology sheaves. -/
theorem qcohDerived_Q_obj_of_isQuasicoherentOnSite
    (G : CochainComplex (Modules.{u, u} B S hS X.1 X.2) ℤ)
    (hG : ∀ n, (G.X n).IsQuasicoherentOnSite) : QcohDerived B S hS X (DerivedCategory.Q.obj G) := by
  rw [qcohDerived_Q_obj_iff]
  intro q
  let P := SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
  exact P.prop_of_isColimit_cokernelCofork
    (G.homologyIsCokernel ((ComplexShape.up ℤ).prev q) q rfl) (hG _)
    (P.prop_of_isLimit_kernelFork (G.cyclesIsKernel q ((ComplexShape.up ℤ).next q) rfl) (hG q)
      (hG _))

end AlgebraicGeometry.Space

end
