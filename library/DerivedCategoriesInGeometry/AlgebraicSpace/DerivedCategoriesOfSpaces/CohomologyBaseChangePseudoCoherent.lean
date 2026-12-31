/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangePseudoCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperSupportSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QcohDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardBound
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import Preliminaries.DerivedCategories.LocallySmallRoof
public import Preliminaries.MoreOnAlgebra.DerivedCategory.PerfectApproximation

/-!
# Approximations from a degree, and complexes of quasi-coherent modules

A morphism of a derived category approximates its target from `m` if it is an isomorphism on
cohomology above `m` and an epimorphism in degree `m`. Such approximations compose, are
characterized by a cone, and are preserved by functors that are right t-exact.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

/-- Approximations from `m` compose. -/
theorem DerivedCategory.ApproximatesFrom.comp {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {P K L : DerivedCategory C} {φ : P ⟶ K} {ψ : K ⟶ L} {m : ℤ}
    (hφ : DerivedCategory.ApproximatesFrom φ m) (hψ : DerivedCategory.ApproximatesFrom ψ m) :
    DerivedCategory.ApproximatesFrom (φ ≫ ψ) m := by
  refine ⟨fun j hj ↦ ?_, ?_⟩ <;> rw [Functor.map_comp]
  · exact IsIso.comp_isIso' (hφ.1 j hj) (hψ.1 j hj)
  · exact epi_comp' hφ.2 hψ.2

/-- A morphism approximates its target from `m` as soon as a cone of it is in `D^{≤ m - 1}`. -/
theorem DerivedCategory.approximatesFrom_of_isLE {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) (m : ℤ)
    (h : T.obj₃.IsLE (m - 1)) : DerivedCategory.ApproximatesFrom T.mor₁ m :=
  (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ T hT m).2 fun i hi ↦
    T.obj₃.isZero_of_isLE (m - 1) i (by lia)

/-- A cone of an approximation from `m` is in `D^{≤ m - 1}`. -/
theorem DerivedCategory.ApproximatesFrom.isLE_obj₃ {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (T : Triangle (DerivedCategory C)) (hT : T ∈ distTriang _) {m : ℤ}
    (h : DerivedCategory.ApproximatesFrom T.mor₁ m) : T.obj₃.IsLE (m - 1) := by
  rw [DerivedCategory.isLE_iff]
  exact fun i hi ↦
    (DerivedCategory.approximatesFrom_iff_isZero_homology_obj₃ T hT m).1 h i (by lia)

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
