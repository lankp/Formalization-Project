/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/JacobianDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.AugmentedEtale
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MonoHomologyProjection
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.AlgebraicCurves.FunctionFieldCategories
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.PicardScheme.CurvePicard.JacobianPointGroup
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.OpenImmersionOfAway
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import SchemeTheory.DiscriminantsAndDifferents.SyntomicFibres
public import SchemeTheory.GroupoidSchemes.AbelianVariety.CubeRelation
public import SchemeTheory.GroupoidSchemes.AbelianVariety.Dimension
public import SchemeTheory.GroupoidSchemes.PicardScheme.CurvePicard.Jacobian
public import SchemeTheory.MorphismsOfSchemes.Etale.FlatUnramified
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.SectionRatioNoAmple.Pullback
public import SchemeTheory.PicardSchemesOfCurves.Curves.BaseChangeTwistLowCohomology
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.DegreeComponentProper
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.LocalCharts
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardFunctorRepresentable
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.Jacobian.PicardOfCurve
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.RelativeCycles.SmoothSupportSpecialization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.TopologiesOnSchemes.Fppf.ContainingSet
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import SchemeTheory.Varieties.LiftInvertible.Surjective

/-!
# The dimension of the jacobian of a curve

Let `X` be a smooth proper curve over an algebraically closed field `k`. Its jacobian is an abelian
variety with group of points `Pic⁰(X)` and with dimension the genus of `X`.

## Main results

* `DCAG.Groupoids.abelianVarietyDimension_eq_of_smoothOfRelativeDimension`: an abelian variety that
  is smooth of relative dimension `n` over `k` has dimension `n`.
* `DCAG.Zeta.exists_jacobian_data_abelianVarietyDimension_eq_genus`: the jacobian of `X`, with its
  points and its dimension.

## References

* [Stacks, Tag 03VM](https://stacks.math.columbia.edu/tag/03VM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

/-- An abelian variety that is smooth of relative dimension `n` over the field `k` has dimension
`n`. -/
theorem abelianVarietyDimension_eq_of_smoothOfRelativeDimension {k : Type u} [Field k]
    (A : Over (Spec (.of k))) [GrpObj A] [AlgebraicGeometry.IsAbelianVariety k A] (n : ℕ)
    [SmoothOfRelativeDimension n A.hom] : abelianVarietyDimension A = n := by
  have : Nonempty A.left := ⟨(η[A]).left (IsLocalRing.closedPoint k)⟩
  have h := topologicalKrullDim_eq_abelianVarietyDimension A
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n A.hom] at h
  exact_mod_cast h.symm

end DCAG.Groupoids

namespace DCAG.Zeta

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (g : X ⟶ Spec (.of k))
  [IsCurve k g] [Smooth g] [IsProper g] (hdim : topologicalKrullDim X ≤ 1)

/-- A smooth proper curve `X` over an algebraically closed field `k` has an abelian variety `J` over
`k` with `J(k) ≅ Pic⁰(X)` whose dimension is the genus of `X`, its jacobian. -/
theorem exists_jacobian_data_abelianVarietyDimension_eq_genus :
    ∃ (A : Over (Spec (.of k))) (_ : GrpObj A) (_ : IsAbelianVariety k A)
      (_ : Additive (𝟙_ (Over (Spec (.of k))) ⟶ A) ≃+ picardDegreeZero k g hdim),
      DCAG.Groupoids.abelianVarietyDimension A = genus g := by
  let S₀ : Set Scheme.{u} := {X, Spec (.of k)}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing S₀
  have hX : B.Contains X := hB X (by simp [S₀])
  have hk : B.Contains (Spec (.of k)) := hB _ (by simp [S₀])
  let f : B.obj hX ⟶ B.obj hk := ObjectProperty.homMk g
  have : IsCurve k (B.inclusion.map f) := ‹IsCurve k g›
  have : Smooth (B.inclusion.map f) := ‹Smooth g›
  have : IsProper (B.inclusion.map f) := ‹IsProper g›
  have : IrreducibleSpace X := inferInstance
  have : GeometricallyIrreducible (B.inclusion.map f) :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X g
  have : IsProjectiveVariety k (B.inclusion.map f) :=
    (isProjectiveVariety_iff_isProjectiveMorphism k g).2
      (isProjectiveMorphism_of_isProper_of_isCurve k g)
  have : Nonempty X := inferInstance
  obtain ⟨σ, hσ⟩ := DCAG.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed k g
  have := DCAG.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed k B hX hk f
    (isProjectiveMorphism_of_isProper_of_isCurve k g)
  have := DCAG.PicardFunctor.isAbelianVariety_jacobian B hX hk f σ hσ
  set A := (DCAG.PicardFunctor.jacobianGrp B hX hk f σ hσ).X
  have : SmoothOfRelativeDimension (genus (B.inclusion.map f)) A.hom :=
    DCAG.PicardFunctor.smoothOfRelativeDimension_picardSchemeDegreeComponent B hX hk f σ hσ 0
  exact ⟨A, inferInstance, inferInstance,
    DCAG.PicardFunctor.jacobianPointsAddEquiv B hX hk f σ hσ hdim,
    DCAG.Groupoids.abelianVarietyDimension_eq_of_smoothOfRelativeDimension A
      (genus (B.inclusion.map f))⟩

end DCAG.Zeta

end
