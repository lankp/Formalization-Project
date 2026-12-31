/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChowLemma/FibrePowerValuativeLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.CohenMacaulay
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.DominantMorphisms
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.GenericFibre
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.OrderOfVanishing
public import SchemeTheory.ChowHomologyAndChernClasses.ProductOverBase
public import SchemeTheory.ChowHomologyAndChernClasses.SchemeTheoreticImage
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.EtaleMorphismsOfSchemes.NeighborhoodStalkFiber
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.RecoveryCatenary.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Ample.Defs
public import SchemeTheory.Schemes.Glueing.ProjectiveLinePoints
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.Varieties.NoetherianDimensionOne.GloballyGenerated
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite fibre products of proper morphisms

## Main results

* `AlgebraicGeometry.isProper_overProdπ`: the projections of a finite fibre product of proper
  schemes are proper.
* `AlgebraicGeometry.exists_valuativeLift_of_isProper`: the existence part of the valuative
  criterion for a proper morphism.

## References

* [Stacks Project, Tag 01KF](https://stacks.math.columbia.edu/tag/01KF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The projections of a finite fibre product of proper schemes over `S` are proper. -/
theorem isProper_overProdπ {S : Scheme.{u}} {n : ℕ} {Y : Fin n → Scheme.{u}}
    (g : ∀ i, Y i ⟶ S) [∀ i, IsProper (g i)] (i : Fin n) :
    IsProper (DCAG.Chow.overProdπ g i) := by
  have hcomp : IsProper (DCAG.Chow.overProdπ g i ≫ g i) := by
    rw [DCAG.Chow.overProdπ_comp]
    infer_instance
  have := hcomp
  exact IsProper.of_comp (DCAG.Chow.overProdπ g i) (g i)

/-- Let `f : X ⟶ S` be proper and `R` a valuation ring with field of fractions `K`. A morphism `Spec
K ⟶ X` over `Spec R ⟶ S` extends to `Spec R ⟶ X`. -/
@[sga "7 X 1.12" "Direction"]
theorem exists_valuativeLift_of_isProper {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
    (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (i₁ : Spec (CommRingCat.of K) ⟶ X) (i₂ : Spec (CommRingCat.of R) ⟶ S)
    (hcomm : i₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ i₂) :
    ∃ l : Spec (CommRingCat.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ l = i₁ ∧ l ≫ f = i₂ := by
  have hcl : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at hcl
  obtain ⟨⟨l, hl₁, hl₂⟩⟩ :=
    (hcl.1 { R := R, K := K, i₁ := i₁, i₂ := i₂, commSq := ⟨hcomm⟩ }).exists_lift
  exact ⟨l, hl₁, hl₂⟩

end AlgebraicGeometry

end
