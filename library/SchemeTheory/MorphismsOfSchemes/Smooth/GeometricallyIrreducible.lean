/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/FurtherProperties/RationalPointsCurveJacobian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.AlgebraicCurves.NodalUnramifiedSingularSubscheme
public import SchemeTheory.Divisors.CartierAffineLocal.Basic
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.MorphismsOfSchemes.Birational.DenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Smooth
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smooth geometrically irreducible schemes over a field

Let `X` be a smooth geometrically irreducible scheme over a field `k`.

## Main results

* `DCAG.Curves.smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one`: if `X` has dimension
  one, then it is smooth of relative dimension one.
* `DCAG.WeilCohomology.curveHasOneDimensionalSections`: if `X` is proper, then `H⁰(X, 𝒪_X)` has
  dimension one.

## References

* [Stacks Project, Tag 02G1](https://stacks.math.columbia.edu/tag/02G1)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory DCAG.Chow
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Curves

/-- A smooth geometrically irreducible scheme of dimension one over a field is smooth of relative
dimension one. -/
theorem smoothOfRelativeDimension_one_of_topologicalKrullDim_eq_one (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [Smooth f] [GeometricallyIrreducible f]
    (hdim : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞)) :
    SmoothOfRelativeDimension 1 f := by
  have : Subsingleton (Spec (CommRingCat.of k)) := by
    change Subsingleton (PrimeSpectrum k); infer_instance
  have : IrreducibleSpace X := GeometricallyIrreducible.irreducibleSpace_of_subsingleton f
  have hrel : RelativeDimension f 1 :=
    relativeDimension_one_of_equidimensional k f
      (TopologicalSpace.Equidimensional.of_preirreducibleSpace X) (by rw [hdim]; norm_num)
  refine DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 1 fun x ↦ ?_
  exact topologicalKrullDimAt_fiber_eq_of_relativeDimension f ⊤ 1
    (RelativeDimension.comp_isOpenImmersion (⊤ : X.Opens).ι f hrel) x trivial

end DCAG.Curves

namespace DCAG.WeilCohomology

/-- For a proper smooth geometrically irreducible scheme `X` over a field, `H⁰(X, 𝒪_X)` has
dimension one ([Stacks, Tag 0BUG]). -/
@[sga "1 IX 6.1" "special case", sga "7 X 1.13" "H^0(Y,O_Y)=k"]
theorem curveHasOneDimensionalSections (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] [Smooth f] [GeometricallyIrreducible f] :
    Module.finrank k (structureSheafCohomology f 0) = 1 := by
  have : GeometricallyReduced f := geometricallyReduced_of_smooth f
  have : GeometricallyConnected f := by
    rw [GeometricallyConnected.eq_geometrically]
    intro K _ y Z fst snd hpull
    have : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd hpull
    infer_instance
  have hiso : IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) :=
    DCAG.AlgebraicGeometry.ProperSectionsGeom.isIso_globalSections_of_isProper k f
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have hbij : Function.Bijective (algebraMap k Γ(X, ⊤)) := by
    rw [RingHom.algebraMap_toAlgebra]
    exact ConcreteCategory.bijective_of_isIso _
  rw [(structureSheafCohomologyIsoCohomologyOverField k f 0).toLinearEquiv.finrank_eq,
    finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f,
    ← (AlgEquiv.ofBijective (Algebra.ofId k Γ(X, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end DCAG.WeilCohomology
