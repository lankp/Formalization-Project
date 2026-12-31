/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
public import Preliminaries.ModulesOnSites.LocallyBijective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Divisors.AdmissibleDominating
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.EtaleLocalRingMap
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ReesProjBaseChangeComposition
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceClosedPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceFactorization
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteSchemeCoverChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.Descent.EtaleLocal.FiniteType

/-!
# The residual space of a closed point over a field

A closed point of an algebraic space locally of finite type over a field `k` is a closed subspace
that is finite over `k`.

## Main results

* `DCAG.AlgebraicSpace.exists_isClosedImmersion_isFinite_comp`: a closed point is the image
  of a closed immersion whose source is finite over `k`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 5.1, proof.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00FV, 0H1R, 0H1U.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `Y` be a decent, locally Noetherian algebraic space, `f` a morphism locally of finite type
from `Y` to the spectrum of a field `k` and `x` a closed point of `Y`.  Then `x` is the image of a
closed immersion `i` such that `i ≫ f` is finite: the residual space of `x` is the spectrum of a
field (Stacks 0H1R) and a closed subspace (Stacks 0H1U), and a field of finite type over `k` is
finite over `k` (Stacks 00FV). -/
theorem exists_isClosedImmersion_isFinite_comp {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y : AlgebraicSpaces B S hS}
    (hd : IsDecentSpace B S hS Y.1)
    (hN : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {f : Y ⟶ fieldSpace hS hk σ} (hf : IsLocallyOfFiniteType B S hS f.hom) {x : Pts Y}
    (hx : IsClosedPt x) :
    ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ Y), IsClosedImmersion B S hS i.hom ∧
      Set.range (ptsMap i) = {x} ∧ IsFinite B S hS (i ≫ f).hom := by
  obtain ⟨p, hpx, hmono, -⟩ := hd x
  have hr := isResidualSpaceAt_fieldMorphism_of_mono B S hS x p hpx hmono
  have hi := (hr.isClosed_singleton_iff_isClosedImmersion B S hS Y.2 hN).1 hx
  let i : yonedaSpace B S hS (p.siteObject B S hS Y.1) ⟶ Y :=
    ObjectProperty.homMk (fieldMorphism B S hS Y.1 p)
  refine ⟨_, i, hi, range_pointsMap_of_isResidualSpaceAt B S hS _ hr, ?_⟩
  obtain ⟨g, hg⟩ := (yoneda (C := BigFppfOver B S hS)).map_surjective (i ≫ f).hom
  have hgf : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 (hg ▸
      isLocallyOfFiniteType_comp B S hS (yonedaSpace B S hS _).2 Y.2 (fieldSpace hS hk σ).2
        _ _
        (isProper_of_isClosedImmersion B S hS (yonedaSpace B S hS _).2 Y.2 i.hom hi).2.1.1 hf)
  rw [← hg]
  let := p.field
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (p.siteObject B S hS Y.1)) :=
    inferInstanceAs (Subsingleton (Spec (.of p.carrier)))
  have : IsReduced ((BigFppfOver.toScheme B S hS).obj (p.siteObject B S hS Y.1)) :=
    inferInstanceAs (IsReduced (Spec (.of p.carrier)))
  have : JacobsonSpace ((BigFppfOver.toScheme B S hS).obj (fieldObject hS hk σ)) :=
    inferInstanceAs (JacobsonSpace (Spec (.of k)))
  exact (isFinite_yoneda_map_iff B S hS g).2
    (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 hgf)

end DCAG.AlgebraicSpace
