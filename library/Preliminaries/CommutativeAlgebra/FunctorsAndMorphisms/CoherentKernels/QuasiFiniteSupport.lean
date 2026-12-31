/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FunctorsAndMorphisms/CoherentKernels/QuasiFiniteSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.MoreOnAlgebra.Pushout.AffineGluing
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.InverseLimits
public import SchemeTheory.ChowHomologyAndChernClasses.ChowSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSupport
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg

/-!
# Tensor products over a local ring

`nontrivial_tensorProduct_of_finite`: the tensor product of nonzero finite modules over a local ring
is nonzero.

## References

* [Stacks Project, Tag 0FZN](https://stacks.math.columbia.edu/tag/0FZN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v

namespace AlgebraicGeometry.CoherentKernels

/-! ### Points of the support of a direct image -/

/-- Over a local ring, the tensor product of two nonzero finite modules is nonzero: both
surject onto the residue field, and so the tensor product surjects onto `κ ⊗ κ ≠ 0`. -/
@[ega "0 1.7.5"]
theorem nontrivial_tensorProduct_of_finite {R M N : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module.Finite R M]
    [Module.Finite R N] [Nontrivial M] [Nontrivial N] : Nontrivial (M ⊗[R] N) := by
  obtain ⟨χ, hχ⟩ := DCAG.Support.exists_surjective_toResidueField (R := R) (M := M)
  obtain ⟨ψ, hψ⟩ := DCAG.Support.exists_surjective_toResidueField (R := R) (M := N)
  have : Nontrivial (IsLocalRing.ResidueField R ⊗[R] IsLocalRing.ResidueField R) :=
    RingHom.domain_nontrivial
      (Algebra.TensorProduct.lmul' R (S := IsLocalRing.ResidueField R)).toRingHom
  exact (TensorProduct.map_surjective hχ hψ).nontrivial

end AlgebraicGeometry.CoherentKernels
