/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Morphisms.Support.ZeroDimensionalTestModules
public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFilteredColimitsSections
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPostcomposition
public import Preliminaries.ModulesOnSites.Sheaf.TensorFiniteness
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.InverseLimits
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition
public import SchemeTheory.ChowHomologyAndChernClasses.StalkMaps
public import SchemeTheory.CohomologyOfSchemes.AffineMorphismEuler.Basic
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Basic
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.LocalRing
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectColimit
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.Varieties.BirationalCurveFinite.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.CommutativeAlgebra.FunctorsAndMorphisms.CoherentKernels.QuasiFiniteSupport
public import Preliminaries.DerivedCategories.Sup
public import Preliminaries.MoreOnAlgebra.KunnethTopDegree
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorProductIsLE
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Triangle

/-!
# The top degree of a derived tensor product over a local ring

Let $R$ be a local ring, and let $A$ and $B$ be nonzero objects of $D^-(R)$ whose top cohomology
modules $H^a(A)$ and $H^b(B)$ are finite.  Then
$H^{a+b}(A \otimes^{\mathbf L}_R B) \cong H^a(A) \otimes_R H^b(B) \neq 0$, and $a + b$ is the top
degree of $A \otimes^{\mathbf L}_R B$.

## Main results

* `CochainComplex.DerivedTensor.sup_derivedTensor`: the top degree of a derived tensor product.

## Implementation notes

The isomorphism in the top degree is AxiomMath's
`CochainComplex.Kunneth.isIso_cohomologyTensorProduct_map_top`, for the product
$H^i(A)\otimes_RH^j(B)\to H^{i+j}(A\otimes^{\mathbf L}_RB)$ of cohomology classes over an arbitrary
commutative ring; the derived tensor product is AxiomMath's
`CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor`.  The tensor product of two
nonzero finite modules over a local ring is nonzero by AxiomMath's
`AlgebraicGeometry.CoherentKernels.nontrivial_tensorProduct_of_finite` (Stacks 07RC).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 3.2.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 064K, 068H, 07RC, 0GWN.

## Tags

derived tensor product, local ring, Künneth formula
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

universe u v w

namespace CochainComplex.DerivedTensor

open scoped DCAG.StandardDerivedModel

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- **Lemma 3.2** (`lem:top_tensor`).  Let `A` and `B` be nonzero objects of $D^-(R)$, for a local
ring `R`, whose cohomology in the top degrees `a` and `b` is finite.  Then the cohomology product
$H^a(A) \otimes_R H^b(B) \to H^{a+b}(A \otimes^{\mathbf L}_R B)$ is an isomorphism,
$H^a(A) \otimes_R H^b(B)$ is nonzero, and `a + b` is the top degree of
$A \otimes^{\mathbf L}_R B$.

Source statement: Let $(R,\mathfrak{m})$ be a Noetherian local ring.  Pick nonzero
$A,B\in D^-_{\operatorname{coh}}(R)$.  If $a=\operatorname{sup}(A)$ and $b=\operatorname{sup}(B)$,
then $H^{a+b}(A\otimes^{\mathbf{L}}_R B)\cong H^a(A)\otimes_RH^b(B)\neq 0$ and
$\operatorname{sup}(A\otimes^{\mathbf{L}}_RB)=a+b$.

The ring is not assumed Noetherian, and only the two top cohomology modules are assumed finite, so
the statement implies the printed one.  The isomorphism is AxiomMath's
`CochainComplex.Kunneth.isIso_cohomologyTensorProduct_map_top`, and the vanishing above `a + b` is
`CochainComplex.DerivedTensor.isLE_canonicalDerivedTensorProduct` (Stacks 064K, 0GWN). -/
@[paper Lan26k "lem:top_tensor"]
theorem sup_derivedTensor {A B : DCAG.TorAmplitudeTriangle.DerivedCat R} (hA : ¬ IsZero A)
    (hA' : DerivedCategory.TStructure.t.minus A) (hB : ¬ IsZero B)
    (hB' : DerivedCategory.TStructure.t.minus B)
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A)]
    [Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B)] :
    IsIso (RingTheory.TorProducts.cohomologyTensorProduct A B A.sup B.sup).map ∧
      ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A ⊗
        (DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B) ∧
      (((canonicalDerivedTensorProductFunctor R).obj A).obj B).sup = A.sup + B.sup := by
  have := DerivedCategory.isLE_sup hA hA'
  have := DerivedCategory.isLE_sup hB hB'
  have hiso := Kunneth.isIso_cohomologyTensorProduct_map_top A B A.sup B.sup
  have := not_subsingleton_iff_nontrivial.1 fun h ↦
    DerivedCategory.not_isZero_homology_sup hA hA' (ModuleCat.isZero_iff_subsingleton.2 h)
  have := not_subsingleton_iff_nontrivial.1 fun h ↦
    DerivedCategory.not_isZero_homology_sup hB hB' (ModuleCat.isZero_iff_subsingleton.2 h)
  have hne : ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) A.sup).obj A ⊗
      (DerivedCategory.homologyFunctor (ModuleCat.{u} R) B.sup).obj B) := fun h ↦
    not_subsingleton_iff_nontrivial.2
      (AlgebraicGeometry.CoherentKernels.nontrivial_tensorProduct_of_finite (R := R))
      (ModuleCat.isZero_iff_subsingleton.1 h)
  have := isLE_canonicalDerivedTensorProduct A B A.sup B.sup
  exact ⟨hiso, hne, DerivedCategory.sup_eq_of_isLE _ fun h ↦
    hne ((asIso (RingTheory.TorProducts.cohomologyTensorProduct A B A.sup B.sup).map).isZero_iff.2
      h)⟩

end CochainComplex.DerivedTensor
