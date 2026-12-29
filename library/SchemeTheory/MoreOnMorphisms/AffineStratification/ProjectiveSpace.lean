/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/AffineStratification/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Natural
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.DimensionLayerStructureSheafClass
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.AffineFromNegativeTwists
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.PropertiesOfSchemes.ColimitClose.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.CohomologyOverAQuasiCompactOpen
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasisForAbelianSheaves
public import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.CohomologyOfSchemes.SerreCriterionH1.Hgroup
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.CohomologyOfSchemes.HighTwistDevissage.Descending
public import Mathlib.CategoryTheory.Limits.Presentation
public import SchemeTheory.CohomologyOfSchemes.LerayAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.SchemeTheoretic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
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
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.Order.KrullDimension
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import Mathlib.Topology.Sets.OpenCover
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyMonomial

/-!
# The affine stratification number of projective space

Let `k` be a field and let `X = ℙⁿ_k` be `n`-dimensional projective space over `k`. The affine
stratification number of `X` is exactly `n`. The upper bound is the covering bound
[Stacks, Tag 0F2W] applied to the `n + 1` standard coordinate charts of [Stacks, Tag 01NG]. The
lower bound comes from the non-vanishing of `Hⁿ(ℙⁿ_k, 𝒪(-n-1))` ([Stacks, Tag 01XT]) against the
vanishing of [Stacks, Tag 0F2Y] above the affine stratification number.

## Implementation notes

All three statements are unconditional: the vanishing above the affine stratification number is
taken from `AlgebraicGeometry.isZero_cohomology_of_affineStratificationNumber`, the form of
[Stacks, Tag 0F2Y] that assumes nothing beyond the hypotheses of that tag.

`DCAG.ProjectiveSpace.Cohomology.twistCohomology` reads the cohomology of a twist as a module
over the coefficient ring, while the vanishing above the affine stratification number is stated
for the abelian group `Hgroup`. The two are the same right derived functor read with and without
its module structure, and `AlgebraicGeometry.isZero_twistCohomology_iff_isZero_Hgroup` records
that they vanish together.

## References

* [Stacks Project, Tag 0F2Z](https://stacks.math.columbia.edu/tag/0F2Z)
* [Stacks Project, Tag 0F2W](https://stacks.math.columbia.edu/tag/0F2W)
* [Stacks Project, Tag 0F2Y](https://stacks.math.columbia.edu/tag/0F2Y)
* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.ProjectiveCohomology DCAG.ProjectiveSpace.Cohomology

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

/-! ### Projective space is nonempty and quasi-compact -/

/-- **Projective `n`-space over a nontrivial ring is nonempty.** A standard coordinate chart is
the spectrum of a polynomial ring in `n` variables, which has a prime ideal. -/
theorem nonempty_proj (R : Type u) [CommRing R] [Nontrivial R] (n : ℕ) :
    Nonempty (Proj (polyGrading R n)) := by
  have : Nontrivial (DCAG.ProjectiveChart.ChartRing R n (0 : Fin (n + 1))) :=
    (DCAG.ProjectiveChart.chartRingEquiv R (0 : Fin (n + 1))).symm.toEquiv.nontrivial
  obtain ⟨x⟩ : Nonempty
      (PrimeSpectrum (DCAG.ProjectiveChart.ChartRing R n (0 : Fin (n + 1)))) := inferInstance
  exact ⟨((Proj.basicOpenIsoSpec (polyGrading R n) (MvPolynomial.X (0 : Fin (n + 1)))
    (DCAG.ProjectiveChart.X_mem_degree_one R 0) one_pos).inv.base x).1⟩

end AlgebraicGeometry

end
