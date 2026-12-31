/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/RegularShiftedInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedStalk
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleStalkFree
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Restriction
public import SchemeTheory.PropertiesOfSchemes.NoetherianClosedPoints
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.MoreOnAlgebra.Homology.SpectralSequence.Tor
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.DirectSumDecomposition
public import Preliminaries.MoreOnAlgebra.KFlat.ProjectiveResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Data.List.TFAE
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DepthCoheight
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayCriterion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayDuality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinCohenMacaulay
public import Preliminaries.Tags.StacksAttribute
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.DerivedHomHeart
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.MatlisComparison
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.PowerTorsionFiltration
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.Endomorphisms
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.ChainConditions
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.Categories.Subobject.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.LinearAlgebra.Basis.Prod
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.Normalized
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.CechFormula.Flatness
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Category.ModuleCat.Products
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ubiquity
import Preliminaries.Tags.EgaSgaAttribute

/-!
# On a regular scheme of pure dimension `n`, an invertible module in degree `-n` is dualizing

Let `P` be a locally Noetherian scheme all of whose local rings are regular, and all of whose
closed points have local rings of Krull dimension exactly `n`; for instance `P = ℙⁿ_k` over a
field `k`. For an invertible `𝒪_P`-module `L`, the complex `L[n]`, that is `L` placed in degree
`-n`, is a dualizing complex on `P` ([Stacks, Tag 0A87]), and its derived stalk at every closed
point `p` is a normalized dualizing complex over `𝒪_{P,p}`.

## Main results

* `DCAG.Duality.hasDualizingModelOn_shift` and `DCAG.Duality.isDualizingComplex_shift`: a
  shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex.
* `DCAG.Duality.isRegularRing_sections` and
  `DCAG.Duality.isDualizingComplex_single_self_of_isRegularRing`: on a scheme with regular local
  rings the sections over an affine open form a regular ring, and a regular ring of finite Krull
  dimension is a dualizing complex for itself in degree zero.

## Implementation notes

*Dualizing.* By [Stacks, Tag 0A86] it is enough to exhibit a dualizing model of `L` in degree
zero on the members of one affine open cover, and the cover is taken to trivialize `L`. On a
member `V` with `L|_V ≅ 𝒪_V` the model is the ring `Γ(P, V)` in degree zero, which is a
dualizing complex over itself because it is a regular ring of finite Krull dimension
([Stacks, Tag 00OE] bounds its injective dimension). The finiteness of the Krull dimension comes
from the closed points: every point specializes to a closed point ([Stacks, Tag 02IL]), and the
dimension of the local ring can only grow along a specialization.

*Normalized.* The derived stalk of `L[n]` at `p` is `L_p` placed in degree `-n`, and `L_p` is
free of rank one over `𝒪_{P,p}`. So it is `𝒪_{P,p}[0]⟦n⟧`, which is normalized because
`𝒪_{P,p}` is a Gorenstein local ring of dimension `n`
(`Dualizing.LocalDuality.isNormalizedDualizingComplex_single_shift_of_isGorensteinLocalRing`).

*Models.* Every derived category is read at `HasDerivedCategory.standard`, the model of the
consumers of these statements; see
`Scheme/DualityForSchemes/RelativeDualizing/DualizingComplexModel.lean` for the
comparison with the locally small model.

## References

* [Stacks Project, Tag 0A86](https://stacks.math.columbia.edu/tag/0A86)
* [Stacks Project, Tag 0A87](https://stacks.math.columbia.edu/tag/0A87)
* [Stacks Project, Tag 0AWX](https://stacks.math.columbia.edu/tag/0AWX)
* [Stacks Project, Tag 00OE](https://stacks.math.columbia.edu/tag/00OE)
* [Stacks Project, Tag 02IL](https://stacks.math.columbia.edu/tag/02IL)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance high] HasDerivedCategory.standard

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-! ### Shifts -/

/-- **A shift of a complex with a dualizing model at an affine open has one there**, namely the
same shift of the model: restriction to the open and the associated-sheaf functor both commute
with shifts. -/
theorem hasDualizingModelOn_shift {K : DerivedCategory X.Modules} {U : X.Opens}
    {hU : IsAffineOpen U} (h : HasDualizingModelOn K U hU) (n : ℤ) :
    HasDualizingModelOn (K⟦n⟧) U hU := by
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  exact ⟨ω⟦n⟧, Dualizing.isDualizingComplex_shift ω hω n,
    ⟨((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.commShiftIso n).app K ≪≫
      (shiftFunctor _ n).mapIso e ≪≫
      (((tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.commShiftIso n).app
          ω).symm⟩⟩

/-- **A shift of a dualizing complex on a locally Noetherian scheme is a dualizing complex.** -/
theorem isDualizingComplex_shift {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    (n : ℤ) : IsDualizingComplex (K⟦n⟧) :=
  fun U hU => hasDualizingModelOn_shift (hK U hU) n

/-! ### Regular rings of sections -/

/-- **A regular ring of Krull dimension at most `n` is a dualizing complex for itself in degree
zero**: by [Stacks, Tag 00OE] its regular module has injective dimension at most its Krull
dimension. -/
theorem isDualizingComplex_single_self_of_isRegularRing (A : Type u) [CommRing A]
    [IsRegularRing A] (n : ℕ) (hdim : ringKrullDim A ≤ n) :
    Dualizing.IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  refine (Dualizing.isDualizingComplex_single_self_iff A).2 ?_
  rcases subsingleton_or_nontrivial A with hA | hA
  · have : HasInjectiveDimensionLT (ModuleCat.of A A) 0 :=
      (ModuleCat.isZero_of_subsingleton _).hasInjectiveDimensionLT_zero
    exact ⟨0, hasInjectiveDimensionLT_of_ge _ 0 1 (by omega)⟩
  · obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_le_ne_bot WithBot.zero_ne_bot (ringKrullDim_nonneg_of_nontrivial (R := A)))
    have hne : e ≠ ⊤ := by
      rintro rfl
      rw [← he] at hdim
      exact absurd (WithBot.coe_le_coe.mp hdim) (by simp)
    obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hne
    exact ⟨d, Dualizing.hasInjectiveDimensionLE_of_isRegularRing A d he.symm⟩

end DCAG.Duality

end
