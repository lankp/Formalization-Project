/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/Noetherian/BoundedAbove.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.CohomologyOfSchemes.IdealFiltration.FiltrationData
import SchemeTheory.CohomologyOfSchemes.Devissage
import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.AlgebraicGeometry.Scheme
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
import Preliminaries.Tags.EgaSgaAttribute
import SchemeTheory.MorphismsOfSchemes.DevissageNoetherian.Support

/-!
# A pseudo-coherent object on a quasi-compact scheme is bounded above

Let `X` be a quasi-compact scheme and let `E` be an `m`-pseudo-coherent object of the derived
category of `O_X`-modules. Then `Hʲ(E) = 0` for all sufficiently large `j`.

## Main results

* `AlgebraicGeometry.isBoundedAbove_of_isPseudoCoherentFrom`: the statement above.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

namespace AlgebraicGeometry

universe d u

/-- On a quasi-compact scheme the cohomology of an `m`-pseudo-coherent object of the derived
category of `O_X`-modules vanishes in all sufficiently large degrees. -/
@[sga "6 III 1.2.1" "special case"]
theorem isBoundedAbove_of_isPseudoCoherentFrom (X : Scheme.{u})
    [CompactSpace X.toRingedSpace.carrier]
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    [∀ U : Opens X.toRingedSpace.carrier,
      HasDerivedCategory.{d} (OXMod.{u, u} (X.toRingedSpace.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace)) (m : ℤ)
    (hE : RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace) E m) :
    DerivedCategoryB.IsBoundedAbove E := by
  choose U hxU b hb using fun x : X.toRingedSpace.carrier ↦
    RingedSpace.exists_isZero_homology_gt_derivedRestrict (X := X.toRingedSpace) E m hE x
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.toRingedSpace.carrier ↦ (U x : Set X.toRingedSpace.carrier))
    (fun x ↦ (U x).isOpen) fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxU x⟩
  obtain ⟨c, hc⟩ := (s.finite_toSet.image b).bddAbove
  refine ⟨c, fun j hj ↦ ?_⟩
  refine DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty
    (X := X) _ (Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_)
  obtain ⟨x, hxs, hyU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  have hzero : IsZero ((RingedSpace.restrictModules X.toRingedSpace (U x)).obj
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) j).obj E)) :=
    (hb x j (lt_of_le_of_lt (hc (Set.mem_image_of_mem b hxs)) hj)).of_iso
      (RingedSpace.derivedRestrictHomologyIso (X := X.toRingedSpace) (U x) j E).symm
  exact DCAG.AlgebraicGeometry.PerfectCohomology.notMem_supp_of_isZero_restrictModules
    X (U x) _ hzero y hyU hy

end AlgebraicGeometry

end
