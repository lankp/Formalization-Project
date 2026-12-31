/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FinitePresentation/Constructible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Spectral.LimitGeneralizations
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Constructible
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Constructible
public import Mathlib.Topology.Category.TopCat.Limits.Basic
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
public import Mathlib.Topology.Category.Profinite.Product
public import Mathlib.Topology.Spectral.Basic
public import Preliminaries.Topology.Spectral.ConstructibleTopology
public import Preliminaries.Topology.Spectral.InverseLimits
public import Preliminaries.Topology.Spectral.ConstructiblyClosedStable

/-!
# Locally constructible subsets of schemes

The inverse image of a locally constructible subset under a morphism of schemes is locally
constructible. A locally constructible subset is a neighbourhood of every point all of whose
generalizations it contains.

## Main results

* `AlgebraicGeometry.isLocallyConstructible_preimage`: inverse images.
* `AlgebraicGeometry.mem_nhds_of_isLocallyConstructible_of_specializes_subset`: neighbourhoods.

## References

* [Stacks Project, Tag 054I](https://stacks.math.columbia.edu/tag/054I)
* [Stacks Project, Tag 05LW](https://stacks.math.columbia.edu/tag/05LW)
-/

@[expose] public section

open CategoryTheory Topology
open scoped Set.Notation

namespace AlgebraicGeometry

universe u

/-- **Stacks 054I.** The inverse image of a locally constructible subset under a morphism of schemes
is locally constructible. -/
@[stacks 054I "locally constructible case",
  ega "IV 1.8.2" "locally constructible",
  ega "IV 9.2.2" "Forward implication only"]
public lemma isLocallyConstructible_preimage {X Y : Scheme.{u}} (f : X ⟶ Y)
    {s : Set Y} (hs : IsLocallyConstructible s) :
    IsLocallyConstructible (f ⁻¹' s) := by
  intro x
  obtain ⟨_, ⟨A, hA, rfl⟩, hxA, _⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB, hBA⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (by simpa using hxA)
      (f ⁻¹ᵁ A).isOpen
  refine ⟨B, B.2.mem_nhds hxB, B.2, ?_⟩
  have hsets : (f.resLE A B hBA) ⁻¹' ((A.1 : Set Y) ↓∩ s) =
      (B : Set X) ↓∩ (f ⁻¹' s) := by
    ext z
    change ((f.resLE A B hBA z).1 ∈ s) ↔ f z.1 ∈ s
    rw [f.coe_resLE_apply hBA z]
  rw [← hsets]
  exact (f.resLE A B hBA).isConstructible_preimage
    ((isLocallyConstructible_iff_forall_affineOpens s).mp hs ⟨A, hA⟩)

/-- **Stacks 05LW.** A locally constructible subset of a scheme that contains every generalization
of `x` is a neighbourhood of `x`. -/
@[stacks 05LW, ega "0 9.2.5" "sufficiency", sga "3 XV 3.3" "partial"]
public theorem mem_nhds_of_isLocallyConstructible_of_specializes_subset
    {X : Scheme.{u}} {E : Set X} {x : X} (hE : IsLocallyConstructible E)
    (h : {x' : X | x' ⤳ x} ⊆ E) :
    E ∈ 𝓝 x := by
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  let : SpectralSpace (U.1 : Set X) := spectralSpace_affineOpen U
  let F : Set (U.1 : Set X) := (U.1 : Set X) ↓∩ Eᶜ
  have hF : IsConstructible F := by
    simpa [F] using ((isLocallyConstructible_iff_forall_affineOpens E).mp hE U).compl
  let xU : (U.1 : Set X) := ⟨x, hxU⟩
  have hxNotClosure : x ∉ closure Eᶜ := by
    intro hxClosure
    have hxUClosure : xU ∈ closure F := by
      have hEmb := (U : X.Opens).2.isOpenEmbedding_subtypeVal.isEmbedding
      rw [hEmb.closure_eq_preimage_closure_image]
      change x ∈ closure
        ((Subtype.val : (U.1 : Set X) → X) ''
          ((Subtype.val : (U.1 : Set X) → X) ⁻¹' Eᶜ))
      rw [Subtype.image_preimage_coe]
      simpa [Set.inter_comm] using
        ((U : X.Opens).2.closure_inter (s := Eᶜ) ⟨hxClosure, hxU⟩)
    obtain ⟨y, hyF, hyspec⟩ :=
      exists_specializes_of_mem_closure_of_isClosed_constructibleTopology
        (Topology.IsConstructible.isClosed_constructibleTopology hF) hxUClosure
    have hyspec' : (y : X) ⤳ x := (subtype_specializes_iff y xU).mp hyspec
    exact (show (y : X) ∉ E by simpa [F] using hyF) (h hyspec')
  refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hxNotClosure) ?_
  intro y hy
  by_contra hyE
  exact hy (subset_closure hyE)

end AlgebraicGeometry

end
