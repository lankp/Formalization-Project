/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/GenericPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.ENatToNat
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
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced

/-!
# Affine neighbourhoods of generic points

Let `X` be a quasi-separated scheme.

## Main results

* `AlgebraicGeometry.exists_pairwise_disjoint_affine_opens_of_generic_points`: the generic points of
  finitely many irreducible components have pairwise disjoint affine open neighbourhoods whose union
  is affine ([Stacks, Tag 01ZV]).
* `AlgebraicGeometry.exists_affineOpen_mem_of_genericPoints_irreducibleComponents`: these generic
  points and a further point lie in one affine open ([Stacks, Tag 01ZX]).

## References

* [Stacks Project, Tag 01ZV](https://stacks.math.columbia.edu/tag/01ZV)
* [Stacks Project, Tag 01ZX](https://stacks.math.columbia.edu/tag/01ZX)
-/

public section

open Function Topology TopologicalSpace

universe u v

namespace AlgebraicGeometry

/-- The prime of an affine open given by the generic point of an irreducible component is minimal.
-/
private lemma primeIdealOf_mem_minimalPrimes {X : Scheme.{u}} (U : X.Opens)
    (hU : IsAffineOpen U) (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (η : X) (hη : IsGenericPoint η Z) (hηU : η ∈ U) :
    (hU.primeIdealOf ⟨η, hηU⟩).asIdeal ∈ minimalPrimes Γ(X, U) := by
  let p : Spec Γ(X, U) := hU.primeIdealOf ⟨η, hηU⟩
  have hpη : hU.fromSpec p = η := hU.fromSpec_primeIdealOf ⟨η, hηU⟩
  have hpgen : IsGenericPoint p (hU.fromSpec ⁻¹' Z) := by
    rw [isGenericPoint_iff_specializes]
    intro q
    rw [← hU.fromSpec.isOpenEmbedding.isInducing.specializes_iff, hpη]
    exact hη.specializes_iff_mem
  change p.asIdeal ∈ minimalPrimes Γ(X, U)
  rw [← PrimeSpectrum.vanishingIdeal_singleton p,
    PrimeSpectrum.vanishingIdeal_mem_minimalPrimes]
  change closure ({p} : Set (Spec Γ(X, U))) ∈ irreducibleComponents (Spec Γ(X, U))
  rw [hpgen.def]
  exact preimage_mem_irreducibleComponents hZ hU.fromSpec.isOpenEmbedding ⟨η, hη.mem, p, hpη⟩

/-- The generic point of an irreducible component that is not in a quasi-compact open `W` has an
affine open neighbourhood that is disjoint from `W` and contained in a given affine one. -/
private lemma exists_affineOpen_le_disjoint {X : Scheme.{u}} [QuasiSeparatedSpace X]
    (W U : X.Opens) (hW : IsCompact (W : Set X)) (hU : IsAffineOpen U)
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X)
    (η : X) (hη : IsGenericPoint η Z) (hηU : η ∈ U) (hηW : η ∉ W) :
    ∃ V : X.Opens, IsAffineOpen V ∧ η ∈ V ∧ V ≤ U ∧ Disjoint V W := by
  let T : TopologicalSpace.Opens (PrimeSpectrum Γ(X, U)) := hU.fromSpec ⁻¹ᵁ (U ⊓ W)
  have hTcompact : IsCompact (T : Set (PrimeSpectrum Γ(X, U))) :=
    hU.fromSpec.isOpenEmbedding.isInducing.isCompact_preimage'
      (QuasiSeparatedSpace.inter_isCompact (U : Set X) (W : Set X)
        U.isOpen hU.isCompact W.isOpen hW) (hU.range_fromSpec ▸ fun y hy ↦ hy.1)
  have hpT : hU.primeIdealOf ⟨η, hηU⟩ ∉ T := by
    intro hp
    change hU.fromSpec (hU.primeIdealOf ⟨η, hηU⟩) ∈ U ⊓ W at hp
    rw [hU.fromSpec_primeIdealOf] at hp
    exact hηW hp.2
  obtain ⟨f, hfp, hfdisj⟩ := PrimeSpectrum.exists_disjoint_basicOpen_of_mem_minimalPrimes
    (primeIdealOf_mem_minimalPrimes U hU Z hZ η hη hηU) hTcompact hpT
  refine ⟨X.basicOpen f, hU.basicOpen f, ?_, X.basicOpen_le f, ?_⟩
  · rw [← hU.fromSpec_image_basicOpen]
    exact ⟨_, (PrimeSpectrum.mem_basicOpen f _).2 hfp, hU.fromSpec_primeIdealOf ⟨η, hηU⟩⟩
  · rw [← TopologicalSpace.Opens.coe_disjoint]
    apply Set.disjoint_left.2
    intro y hyV hyW
    have hyU : y ∈ U := X.basicOpen_le f hyV
    have hybasic : hU.primeIdealOf ⟨y, hyU⟩ ∈ PrimeSpectrum.basicOpen f := by
      obtain ⟨q, hq, hqy⟩ : y ∈ hU.fromSpec ''ᵁ PrimeSpectrum.basicOpen f := by
        rwa [hU.fromSpec_image_basicOpen]
      exact hU.fromSpec.isOpenEmbedding.injective
        (hqy.trans (hU.fromSpec_primeIdealOf ⟨y, hyU⟩).symm) ▸ hq
    have hyT : hU.primeIdealOf ⟨y, hyU⟩ ∈ T := by
      change hU.fromSpec (hU.primeIdealOf ⟨y, hyU⟩) ∈ U ⊓ W
      simpa [hU.fromSpec_primeIdealOf] using ⟨hyU, hyW⟩
    exact Set.disjoint_left.mp hfdisj hybasic hyT

section PairwiseDisjoint

variable {X : AlgebraicGeometry.Scheme.{u}} {ι : Type v} [Finite ι]

/-- The generic point of an irreducible component lies in no other irreducible component. -/
private lemma eq_of_genericPoint_mem {Y : Type*} [TopologicalSpace Y] {Z Z' : Set Y}
    (hZ : Z ∈ irreducibleComponents Y) (hZ' : Z' ∈ irreducibleComponents Y) {η : Y}
    (hη : IsGenericPoint η Z) (h : η ∈ Z') : Z = Z' := by
  have hle : Z ⊆ Z' := hη ▸ closure_minimal (Set.singleton_subset_iff.mpr h)
    (isClosed_of_mem_irreducibleComponents _ hZ')
  exact hle.antisymm (hZ.2 hZ'.1 hle)

/-- The generic points of finitely many irreducible components of a quasi-separated scheme have
pairwise disjoint affine open neighbourhoods whose union is affine ([Stacks, Tag 01ZV]). -/
@[stacks 01ZV "pairwise disjoint neighborhoods"]
theorem exists_pairwise_disjoint_affine_opens_of_generic_points
    [QuasiSeparatedSpace X] (Z : ι → Set X)
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZ_injective : Injective Z)
    (η : ι → X) (hη : ∀ i, IsGenericPoint (η i) (Z i)) :
    ∃ U : ι → X.Opens,
      (∀ i, AlgebraicGeometry.IsAffineOpen (U i)) ∧
      (∀ i, η i ∈ U i) ∧
      Pairwise (Disjoint on U) ∧
      AlgebraicGeometry.IsAffineOpen (iSup U) := by
  classical
  let C : ι → Set X := fun i ↦ ⋃ j : {j // j ≠ i}, Z j
  have hC_closed (i : ι) : IsClosed (C i) :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_of_mem_irreducibleComponents _ (hZ j)
  have hηC (i : ι) : η i ∉ C i := by
    intro hi
    obtain ⟨j, hij⟩ := Set.mem_iUnion.mp hi
    exact j.2 (hZ_injective (eq_of_genericPoint_mem (hZ i) (hZ j) (hη i) hij)).symm
  choose S hS_aff hηS hSC using fun i ↦
    X.isBasis_affineOpens.exists_subset_of_mem_open (hηC i)
      (hC_closed i).isOpen_compl
  choose V hV_eq using hS_aff
  have hV_aff (i : ι) : AlgebraicGeometry.IsAffineOpen (V i) := (hV_eq i).1
  have hηV (i : ι) : η i ∈ V i := (hV_eq i).2.ge (hηS i)
  have hVC (i : ι) : (V i : Set X) ⊆ (C i)ᶜ := (hV_eq i).2 ▸ hSC i
  have hηW (i : ι) : η i ∉ (⨆ j : {j // j ≠ i}, V j) := by
    intro hi
    obtain ⟨j, hij⟩ := TopologicalSpace.Opens.mem_iSup.mp hi
    exact hVC j hij (Set.mem_iUnion.mpr ⟨⟨i, Ne.symm j.2⟩, (hη i).mem⟩)
  choose U hU_aff hηU hUV hUW using fun i ↦
    exists_affineOpen_le_disjoint (⨆ j : {j // j ≠ i}, V j) (V i)
      (by
        rw [TopologicalSpace.Opens.coe_iSup]
        exact isCompact_iUnion fun j ↦ (hV_aff j).isCompact)
      (hV_aff i) (Z i) (hZ i) (η i) (hη i) (hηV i) (hηW i)
  have hU_disj : Pairwise (Disjoint on U) := fun i j hij ↦
    (hUW i).mono_right <| (hUV j).trans <|
      le_iSup (fun k : {k // k ≠ i} ↦ V k) ⟨j, Ne.symm hij⟩
  exact ⟨U, hU_aff, hηU, hU_disj, IsAffineOpen.iSup_of_disjoint hU_aff hU_disj⟩

/-- The generic points of finitely many irreducible components of a quasi-separated scheme lie in
one affine open ([Stacks, Tag 01ZV]). -/
@[stacks 01ZV "common affine neighborhood"]
theorem exists_affine_open_containing_generic_points
    [QuasiSeparatedSpace X] (Z : ι → Set X)
    (hZ : ∀ i, Z i ∈ irreducibleComponents X) (hZ_injective : Injective Z)
    (η : ι → X) (hη : ∀ i, IsGenericPoint (η i) (Z i)) :
    ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ ∀ i, η i ∈ U := by
  obtain ⟨U, -, hηU, -, hsup⟩ :=
    exists_pairwise_disjoint_affine_opens_of_generic_points Z hZ hZ_injective η hη
  exact ⟨iSup U, hsup, fun i ↦ le_iSup U i (hηU i)⟩

end PairwiseDisjoint

/-- The generic points of finitely many irreducible components of a quasi-separated scheme and a
further point lie in one affine open ([Stacks, Tag 01ZX]). -/
@[stacks 01ZX]
theorem exists_affineOpen_mem_of_genericPoints_irreducibleComponents
    (X : Scheme.{u}) [QuasiSeparatedSpace X] {n : ℕ}
    (Z : Fin n → Set X) (hZ : ∀ i, Z i ∈ irreducibleComponents X)
    (hZ_injective : Function.Injective Z)
    (η : Fin n → X) (hη : ∀ i, IsGenericPoint (η i) (Z i)) (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∀ i, η i ∈ U := by
  classical
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let S := {i : Fin n | η i ∉ W}
  obtain ⟨U, hUaff, hηU, hUdisj, -⟩ :=
    exists_pairwise_disjoint_affine_opens_of_generic_points
      (fun i : S ↦ Z i) (fun i ↦ hZ i) (hZ_injective.comp Subtype.val_injective)
      (fun i : S ↦ η i) (fun i ↦ hη i)
  choose V hVaff hηV hVU hVW using fun i : S ↦
    exists_affineOpen_le_disjoint W (U i) hW.isCompact (hUaff i) (Z i) (hZ i)
      (η i) (hη i) (hηU i) i.2
  let V' : X.Opens := ⨆ i : S, V i
  have hV'aff : IsAffineOpen V' := IsAffineOpen.iSup_of_disjoint hVaff fun i j hij ↦
    Disjoint.mono (hVU i) (hVU j) (hUdisj hij)
  have hWV' : Disjoint W V' := (iSup_disjoint_iff.mpr hVW).symm
  refine ⟨W ⊔ V', hW.sup_of_disjoint hV'aff hWV', (le_sup_left : W ≤ W ⊔ V') hxW, ?_⟩
  intro i
  by_cases hi : η i ∈ W
  · exact (le_sup_left : W ≤ W ⊔ V') hi
  · exact (le_sup_right : V' ≤ W ⊔ V')
      (le_iSup (fun j : S ↦ V j) ⟨i, hi⟩ (hηV ⟨i, hi⟩))

end AlgebraicGeometry

end
