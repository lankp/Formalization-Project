/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Dimension/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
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
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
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
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.SymmetricAway.DegreeOneChart
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# The dimension of projective space

Projective space `ℙ^{r-1}` over a field `K`, the `Proj` of the polynomial algebra on `r` variables,
has dimension `r - 1`, and every irreducible component of it has this dimension.

## Main results

* `DCAG.ProjectiveSpace.topologicalKrullDim_basicOpen`: A standard chart of projective space has
  dimension one less than the number of variables.
* `DCAG.ProjectiveSpace.topologicalKrullDim_proj`: The dimension of projective space over a field is
  one less than the number of variables.
* `DCAG.ProjectiveSpace.irreducibleSpace_basicOpen`: Each standard chart of projective space over a
  field is irreducible: it is the spectrum of a polynomial algebra over the field.
* `DCAG.ProjectiveSpace.basicOpen_subset_of_mem_irreducibleComponents`: An irreducible component of
  projective space contains every standard chart that it meets.
* `DCAG.ProjectiveSpace.equidimensional_proj`: Every irreducible component of projective space over
  a field has the dimension of the whole space.
* `DCAG.ProjectiveSpace.equidimensional_and_topologicalKrullDim_proj_fin`: `ℙ^{r-1}` over a field is
  equidimensional of dimension `r - 1`: the two conditions that
  `AlgebraicGeometry.RelativeDimension` asks of a nonempty fibre.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 0055](https://stacks.math.columbia.edu/tag/0055)
* [Stacks Project, Tag 0058](https://stacks.math.columbia.edu/tag/0058)
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial TopologicalSpace DCAG.SymmetricAway

namespace DCAG.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

universe u v

/-! ### The standard covering -/

section Covering

variable {R : Type u} [CommRing R] {σ : Type v}

/-- The standard opens `D₊(Xᵢ)` cover `Proj` of the polynomial algebra graded by total degree. -/
@[stacks 01NG "standard-open covering"]
theorem iSup_basicOpen_X_eq_top (R : Type u) [CommRing R] (σ : Type v) :
    (⨆ i : σ, Proj.basicOpen (homogeneousSubmodule σ R) (X i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ X (fun i ↦ ⟨1, X_mem_homogeneousSubmodule_one i⟩)
    (adjoin_range_X_gradeZero R σ)

/-- Every point of `Proj` of the polynomial algebra lies in one of the standard charts. -/
theorem exists_mem_basicOpen_X (x : Proj (homogeneousSubmodule σ R)) :
    ∃ i : σ, x ∈ Proj.basicOpen (homogeneousSubmodule σ R) (X i) := by
  have hx : x ∈ (⨆ i : σ, Proj.basicOpen (homogeneousSubmodule σ R) (X i)) := by
    rw [iSup_basicOpen_X_eq_top]; trivial
  exact Opens.mem_iSup.mp hx

end Covering

variable {K : Type u} [Field K] {σ : Type v} [Finite σ]

/-! ### The standard charts -/

/-- Removing one index from a finite type drops its cardinality by one. -/
theorem card_subtype_ne (i : σ) : Nat.card {j : σ // j ≠ i} = Nat.card σ - 1 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

/-- A standard chart of projective space over a field is a domain: it is a polynomial algebra. -/
instance isDomainChartRing (i : σ) : IsDomain (chartRing K i) :=
  MulEquiv.isDomain (MvPolynomial {j : σ // j ≠ i} K)
    (chartAlgEquiv (R := K) i).symm.toRingEquiv.toMulEquiv

/-- A standard chart of projective space over a field has Krull dimension one less than the
number of variables. -/
theorem ringKrullDim_chartRing (i : σ) :
    ringKrullDim (chartRing K i) = ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞) := by
  rw [← ringKrullDim_eq_of_ringEquiv (chartAlgEquiv (R := K) i).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_natCard, card_subtype_ne]
  norm_cast

/-- The standard chart `D₊(Xᵢ)` of projective space is the spectrum of the chart ring. -/
def chartHomeo (i : σ) :
    ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
        Set (Proj (homogeneousSubmodule σ K)))) ≃ₜ PrimeSpectrum (chartRing K i) :=
  (Proj.basicOpenIsoSpec (homogeneousSubmodule σ K) (X i)
    (X_mem_homogeneousSubmodule_one i) Nat.one_pos).hom.homeomorph

/-- A standard chart of projective space has dimension one less than the number of variables. -/
theorem topologicalKrullDim_basicOpen (i : σ) :
    topologicalKrullDim ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
        Set (Proj (homogeneousSubmodule σ K)))) = ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞) := by
  rw [IsHomeomorph.topologicalKrullDim_eq _ (chartHomeo (K := K) i).isHomeomorph,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_chartRing]

/-! ### The dimension -/

/-- Projective space has dimension at most one less than the number of variables: the dimension
is the supremum of the local dimensions, and every point has a chart for a neighbourhood. -/
theorem topologicalKrullDim_le (K : Type u) [Field K] (σ : Type v) [Finite σ] :
    topologicalKrullDim (Proj (homogeneousSubmodule σ K))
      ≤ ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞) := by
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  obtain ⟨i, hi⟩ := exists_mem_basicOpen_X (R := K) x
  refine le_trans ?_ (topologicalKrullDim_basicOpen (K := K) i).le
  exact topologicalKrullDimAt_le_of_isOpen (Proj.basicOpen (homogeneousSubmodule σ K) (X i)).2 hi

/-- Projective space has dimension at least one less than the number of variables: a chart is a
subspace of it. -/
theorem le_topologicalKrullDim (K : Type u) [Field K] {σ : Type v} [Finite σ] (i : σ) :
    ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞)
      ≤ topologicalKrullDim (Proj (homogeneousSubmodule σ K)) := by
  rw [← topologicalKrullDim_basicOpen (K := K) i]
  exact topologicalKrullDim_subspace_le (Proj (homogeneousSubmodule σ K))
    ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) : Set (Proj (homogeneousSubmodule σ K))))

/-- The dimension of projective space over a field is one less than the number of variables. -/
theorem topologicalKrullDim_proj (K : Type u) [Field K] (σ : Type v) [Finite σ] [Nonempty σ] :
    topologicalKrullDim (Proj (homogeneousSubmodule σ K))
      = ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞) :=
  le_antisymm (topologicalKrullDim_le K σ) (le_topologicalKrullDim K (Classical.arbitrary σ))

/-! ### Equidimensionality -/

/-- Each standard chart of projective space over a field is irreducible: it is the spectrum of a
polynomial algebra over the field. -/
instance irreducibleSpace_basicOpen (i : σ) :
    IrreducibleSpace ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
      Set (Proj (homogeneousSubmodule σ K)))) :=
  have : Nonempty ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
      Set (Proj (homogeneousSubmodule σ K)))) :=
    Nonempty.map (chartHomeo (K := K) i).symm inferInstance
  (chartHomeo (K := K) i).isOpenEmbedding.irreducibleSpace

omit [Finite σ] in
/-- An irreducible component of projective space contains every standard chart that it meets. -/
theorem basicOpen_subset_of_mem_irreducibleComponents
    {Z : Set (Proj (homogeneousSubmodule σ K))}
    (hZ : Z ∈ irreducibleComponents (Proj (homogeneousSubmodule σ K))) (i : σ)
    (hi : (Z ∩ (Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
      Set (Proj (homogeneousSubmodule σ K)))).Nonempty) :
    (Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
      Set (Proj (homogeneousSubmodule σ K))) ⊆ Z := by
  have hemb : Topology.IsOpenEmbedding
      (Subtype.val : ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
        Set (Proj (homogeneousSubmodule σ K)))) → Proj (homogeneousSubmodule σ K)) :=
    (Proj.basicOpen (homogeneousSubmodule σ K) (X i)).2.isOpenEmbedding_subtypeVal
  have hpre := preimage_mem_irreducibleComponents hZ hemb (by rwa [Subtype.range_val])
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hpre
  intro y hy
  have hmem : (⟨y, hy⟩ : ((Proj.basicOpen (homogeneousSubmodule σ K) (X i) :
      Set (Proj (homogeneousSubmodule σ K))))) ∈ Subtype.val ⁻¹' Z := by
    rw [hpre]; trivial
  exact hmem

/-- Every irreducible component of projective space over a field has the dimension of the whole
space. -/
theorem equidimensional_proj (K : Type u) [Field K] (σ : Type v) [Finite σ] :
    TopologicalSpace.Equidimensional (Proj (homogeneousSubmodule σ K)) := by
  have key : ∀ Z ∈ irreducibleComponents (Proj (homogeneousSubmodule σ K)),
      topologicalKrullDim Z = ((Nat.card σ - 1 : ℕ) : WithBot ℕ∞) := by
    intro Z hZ
    obtain ⟨x, hx⟩ := hZ.1.nonempty
    obtain ⟨i, hi⟩ := exists_mem_basicOpen_X (R := K) x
    have hsub := basicOpen_subset_of_mem_irreducibleComponents hZ i ⟨x, hx, hi⟩
    refine le_antisymm
      (le_trans (topologicalKrullDim_subspace_le _ Z) (topologicalKrullDim_le K σ)) ?_
    rw [← topologicalKrullDim_basicOpen (K := K) i]
    exact (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le
  intro Z hZ W hW
  rw [key Z hZ, key W hW]

/-! ### Projective space on `Fin r` variables -/

/-- The dimension of `ℙ^{r-1}` over a field is `r - 1`. -/
theorem topologicalKrullDim_proj_fin (K : Type u) [Field K] {r : ℕ} (hr : 0 < r) :
    topologicalKrullDim (Proj (homogeneousSubmodule (Fin r) K))
      = ((r - 1 : ℕ) : WithBot ℕ∞) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [topologicalKrullDim_proj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- `ℙ^{r-1}` over a field is equidimensional. -/
theorem equidimensional_proj_fin (K : Type u) [Field K] (r : ℕ) :
    TopologicalSpace.Equidimensional (Proj (homogeneousSubmodule (Fin r) K)) :=
  equidimensional_proj K (Fin r)

/-- `ℙ^{r-1}` over a field is equidimensional of dimension `r - 1`: the two conditions that
`AlgebraicGeometry.RelativeDimension` asks of a nonempty fibre. -/
theorem equidimensional_and_topologicalKrullDim_proj_fin (K : Type u) [Field K] {r : ℕ}
    (hr : 0 < r) :
    TopologicalSpace.Equidimensional (Proj (homogeneousSubmodule (Fin r) K)) ∧
      topologicalKrullDim (Proj (homogeneousSubmodule (Fin r) K))
        = ((r - 1 : ℕ) : WithBot ℕ∞) :=
  ⟨equidimensional_proj_fin K r, topologicalKrullDim_proj_fin K hr⟩

end DCAG.ProjectiveSpace
