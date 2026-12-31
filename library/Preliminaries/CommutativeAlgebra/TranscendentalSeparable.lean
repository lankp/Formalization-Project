/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/TranscendentalSeparable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.Tags.EgaSgaAttribute
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Separably generated field extensions

Let `K/k` be a finitely generated field extension.

## Main results

* `exists_isTranscendenceBasis_and_adjoin_eq_top_of_isSeparablyGenerated`: if `K/k` is
  separably generated of transcendence degree `r`, then `K = k(x_1, …, x_{r+1})` with
  `x_1, …, x_r` a transcendence basis and `x_{r+1}` separable over `k(x_1, …, x_r)`.
* `exists_isPurelyInseparable_and_isSeparablyGenerated_of_essFiniteType`: there are finite purely
  inseparable extensions `k'/k` and `K'/K` with `k' ⊆ K'` and `K'/k'` separably generated.

## References

* [Stacks Project, Tag 030Q](https://stacks.math.columbia.edu/tag/030Q)
* [Stacks Project, Tag 04KM](https://stacks.math.columbia.edu/tag/04KM)
-/

@[expose] public section

namespace DCAG.FieldTheory.SeparatingBaseChange

open IntermediateField

/-- Finitely many finite witnesses inside `P` merge into one: if a property of finite subsets of
`P` is monotone and some witness has it for each index of a finite index set, then a single
witness has it for every index, namely the union of the witnesses. -/
private theorem exists_finset_subset_forall_of_monotone {α ι : Type*} {P : Set α}
    {p : Finset α → ι → Prop} (hp : ∀ {T T' : Finset α}, T ⊆ T' → ∀ i, p T i → p T' i)
    {s : Finset ι} (h : ∀ i ∈ s, ∃ T : Finset α, (T : Set α) ⊆ P ∧ p T i) :
    ∃ T : Finset α, (T : Set α) ⊆ P ∧ ∀ i ∈ s, p T i := by
  classical
  choose! T hTP hTp using h
  refine ⟨s.biUnion T, ?_, fun i hi ↦ hp (Finset.subset_biUnion_of_mem T hi) i (hTp i hi)⟩
  simp only [Finset.coe_biUnion, Set.iUnion_subset_iff]
  exact fun i hi ↦ hTP i (by simpa using hi)

section Ambient

variable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]

/-- Separability over a subfield persists over a larger subfield of the same field. -/
private theorem isSeparable_of_le {A B : IntermediateField F Ω} (h : A ≤ B) {x : Ω}
    (hx : IsSeparable ↥A x) : IsSeparable ↥B x :=
  hx.tower_top (L := extendScalars h)

/-- Separability descends to a subfield containing the coefficients of the minimal polynomial. -/
private theorem isSeparable_of_le_of_coeff_mem {A B : IntermediateField F Ω} (h : A ≤ B) {x : Ω}
    (hx : IsSeparable ↥B x) (hco : ∀ i, (((minpoly ↥B x).coeff i : ↥B) : Ω) ∈ A) :
    IsSeparable ↥A x := by
  have hlift : minpoly ↥B x ∈ Polynomial.lifts (inclusion h : ↥A →+* ↥B) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n ↦ ⟨⟨_, hco n⟩, Subtype.ext rfl⟩
  obtain ⟨q, hq⟩ := hlift
  replace hq : Polynomial.map (inclusion h : ↥A →+* ↥B) q = minpoly ↥B x := hq
  have hsepq : q.Separable := by
    rw [← Polynomial.separable_map (inclusion h : ↥A →+* ↥B), hq]; exact hx
  have hcomp : (algebraMap ↥B Ω).comp (inclusion h : ↥A →+* ↥B) = algebraMap ↥A Ω :=
    RingHom.ext fun _ ↦ rfl
  refine hsepq.of_dvd (minpoly.dvd _ _ ?_)
  rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map, hq]
  simpa [Polynomial.aeval_def] using minpoly.aeval ↥B x

/-- Adjoining elements separable over an intermediate field `A` creates no inseparability: every
element of `F(G ∪ A)` is separable over `A` if every element of `G` is. -/
private theorem isSeparable_of_mem_adjoin_union (A : IntermediateField F Ω) {G : Set Ω}
    (hG : ∀ y ∈ G, IsSeparable ↥A y) {x : Ω} (hx : x ∈ adjoin F (G ∪ (A : Set Ω))) :
    IsSeparable ↥A x := by
  have h : adjoin F (G ∪ (A : Set Ω)) ≤ restrictScalars F (separableClosure ↥A Ω) :=
    adjoin_le_iff.mpr (Set.union_subset (fun y hy ↦ mem_separableClosure_iff.mpr (hG y hy))
      (le_restrictScalars_separableClosure A))
  exact mem_separableClosure_iff.mp (h hx)

/-- An algebraically independent set over which the extension is separable is a separating
transcendence basis, hence witnesses separable generation in the sense of [stacks, 030O](1). -/
private theorem isSeparablyGenerated_of_algebraicIndependent {σ : Set Ω}
    (hind : AlgebraicIndependent F ((↑) : σ → Ω)) (hsep : Algebra.IsSeparable ↥(adjoin F σ) Ω) :
    Algebra.IsSeparablyGenerated F Ω := by
  refine ⟨σ, hind.isTranscendenceBasis_iff_isAlgebraic.mpr ?_, hsep⟩
  rw [Subtype.range_coe, ← isAlgebraic_adjoin_iff_top]
  exact Algebra.IsSeparable.isAlgebraic ↥(adjoin F σ) Ω

/-- Enlarging the finite half of a two-part adjunction. -/
private theorem adjoin_union_mono_left {T T' : Finset Ω} (h : T ⊆ T') (V : Set Ω) :
    adjoin F ((T : Set Ω) ∪ V) ≤ adjoin F ((T' : Set Ω) ∪ V) :=
  adjoin.mono F _ _ (Set.union_subset_union_left V (by exact_mod_cast h))

/-- Only finitely many elements of `P` are needed: if `x` lies in the subextension of `Ω/F`
generated by `P ∪ V`, then it lies in the one generated by `T ∪ V` for some finite `T ⊆ P`. -/
private theorem exists_finset_subset_mem_adjoin_union (P V : Set Ω) {x : Ω}
    (hx : x ∈ adjoin F (P ∪ V)) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ P ∧ x ∈ adjoin F ((T : Set Ω) ∪ V) := by
  rw [Set.union_comm, ← adjoin_adjoin_left] at hx
  obtain ⟨T, hTP, hT⟩ := exists_finset_of_mem_adjoin (F := ↥(adjoin F V)) hx
  exact ⟨T, hTP, by rw [Set.union_comm, ← adjoin_adjoin_left]; exact hT⟩

/-- If `x` is separable over `F(P ∪ V)`, then it is separable over `F(T ∪ V)` for some finite
`T ⊆ P`. -/
private theorem exists_finset_subset_isSeparable_adjoin_union (P V : Set Ω) {x : Ω}
    (hx : IsSeparable ↥(adjoin F (P ∪ V)) x) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ P ∧ IsSeparable ↥(adjoin F ((T : Set Ω) ∪ V)) x := by
  set B := adjoin F (P ∪ V)
  obtain ⟨T, hTP, hT⟩ := exists_finset_subset_forall_of_monotone (P := P)
    (p := fun T i ↦ (((minpoly ↥B x).coeff i : ↥B) : Ω) ∈ adjoin F ((T : Set Ω) ∪ V))
    (fun hTT' _ hi ↦ adjoin_union_mono_left hTT' V hi)
    (s := Finset.range ((minpoly ↥B x).natDegree + 1))
    (fun i _ ↦ exists_finset_subset_mem_adjoin_union P V ((minpoly ↥B x).coeff i).2)
  refine ⟨T, hTP, isSeparable_of_le_of_coeff_mem
    (adjoin.mono F _ _ (Set.union_subset_union_left V hTP)) hx fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.range ((minpoly ↥B x).natDegree + 1)
  · exact hT i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using hi)]
    simp

/-- Separability of an element of an intermediate field `M` over a subextension `D` of `M` is the
separability of the underlying element of the ambient field over the lift of `D`. -/
private theorem isSeparable_lift_iff {M : IntermediateField F Ω} (D : IntermediateField F ↥M)
    (x : ↥M) : IsSeparable ↥(lift D) (x : Ω) ↔ IsSeparable ↥D x := by
  set N : IntermediateField ↥(lift D) Ω := extendScalars (lift_le D)
  let e₁ : ↥D ≃+* ↥(lift D) := (liftAlgEquiv D).toRingEquiv
  let e₂ : ↥M ≃+* ↥N :=
    { toFun := fun y ↦ ⟨y.1, y.2⟩, invFun := fun y ↦ ⟨y.1, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
  have he : (algebraMap ↥(lift D) ↥N).comp (e₁ : ↥D →+* ↥(lift D))
      = (e₂ : ↥M →+* ↥N).comp (algebraMap ↥D ↥M) := RingHom.ext fun _ ↦ Subtype.ext rfl
  have he' : (algebraMap ↥D ↥M).comp (e₁.symm : ↥(lift D) →+* ↥D)
      = (e₂.symm : ↥N →+* ↥M).comp (algebraMap ↥(lift D) ↥N) := RingHom.ext fun _ ↦ Subtype.ext rfl
  have hmin : minpoly ↥(lift D) ((x : Ω)) = minpoly ↥(lift D) (e₂ x) :=
    minpoly.algHom_eq N.val Subtype.val_injective (e₂ x)
  have hiff : IsSeparable ↥(lift D) ((x : Ω)) ↔ IsSeparable ↥(lift D) (e₂ x) := by
    unfold IsSeparable
    rw [hmin]
  rw [hiff]
  exact ⟨fun h ↦ by simpa using IsSeparable.of_equiv_equiv e₁.symm e₂.symm he' h,
    IsSeparable.of_equiv_equiv e₁ e₂ he⟩

/-- Elements of the perfect closure of `F` in `Ω` are integral over `F`. -/
private theorem isIntegral_of_mem_perfectClosure {x : Ω} (hx : x ∈ perfectClosure F Ω) :
    IsIntegral F x :=
  (Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : ↥(perfectClosure F Ω))).map (perfectClosure F Ω).val

end Ambient

section Tower

variable {k K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower k K Ω]

/-- The subextension of `Ω/k` generated by `K` and a set `S` is the subextension of `Ω/K`
generated by `S`. -/
private theorem restrictScalars_adjoin_base (S : Set Ω) :
    restrictScalars k (adjoin K S) = adjoin k (Set.range (algebraMap K Ω) ∪ S) := by
  refine le_antisymm ?_ (adjoin_le_iff.mpr (Set.union_subset ?_ (subset_adjoin K S)))
  · have hr : ∀ y : K, algebraMap K Ω y ∈ adjoin k (Set.range (algebraMap K Ω) ∪ S) :=
      fun y ↦ subset_adjoin k _ (Or.inl ⟨y, rfl⟩)
    have hle : adjoin K S ≤
        (adjoin k (Set.range (algebraMap K Ω) ∪ S)).toSubfield.toIntermediateField hr :=
      adjoin_le_iff.mpr fun y hy ↦ subset_adjoin k _ (Or.inr hy)
    exact fun x hx ↦ hle hx
  · rintro y ⟨z, rfl⟩
    exact algebraMap_mem _ z

/-- Adjoining to `k` the part inside `K'` of a finite set of the perfect closure of `k` in `Ω`
is finite. -/
private theorem finiteDimensional_adjoin_preimage_of_subset_perfectClosure
    (k : Type*) {K Ω : Type*} [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower k K Ω] (K' : IntermediateField K Ω) {T : Finset Ω}
    (hT : (T : Set Ω) ⊆ (perfectClosure k Ω : Set Ω)) :
    FiniteDimensional k ↥(adjoin k (Subtype.val ⁻¹' (T : Set Ω) : Set ↥K')) := by
  have : Finite ↥(Subtype.val ⁻¹' (T : Set Ω) : Set ↥K') :=
    (Set.Finite.preimage Subtype.val_injective.injOn T.finite_toSet).to_subtype
  exact finiteDimensional_adjoin fun x hx ↦
    (isIntegral_algHom_iff (K'.val.restrictScalars k) Subtype.val_injective).mp
      (isIntegral_of_mem_perfectClosure (hT hx))

end Tower

/-- For a finite set `g` in a perfect field `Ω` and the perfect closure `P` of `k` in `Ω` the field
`P(g)` has a finite separating transcendence basis over `P`, and this is algebraically independent
over `k`. -/
private theorem exists_separating_basis_adjoin_perfectClosure (k : Type*) {Ω : Type*} [Field k]
    [Field Ω] [Algebra k Ω] [PerfectField Ω] (g : Finset Ω) :
    ∃ s : Finset Ω, (s : Set Ω) ⊆ adjoin k ((perfectClosure k Ω : Set Ω) ∪ g) ∧
      AlgebraicIndependent k ((↑) : s → Ω) ∧
      ∀ x ∈ adjoin k ((perfectClosure k Ω : Set Ω) ∪ g),
        IsSeparable ↥(adjoin k ((perfectClosure k Ω : Set Ω) ∪ s)) x := by
  classical
  let P := perfectClosure k Ω
  let M := adjoin P (g : Set Ω)
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField P M
  have hs' : ((s.image Subtype.val : Finset Ω) : Set Ω) = Subtype.val '' (s : Set M) :=
    Finset.coe_image
  have hM {x : Ω} : x ∈ adjoin k ((P : Set Ω) ∪ g) ↔ x ∈ M := by
    rw [← restrictScalars_adjoin k P, mem_restrictScalars]
  refine ⟨s.image Subtype.val, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hs']
    rintro _ ⟨y, -, rfl⟩
    exact hM.mpr y.2
  · have h : AlgebraicIndependent P ((↑) : Subtype.val '' (s : Set M) → Ω) :=
      (hs.1.map' (f := M.val) Subtype.val_injective).image
    rw [← hs'] at h
    exact h.restrictScalars (FaithfulSMul.algebraMap_injective k P)
  · have h : IsSeparable ↥(lift (adjoin P (s : Set M))) x :=
      (isSeparable_lift_iff _ _).mpr (Algebra.IsSeparable.isSeparable _ (⟨x, hM.mp hx⟩ : M))
    rw [lift_adjoin, ← hs'] at h
    rw [← restrictScalars_adjoin k P]
    exact h

/-- Let `s` lie in `F(P ∪ g)` and let `g` be separable over `F(P ∪ s)`, for finite sets `s` and `g`.
Then the same holds for a finite part of `P`. -/
private theorem exists_finset_subset_and_isSeparable {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    {P : Set Ω} {s g : Finset Ω} (hs : (s : Set Ω) ⊆ adjoin F (P ∪ g))
    (hg : ∀ y ∈ g, IsSeparable ↥(adjoin F (P ∪ s)) y) :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ P ∧ (s : Set Ω) ⊆ adjoin F ((T : Set Ω) ∪ g) ∧
      ∀ y ∈ g, IsSeparable ↥(adjoin F ((T : Set Ω) ∪ s)) y := by
  classical
  obtain ⟨T₁, hT₁P, hT₁⟩ := exists_finset_subset_forall_of_monotone (P := P) (s := g)
    (p := fun T y ↦ IsSeparable ↥(adjoin F ((T : Set Ω) ∪ s)) y)
    (fun h _ hy ↦ isSeparable_of_le (adjoin_union_mono_left h s) hy)
    fun y hy ↦ exists_finset_subset_isSeparable_adjoin_union P s (hg y hy)
  obtain ⟨T₂, hT₂P, hT₂⟩ := exists_finset_subset_forall_of_monotone (P := P) (s := s)
    (p := fun T z ↦ z ∈ adjoin F ((T : Set Ω) ∪ g))
    (fun h _ hz ↦ adjoin_union_mono_left h g hz)
    fun z hz ↦ exists_finset_subset_mem_adjoin_union P g (hs hz)
  refine ⟨T₁ ∪ T₂, ?_, fun z hz ↦ ?_, fun y hy ↦ ?_⟩
  · rw [Finset.coe_union]
    exact Set.union_subset hT₁P hT₂P
  · exact adjoin_union_mono_left Finset.subset_union_right _ (hT₂ z hz)
  · exact isSeparable_of_le (adjoin_union_mono_left Finset.subset_union_left _) (hT₁ y hy)

/-- The mathematical content of [stacks, 04KM], at the level of intermediate fields of `Ω/k`:
finitely many elements `T` of the perfect closure of `k` in `Ω` suffice, in the sense that the
compositum `K(T)` has a separating transcendence basis over `k(T)`. -/
private theorem exists_finset_subset_perfectClosure_isTranscendenceBasis_isSeparable
    (k K Ω : Type*) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] [PerfectField Ω] [Algebra.EssFiniteType k K] :
    ∃ (T : Finset Ω) (s : Set Ω), (T : Set Ω) ⊆ (perfectClosure k Ω : Set Ω) ∧
      s ⊆ (adjoin K (T : Set Ω) : Set Ω) ∧ AlgebraicIndependent k ((↑) : s → Ω) ∧
      ∀ x ∈ adjoin K (T : Set Ω), IsSeparable ↥(adjoin k ((T : Set Ω) ∪ s)) x := by
  classical
  -- a finite generating set `g` of the image of `K` in `Ω`
  obtain ⟨g₀, hg₀⟩ := IntermediateField.fg_top k K
  let g : Finset Ω := g₀.image (algebraMap K Ω)
  have hg : adjoin k (Set.range (algebraMap K Ω)) = adjoin k (g : Set Ω) := by
    have h := adjoin_map k (g₀ : Set K) (IsScalarTower.toAlgHom k K Ω)
    rw [hg₀, ← AlgHom.fieldRange_eq_map] at h
    rw [Finset.coe_image]
    exact (adjoin_self k (IsScalarTower.toAlgHom k K Ω).fieldRange).trans h
  obtain ⟨s, hs, hind, hsep⟩ := exists_separating_basis_adjoin_perfectClosure k g
  obtain ⟨T, hTP, hsT, hgT⟩ := exists_finset_subset_and_isSeparable hs fun y hy ↦
    hsep y (subset_adjoin k _ (Or.inr hy))
  have hKT : restrictScalars k (adjoin K (T : Set Ω)) = adjoin k ((T : Set Ω) ∪ g) := by
    rw [restrictScalars_adjoin_base, adjoin_union, hg, ← adjoin_union, Set.union_comm]
  refine ⟨T, s, hTP, fun z hz ↦ hKT.ge (hsT hz), hind, fun x hx ↦ ?_⟩
  refine isSeparable_of_mem_adjoin_union _ hgT (adjoin_le_iff.mpr ?_ (hKT.le hx))
  exact Set.union_subset (fun y hy ↦ subset_adjoin k _ (Or.inr (subset_adjoin k _ (Or.inl hy))))
    (fun y hy ↦ subset_adjoin k _ (Or.inl hy))

/-- Let `T` and `s` be subsets of an intermediate field `M` of `Ω/K` that is separable over
`k(T ∪ s)`, for a subfield `k` of `K`. Then `M` is separable over `k(T)(s)`, read inside `M`. -/
private theorem isSeparable_adjoin_adjoin_preimage {k K Ω : Type*} [Field k] [Field K] [Field Ω]
    [Algebra k K] [Algebra k Ω] [Algebra K Ω] [IsScalarTower k K Ω] (M : IntermediateField K Ω)
    {T s : Set Ω} (hT : T ⊆ M) (hs : s ⊆ M)
    (hsep : ∀ x ∈ M, IsSeparable ↥(adjoin k (T ∪ s)) x) :
    Algebra.IsSeparable ↥(adjoin ↥(adjoin k (Subtype.val ⁻¹' T : Set M))
      (Subtype.val ⁻¹' s : Set M)) M := by
  have hlift : lift (F := restrictScalars k M)
      (adjoin k (Subtype.val ⁻¹' T ∪ Subtype.val ⁻¹' s : Set M)) = adjoin k (T ∪ s) := by
    refine (lift_adjoin k (restrictScalars k M) _).trans (congrArg (adjoin k) ?_)
    have h : T ∪ s ⊆ Set.range (Subtype.val : M → Ω) :=
      fun x hx ↦ ⟨⟨x, Set.union_subset hT hs hx⟩, rfl⟩
    exact Set.image_preimage_eq_of_subset h
  refine ⟨fun x ↦ ?_⟩
  have h := (isSeparable_lift_iff _ _).mp (isSeparable_of_le hlift.ge (hsep x x.2))
  exact isSeparable_of_le (adjoin_adjoin_left k _ _).ge h

/-- The mathematical content of [stacks, 04KM]: for a finitely generated field extension `K/k`
inside a perfect field `Ω`, finitely many elements `T` of the perfect closure of `k` in `Ω`
suffice, in the sense that `K(T)` is separably generated over `k(T)`. -/
private theorem exists_finset_subset_perfectClosure_isSeparablyGenerated
    (k K Ω : Type*) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] [PerfectField Ω] [Algebra.EssFiniteType k K] :
    ∃ T : Finset Ω, (T : Set Ω) ⊆ (perfectClosure k Ω : Set Ω) ∧
      Algebra.IsSeparablyGenerated
        ↥(adjoin k (Subtype.val ⁻¹' (T : Set Ω) : Set ↥(adjoin K (T : Set Ω))))
        ↥(adjoin K (T : Set Ω)) := by
  obtain ⟨T, s, hTP, hsK, hind, hsep⟩ :=
    exists_finset_subset_perfectClosure_isTranscendenceBasis_isSeparable k K Ω
  refine ⟨T, hTP, ?_⟩
  let K' : IntermediateField K Ω := adjoin K (T : Set Ω)
  let k' : IntermediateField k K' := adjoin k (Subtype.val ⁻¹' (T : Set Ω))
  have : FiniteDimensional k k' :=
    finiteDimensional_adjoin_preimage_of_subset_perfectClosure k K' hTP
  have hind' : AlgebraicIndependent k ((↑) : (Subtype.val ⁻¹' s : Set K') → K') := by
    refine .of_comp (K'.val.restrictScalars k) ?_
    exact hind.comp (fun z : (Subtype.val ⁻¹' s : Set K') ↦ (⟨z.1.1, z.2⟩ : s))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
  exact isSeparablyGenerated_of_algebraicIndependent
    ((Algebra.IsAlgebraic.algebraicIndependent_iff k k').mp hind')
    (isSeparable_adjoin_adjoin_preimage K' (subset_adjoin K _) hsK hsep)

/-- Let `K/k` be a finitely generated field extension and let `Ω/K` be perfect. In `Ω` there are
finite purely inseparable extensions `k'/k` and `K'/K` with `k' ⊆ K'` and `K'/k'` separably
generated. -/
@[stacks 04KM]
theorem _root_.exists_isPurelyInseparable_and_isSeparablyGenerated_of_essFiniteType
    (k K Ω : Type*) [Field k] [Field K] [Field Ω] [Algebra k K] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower k K Ω] [PerfectField Ω] [Algebra.EssFiniteType k K] :
    ∃ (K' : IntermediateField K Ω) (k' : IntermediateField k ↥K'),
      Module.Finite K ↥K' ∧ IsPurelyInseparable K ↥K' ∧
      Module.Finite k ↥k' ∧ IsPurelyInseparable k ↥k' ∧
      Algebra.IsSeparablyGenerated ↥k' ↥K' := by
  obtain ⟨T, hT, hsg⟩ := exists_finset_subset_perfectClosure_isSeparablyGenerated k K Ω
  obtain ⟨q, hq⟩ := ExpChar.exists k
  have hqK : ExpChar K q := expChar_of_injective_algebraMap (algebraMap k K).injective q
  set K' : IntermediateField K Ω := adjoin K (T : Set Ω)
  set S : Set ↥K' := Subtype.val ⁻¹' (T : Set Ω)
  refine ⟨K', adjoin k S, ?_, ?_, ?_, ?_, hsg⟩
  · exact finiteDimensional_adjoin fun x hx ↦ (isIntegral_of_mem_perfectClosure (hT hx)).tower_top
  · refine (le_perfectClosure_iff K Ω K').mp (adjoin_le_iff.mpr fun x hx ↦ ?_)
    obtain ⟨n, c, hc⟩ := (mem_perfectClosure_iff_pow_mem q).mp (hT hx)
    exact (mem_perfectClosure_iff_pow_mem q).mpr
      ⟨n, algebraMap k K c, by rw [← IsScalarTower.algebraMap_apply]; exact hc⟩
  · exact finiteDimensional_adjoin_preimage_of_subset_perfectClosure k K' hT
  · refine (le_perfectClosure_iff k ↥K' _).mp (adjoin_le_iff.mpr fun x hx ↦ ?_)
    obtain ⟨n, c, hc⟩ := (mem_perfectClosure_iff_pow_mem q).mp (hT hx)
    refine (mem_perfectClosure_iff_pow_mem q).mpr ⟨n, c, Subtype.val_injective ?_⟩
    push_cast
    exact hc

end DCAG.FieldTheory.SeparatingBaseChange

/-- Let `K/k` be finitely generated, separably generated and of transcendence degree `r`. Then
`K = k(x_1, …, x_{r+1})` with a transcendence basis `x_1, …, x_r` and `x_{r+1}` separable over
`k(x_1, …, x_r)`. -/
@[stacks 030Q]
theorem exists_isTranscendenceBasis_and_adjoin_eq_top_of_isSeparablyGenerated
    (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.IsSeparablyGenerated k K]
    (hfg : (⊤ : IntermediateField k K).FG)
    (r : ℕ) (hr : Algebra.trdeg k K = r) :
    ∃ x : Fin (r + 1) → K,
      IsTranscendenceBasis k (fun i : Fin r ↦ x i.castSucc) ∧
      IntermediateField.adjoin k (Set.range x) = ⊤ ∧
      IsSeparable
        (↥(IntermediateField.adjoin k (Set.range (fun i : Fin r ↦ x i.castSucc))))
        (x (Fin.last r)) := by
  obtain ⟨s, hs, hsep⟩ := Algebra.IsSeparablyGenerated.isSeparable (k := k) (K := K)
  let x : s → K := (↑)
  have hx : IsTranscendenceBasis k x := hs
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range x)) K := by
    rwa [Subtype.range_coe]
  have hcard := hx.lift_cardinalMk_eq_trdeg
  rw [hr, Cardinal.lift_natCast, Cardinal.lift_eq_nat_iff] at hcard
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp hcard
  let F := IntermediateField.adjoin k (Set.range x)
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.EssFiniteType F K := .of_comp k F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element F K
  refine ⟨Fin.snoc (x ∘ e.symm) θ, ?_⟩
  have hy : (fun i : Fin r ↦ (Fin.snoc (x ∘ e.symm) θ : Fin (r + 1) → K) i.castSucc) = x ∘ e.symm :=
    funext fun i ↦ Fin.snoc_castSucc ..
  rw [hy, Fin.snoc_last, Fin.range_snoc, EquivLike.range_comp]
  refine ⟨(isTranscendenceBasis_equiv e.symm).mpr hx, ?_, Algebra.IsSeparable.isSeparable' θ⟩
  rw [← Set.union_singleton, ← IntermediateField.adjoin_adjoin_left, hθ,
    IntermediateField.restrictScalars_top]
