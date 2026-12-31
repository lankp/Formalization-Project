/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/FieldExtensionCompleteIntersectionColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeOverField
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation

/-!
# Field extensions as filtered colimits of complete intersections

Every field extension `K/k` is the directed union of its subalgebras that are global complete
intersections over `k`.

## Main results

* `Subalgebra.exists_finset_subset_isGlobalCompleteIntersectionOver`: every finite subset of `K`
  lies in such a subalgebra.
* `Polynomial.ker_eval₂RingHom_eq_span_of_monic`: a monic polynomial of least degree among those
  that vanish at `e` generates the kernel of the evaluation at `e`.

## References

* [Stacks 07BV](https://stacks.math.columbia.edu/tag/07BV)
* [Stacks 037X](https://stacks.math.columbia.edu/tag/037X)
* [Stacks 00P0](https://stacks.math.columbia.edu/tag/00P0)
* [Stacks 031Y](https://stacks.math.columbia.edu/tag/031Y)
* [Stacks 030O](https://stacks.math.columbia.edu/tag/030O)
-/

@[expose] public section

open Polynomial

/-- Division by a monic polynomial: if `μ` is monic, `μ(e) = 0`, and no nonzero polynomial of
smaller degree vanishes at `e`, then `μ` generates the kernel of evaluation at `e`. -/
theorem Polynomial.ker_eval₂RingHom_eq_span_of_monic {R L : Type*} [CommRing R] [CommRing L]
    (φ : R →+* L) (e : L) {μ : R[X]} (hμ : μ.Monic) (he : μ.eval₂ φ e = 0)
    (hmin : ∀ p : R[X], p ≠ 0 → p.natDegree < μ.natDegree → p.eval₂ φ e ≠ 0) :
    RingHom.ker (eval₂RingHom φ e) = Ideal.span {μ} := by
  ext p
  simp only [RingHom.mem_ker, coe_eval₂RingHom, Ideal.mem_span_singleton]
  constructor
  · intro hp
    nontriviality R
    rw [← modByMonic_eq_zero_iff_dvd hμ]
    by_contra h
    refine hmin _ h (natDegree_lt_natDegree h (degree_modByMonic_lt p hμ)) ?_
    rw [modByMonic_eq_sub_mul_div p μ, eval₂_sub, eval₂_mul, hp, he, zero_mul, sub_zero]
  · rintro ⟨q, rfl⟩
    simp [eval₂_mul, he]

section

variable {k : Type*} [Field k]

/-- A `k`-algebra `B` has a finite presentation with `d` more variables than relations, and a
transcendence basis over `k` with `d` elements. -/
private def HasGoodPresentation (k B : Type*) [Field k] [CommRing B] [Algebra k B] (d : ℕ) : Prop :=
  (∃ (ι σ : Type) (_ : Finite ι) (_ : Finite σ) (_ : Algebra.Presentation k B ι σ),
    Nat.card ι = Nat.card σ + d) ∧
  ∃ (ι : Type) (_ : Finite ι) (x : ι → B), IsTranscendenceBasis k x ∧ Nat.card ι = d

/-- `HasGoodPresentation` is invariant under isomorphism. -/
private theorem HasGoodPresentation.of_algEquiv {B B' : Type*} [CommRing B] [CommRing B']
    [Algebra k B] [Algebra k B'] {d : ℕ} (e : B ≃ₐ[k] B') (h : HasGoodPresentation k B d) :
    HasGoodPresentation k B' d := by
  obtain ⟨⟨ι, σ, hι, hσ, P, hP⟩, ⟨κ, hκ, x, hx, hκd⟩⟩ := h
  refine ⟨⟨ι, σ, hι, hσ, P.ofAlgEquiv e, hP⟩, ⟨κ, hκ, e ∘ x, ?_, hκd⟩⟩
  exact AlgEquiv.isTranscendenceBasis e hx

/-- The field `k` itself: no variables, no relations, empty transcendence basis. -/
private theorem hasGoodPresentation_self : HasGoodPresentation k k 0 := by
  refine ⟨⟨PEmpty, PEmpty, inferInstance, inferInstance, Algebra.Presentation.id k, rfl⟩, ?_⟩
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k k
  have : IsEmpty ι := hx.1.isEmpty_of_isAlgebraic
  refine ⟨Empty, inferInstance, Empty.elim, ?_, Nat.card_of_isEmpty⟩
  have := (isTranscendenceBasis_equiv (Equiv.equivOfIsEmpty Empty ι) (f := x)).mpr hx
  convert this using 1

/-- Evaluation of one-variable `MvPolynomial`s at `X` is the standard isomorphism with `B[X]`. -/
private theorem aeval_X_eq_uniqueAlgEquiv (B : Type*) [CommRing B] :
    MvPolynomial.aeval (fun _ : Unit ↦ (X : B[X])) =
      (MvPolynomial.uniqueAlgEquiv B Unit).toAlgHom :=
  MvPolynomial.algHom_ext fun _ ↦ by simp [MvPolynomial.uniqueAlgEquiv_apply]

/-- The presentation of `B[X]` over `B` with one variable and no relations. -/
private noncomputable def polynomialPresentation (B : Type*) [CommRing B] :
    Algebra.Presentation B B[X] Unit Empty where
  toGenerators := Algebra.Generators.ofSurjective (fun _ ↦ X) (by
    rw [aeval_X_eq_uniqueAlgEquiv]; exact (MvPolynomial.uniqueAlgEquiv B Unit).surjective)
  relation := Empty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    simp only [Set.range_eq_empty, Ideal.span_empty]
    refine ((RingHom.injective_iff_ker_eq_bot _).mp ?_).symm
    change Function.Injective (MvPolynomial.aeval (fun _ : Unit ↦ (X : B[X])))
    rw [aeval_X_eq_uniqueAlgEquiv]
    exact (MvPolynomial.uniqueAlgEquiv B Unit).injective

/-- Passing from `B` to `B[X]` adds one variable, no relation and one transcendental element. -/
private theorem HasGoodPresentation.polynomial {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]
    {d : ℕ} (h : HasGoodPresentation k B d) : HasGoodPresentation k B[X] (d + 1) := by
  obtain ⟨⟨ι, σ, hι, hσ, P, hP⟩, ⟨κ, hκ, x, hx, hκd⟩⟩ := h
  refine ⟨⟨Unit ⊕ ι, Empty ⊕ σ, inferInstance, inferInstance, (polynomialPresentation B).comp P,
    ?_⟩, ⟨Unit ⊕ κ, inferInstance, _, hx.sumElim_comp (.polynomial Unit B), ?_⟩⟩
  · simp [Nat.card_sum, hP]; ring
  · simp [Nat.card_sum, hκd]; ring

/-- `HasGoodPresentation` passes to the image of an injective algebra map. -/
private theorem HasGoodPresentation.range {B K : Type*} [CommRing B] [Algebra k B] [CommRing K]
    [Algebra k K] {d : ℕ} (h : HasGoodPresentation k B d) (Ψ : B →ₐ[k] K)
    (hΨ : Function.Injective Ψ) : HasGoodPresentation k Ψ.range d :=
  h.of_algEquiv (AlgEquiv.ofInjective Ψ hΨ)

/-- The quotient `B_g[Y]/(μ)` of the polynomial ring over a principal localization of `B` by a
single polynomial, written with a one-variable `MvPolynomial` ring. -/
private abbrev LocalizationQuotient {B : Type*} [CommRing B] (g : B)
    (μ : (Localization.Away g)[X]) :=
  MvPolynomial Unit (Localization.Away g) ⧸
    Ideal.span (Set.range fun _ : Unit ↦ (MvPolynomial.uniqueAlgEquiv _ Unit).symm μ)

/-- `B_g[Y]/(μ)` is integral over `B_g` when `μ` is monic. -/
private theorem isIntegral_localizationQuotient {B : Type*} [CommRing B] (g : B)
    {μ : (Localization.Away g)[X]} (hμ : μ.Monic) :
    Algebra.IsIntegral (Localization.Away g) (LocalizationQuotient g μ) := by
  set I := Ideal.span (Set.range fun _ : Unit ↦ (MvPolynomial.uniqueAlgEquiv _ Unit).symm μ)
  let π := Ideal.Quotient.mkₐ (Localization.Away g) I
  have hX : IsIntegral (Localization.Away g) (π (MvPolynomial.X ())) := by
    refine ⟨μ, hμ, ?_⟩
    rw [← Polynomial.aeval_def, Polynomial.aeval_algHom_apply]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (Ideal.subset_span ⟨(), rfl⟩)
  refine ⟨fun t ↦ ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective (Localization.Away g) I t
  induction p using MvPolynomial.induction_on with
  | C a => simpa [π] using isIntegral_algebraMap (x := a)
  | add p q hp hq =>
    rw [map_add]; exact IsIntegral.add (A := MvPolynomial Unit (Localization.Away g) ⧸ I) hp hq
  | mul_X p i hp =>
    rw [map_mul]; exact IsIntegral.mul (A := MvPolynomial Unit (Localization.Away g) ⧸ I) hp hX

/-- Passing from `B` to `B_g[Y]/(μ)`, with `μ` monic and `B → B_g[Y]/(μ)` injective, adds two
variables and two relations and keeps the transcendence basis. -/
private theorem HasGoodPresentation.localizationQuotient {B : Type*} [CommRing B] [IsDomain B]
    [Algebra k B] {d : ℕ} (h : HasGoodPresentation k B d) {g : B} (hg : g ≠ 0)
    {μ : (Localization.Away g)[X]} (hμ : μ.Monic)
    (hinj : Function.Injective (algebraMap B (LocalizationQuotient g μ))) :
    HasGoodPresentation k (LocalizationQuotient g μ) d := by
  obtain ⟨⟨ι, σ, hι, hσ, P, hP⟩, ⟨κ, hκ, x, hx, hκd⟩⟩ := h
  refine ⟨⟨Unit ⊕ (Unit ⊕ ι), Unit ⊕ (Unit ⊕ σ), inferInstance, inferInstance,
    (Algebra.Presentation.naive (v := fun _ : Unit ↦
      (MvPolynomial.uniqueAlgEquiv (Localization.Away g) Unit).symm μ)).comp
      ((Algebra.Presentation.localizationAway (Localization.Away g) g).comp P), ?_⟩,
    ⟨κ, hκ, algebraMap B _ ∘ x, ?_, hκd⟩⟩
  · simp [Nat.card_sum, hP]; ring
  · have : IsDomain (Localization.Away g) := Localization.Away.isDomain hg
    have := isIntegral_localizationQuotient g hμ
    have : Algebra.IsAlgebraic B (Localization.Away g) :=
      IsLocalization.isAlgebraic _ (Submonoid.powers g)
    have : Algebra.IsAlgebraic B (LocalizationQuotient g μ) :=
      Algebra.IsAlgebraic.trans_isIntegral B (Localization.Away g) _
    have : FaithfulSMul B (LocalizationQuotient g μ) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    exact hx.algebraMap_comp

variable {K : Type*} [Field K] [Algebra k K]

/-- If `B ⊆ K` has a good presentation and `e` is transcendental over `B`, then `B[e]` has one. -/
private theorem exists_hasGoodPresentation_of_transcendental (B : Subalgebra k K) {d : ℕ}
    (hB : HasGoodPresentation k B d) (e : K) (he : Transcendental B e) :
    ∃ (B' : Subalgebra k K) (d' : ℕ), B ≤ B' ∧ e ∈ B' ∧ HasGoodPresentation k B' d' := by
  have hinj : Function.Injective ((Polynomial.aeval e : B[X] →ₐ[B] K).restrictScalars k) :=
    transcendental_iff_injective.1 he
  refine ⟨_, d + 1, fun b hb ↦ ?_, ?_, hB.polynomial.range _ hinj⟩
  · exact ⟨Polynomial.C ⟨b, hb⟩, by simp⟩
  · exact ⟨X, by simp⟩

/-- A monic polynomial over the fraction field `F` of `B` comes from a monic polynomial over a
principal localization `B_g ⊆ F`. -/
private theorem exists_monic_map_eq_of_isFractionRing {B F : Type*} [CommRing B] [IsDomain B]
    [Field F] [Algebra B F] [IsFractionRing B F] {p : F[X]} (hp : p.Monic) :
    ∃ g : B, g ≠ 0 ∧ ∃ (ψ : Localization.Away g →ₐ[B] F) (μ : (Localization.Away g)[X]),
      Function.Injective ψ ∧ μ.Monic ∧ μ.map ψ.toRingHom = p := by
  obtain ⟨⟨g, hg⟩, hb⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors B) p.coeffs
  have hu : IsUnit (algebraMap B F g) := IsLocalization.map_units F ⟨g, hg⟩
  let ψ : Localization.Away g →ₐ[B] F :=
    { IsLocalization.Away.lift g hu with commutes' := IsLocalization.Away.lift_eq g hu }
  have hψ : Function.Injective ψ := (IsLocalization.lift_injective_iff _).mpr fun x y ↦
    (IsLocalization.injective (Localization.Away g) (Submonoid.powers_le.mpr hg)).eq_iff.trans
      (IsFractionRing.injective B F).eq_iff.symm
  have hlift : p ∈ lifts ψ.toRingHom := by
    refine (lifts_iff_coeff_lifts p).mpr fun n ↦ ?_
    by_cases hn : p.coeff n = 0
    · exact ⟨0, by rw [hn, map_zero]⟩
    obtain ⟨b, hb⟩ := hb _ (coeff_mem_coeffs hn)
    have hv := congrArg ψ (IsLocalization.Away.mul_invSelf (S := Localization.Away g) g)
    rw [map_mul, ψ.commutes, map_one] at hv
    have hb : algebraMap B F b = algebraMap B F g * p.coeff n := hb.trans (Algebra.smul_def _ _)
    refine ⟨algebraMap B _ b * IsLocalization.Away.invSelf g, (map_mul ψ _ _).trans ?_⟩
    rw [ψ.commutes, hb]
    linear_combination p.coeff n * hv
  obtain ⟨μ, hμ, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic hlift hp
  exact ⟨g, nonZeroDivisors.ne_zero hg, ψ, μ, hψ, hmonic, hμ⟩

/-- If `μ` generates the kernel of the evaluation `A[Y] → K` at `e`, then so it does for the
polynomial ring in one variable written as an `MvPolynomial` ring. -/
private theorem ker_aeval_unit_eq_span {A : Type*} [CommRing A] [Algebra A K] {e : K} {μ : A[X]}
    (h : RingHom.ker (eval₂RingHom (algebraMap A K) e) = Ideal.span {μ}) :
    RingHom.ker (MvPolynomial.aeval (R := A) fun _ : Unit ↦ e) =
      Ideal.span (Set.range fun _ : Unit ↦ (MvPolynomial.uniqueAlgEquiv A Unit).symm μ) := by
  let E := MvPolynomial.uniqueAlgEquiv A Unit
  have hE : MvPolynomial.aeval (R := A) (fun _ : Unit ↦ e) =
      (Polynomial.aeval e).comp E.toAlgHom :=
    MvPolynomial.algHom_ext fun _ ↦ by simp [E, MvPolynomial.uniqueAlgEquiv_apply]
  ext p
  rw [Set.range_const, Ideal.mem_span_singleton, map_dvd_iff_dvd_symm, ← Ideal.mem_span_singleton,
    ← h, hE]
  rfl

/-- If `B ⊆ K` has a good presentation and `e` is algebraic over `B`, then `B_g[e]` has one for some
nonzero `g ∈ B`. -/
private theorem exists_hasGoodPresentation_of_isAlgebraic (B : Subalgebra k K) {d : ℕ}
    (hB : HasGoodPresentation k B d) (e : K) (he : IsAlgebraic B e) :
    ∃ (B' : Subalgebra k K) (d' : ℕ), B ≤ B' ∧ e ∈ B' ∧ HasGoodPresentation k B' d' := by
  let F := FractionRing B
  let : Algebra F K := FractionRing.liftAlgebra B K
  have : IsScalarTower B F K := FractionRing.isScalarTower_liftAlgebra B K
  obtain ⟨g, hg, ψ, μ, hψ, hμ, hmap⟩ := exists_monic_map_eq_of_isFractionRing (B := B)
    (minpoly.monic ((IsFractionRing.isAlgebraic_iff B F K).mp he).isIntegral)
  let φ : Localization.Away g →ₐ[B] K := (IsScalarTower.toAlgHom B F K).comp ψ
  let : Algebra (Localization.Away g) K := φ.toRingHom.toAlgebra
  have : IsScalarTower B (Localization.Away g) K := .of_algebraMap_eq fun b ↦ (φ.commutes b).symm
  have : IsScalarTower k (Localization.Away g) K := .of_algebraMap_eq fun c ↦
    ((φ.restrictScalars k).commutes c).symm
  have hev (p : (Localization.Away g)[X]) :
      p.eval₂ (algebraMap _ K) e = aeval e (p.map ψ.toRingHom) := (eval₂_map _ _ _).symm
  have hker := ker_aeval_unit_eq_span (ker_eval₂RingHom_eq_span_of_monic (algebraMap _ K) e hμ
    (by rw [hev, hmap, minpoly.aeval]) fun p hp hlt h ↦ by
      have := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero F e
        ((Polynomial.map_ne_zero_iff hψ).2 hp) ((hev p).symm.trans h))
      rw [← hmap, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ] at this
      lia)
  let Ψ : LocalizationQuotient g μ →ₐ[Localization.Away g] K :=
    Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun _ ↦ e) fun _ h ↦ hker.ge h
  have hΨ (b : B) : Ψ (algebraMap B _ b) = b := (Ψ.restrictScalars B).commutes b
  exact ⟨(Ψ.restrictScalars k).range, d, fun b hb ↦ ⟨algebraMap B _ ⟨b, hb⟩, hΨ _⟩,
    ⟨Ideal.Quotient.mk _ (MvPolynomial.X ()), MvPolynomial.aeval_X _ _⟩,
    (hB.localizationQuotient hg hμ fun x y h ↦ Subtype.ext (by rw [← hΨ x, ← hΨ y, h])).range
      (Ψ.restrictScalars k) ((Ideal.injective_lift_iff fun _ h ↦ hker.ge h).2 hker)⟩

/-- A `k`-subalgebra `B ⊆ K` with a good presentation can be enlarged to one containing any
given `e ∈ K`. -/
private theorem exists_hasGoodPresentation_of_le (B : Subalgebra k K) {d : ℕ}
    (hB : HasGoodPresentation k B d) (e : K) :
    ∃ (B' : Subalgebra k K) (d' : ℕ), B ≤ B' ∧ e ∈ B' ∧ HasGoodPresentation k B' d' := by
  by_cases he : IsAlgebraic B e
  · exact exists_hasGoodPresentation_of_isAlgebraic B hB e he
  · exact exists_hasGoodPresentation_of_transcendental B hB e he

/-- Every finite subset of `K` lies in a `k`-subalgebra with a good presentation. -/
private theorem exists_hasGoodPresentation (s : Finset K) :
    ∃ (B : Subalgebra k K) (d : ℕ), (s : Set K) ⊆ B ∧ HasGoodPresentation k B d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨_, 0, by simp,
      hasGoodPresentation_self.range (Algebra.ofId k K) (algebraMap k K).injective⟩
  | insert e s _ ih =>
    obtain ⟨B, d, hsB, hB⟩ := ih
    obtain ⟨B', d', hBB', heB', hB'⟩ := exists_hasGoodPresentation_of_le B hB e
    refine ⟨B', d', ?_, hB'⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨heB', hsB.trans hBB'⟩

/-- A `k`-subalgebra of `K` with a good presentation is a global complete intersection over
`k`: its dimension is the size of its transcendence basis by Lemma 00P0. -/
private theorem HasGoodPresentation.isGlobalCompleteIntersectionOver {A : Subalgebra k K} {d : ℕ}
    (h : HasGoodPresentation k A d) : IsGlobalCompleteIntersectionOver k A := by
  obtain ⟨⟨ι, σ, hι, hσ, P, hP⟩, ⟨κ, hκ, x, hx, hκd⟩⟩ := h
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite κ
  let P' := P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm
  right
  refine ⟨Fintype.card ι, Fintype.card σ, MvPolynomial.aeval P'.val, P'.relation,
    P'.aeval_val_surjective, ?_, ?_⟩
  · exact (P'.span_range_relation_eq_ker.trans P'.ker_eq_ker_aeval_val).symm
  · have : Algebra.FinitePresentation k A := P.finitePresentation_of_isFinite
    have hdim := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{_, _, _, 0} k A
      (FractionRing A)).1
    have : Algebra.IsAlgebraic A (FractionRing A) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors A)
    have hx' : IsTranscendenceBasis k (algebraMap A (FractionRing A) ∘ x) := hx.algebraMap_comp
    have htr := hx'.lift_cardinalMk_eq_trdeg
    have hκ' : Fintype.card κ = d := by rw [← hκd, Nat.card_eq_fintype_card]
    have : Cardinal.toENat (Algebra.trdeg k (FractionRing A)) = d := by
      have := congrArg Cardinal.toENat htr
      simpa [hκ'] using this.symm
    rw [hdim, this]
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hP
    rw [hP]
    norm_cast
    lia

/-- Every finite subset of a field extension `K/k` lies in a `k`-subalgebra of `K` which is a
global complete intersection over `k`. -/
theorem Subalgebra.exists_finset_subset_isGlobalCompleteIntersectionOver (s : Finset K) :
    ∃ A : Subalgebra k K, (s : Set K) ⊆ A ∧ IsGlobalCompleteIntersectionOver k A := by
  obtain ⟨A, d, hsA, hA⟩ := exists_hasGoodPresentation (k := k) s
  exact ⟨A, hsA, hA.isGlobalCompleteIntersectionOver⟩

end
