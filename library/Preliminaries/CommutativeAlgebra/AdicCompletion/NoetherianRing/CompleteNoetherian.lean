/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/NoetherianRing/CompleteNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The completion of a ring along an ideal with Noetherian quotient

## Main results

* `isNoetherianRing_of_isAdicComplete_of_fg`: a ring that is complete along a finitely generated
  ideal `J` with `S ⧸ J` Noetherian is Noetherian.
* `isNoetherianRing_of_isAdicComplete_maximalIdeal`: a complete local ring with finitely generated
  maximal ideal is Noetherian.
* `isNoetherianRing_and_isAdicComplete_adicCompletion`: if `R ⧸ I` is Noetherian and `I` is finitely
  generated, then the completion `R^∧` is Noetherian, and complete along `I R^∧`.
* `AdicCompletion.isNoetherianRing`: the completion of a Noetherian ring along an ideal is
  Noetherian.

## References

* [Stacks Project, Tag 0316](https://stacks.math.columbia.edu/tag/0316)
* [Stacks Project, Tag 032B](https://stacks.math.columbia.edu/tag/032B)
* [Stacks Project, Tag 05GH](https://stacks.math.columbia.edu/tag/05GH)
-/

@[expose] public section

open AdicCompletion

open MvPolynomial in
/-- The value of a form of degree `n` with coefficients in `J` at a tuple in `J` lies in
`Jⁿ⁺¹`. -/
private lemma eval_mem_pow_succ {S σ : Type*} [CommRing S] {J : Ideal S} {a : σ → S}
    (ha : ∀ i, a i ∈ J) {n : ℕ} {F : MvPolynomial σ S} (hF : F.IsHomogeneous n)
    (hJ : ∀ m, F.coeff m ∈ J) : eval a F ∈ J ^ (n + 1) := by
  rw [eval_eq, pow_succ']
  refine Ideal.sum_mem _ fun m hm ↦ Ideal.mul_mem_mul (hJ m) ?_
  have hdeg : ∑ i ∈ m.support, m i = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (mem_support_iff.1 hm)
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ ↦ Ideal.pow_mem_pow (ha i) _

open MvPolynomial in
/-- Let `G i` be finitely many forms of degree `d i`. A form of degree `n` in the ideal they
generate is a combination of the `G i` with coefficients forms of degree `n - d i`, which are zero
for `d i > n`. -/
private lemma exists_isHomogeneous_sum_mul_eq {R σ ι : Type*} [CommRing R] [Fintype ι]
    {G : ι → MvPolynomial σ R} {d : ι → ℕ} (hG : ∀ i, (G i).IsHomogeneous (d i)) {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsHomogeneous n) (hFG : F ∈ Ideal.span (Set.range G)) :
    ∃ c : ι → MvPolynomial σ R,
      (∀ i, (c i).IsHomogeneous (n - d i) ∧ (n < d i → c i = 0)) ∧ ∑ i, c i * G i = F := by
  classical
  let _ := gradedAlgebra (σ := σ) (R := R)
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1 hFG
  let 𝒜 := homogeneousSubmodule σ R
  refine ⟨fun i ↦ if d i ≤ n then (DirectSum.decompose 𝒜 (c i) (n - d i) : MvPolynomial σ R) else 0,
    fun i ↦ ⟨?_, fun h ↦ ite_eq_right h.not_ge⟩, ?_⟩
  · dsimp only
    split_ifs
    exacts [(DirectSum.decompose 𝒜 (c i) (n - d i)).2, isHomogeneous_zero _ _ _]
  · rw [← DirectSum.decompose_of_mem_same (homogeneousSubmodule σ R) hF, ← hc,
      DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, DirectSum.coe_decompose_mul_of_right_mem _ _ (hG i), ite_mul, zero_mul]

open MvPolynomial in
/-- A form over `S ⧸ J` lifts to a form over `S`. -/
private lemma exists_isHomogeneous_map_eq {S σ : Type*} [CommRing S] {J : Ideal S} {n : ℕ}
    {G : MvPolynomial σ (S ⧸ J)} (hG : G.IsHomogeneous n) :
    ∃ F : MvPolynomial σ S,
      F.IsHomogeneous n ∧ map (Ideal.Quotient.mk J) F = G ∧ (G = 0 → F = 0) := by
  by_cases h0 : G = 0
  · exact ⟨0, isHomogeneous_zero _ _ _, by simp [h0], fun _ ↦ rfl⟩
  obtain ⟨F, rfl⟩ := map_surjective _ Ideal.Quotient.mk_surjective G
  refine ⟨homogeneousComponent n F, homogeneousComponent_isHomogeneous _ _, ?_, fun h ↦ absurd h h0⟩
  rw [← homogeneousComponent_of_mem hG |>.trans (ite_eq_left rfl)]
  ext m
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

open MvPolynomial in
/-- Let the form `E` of degree `n` be equal to `∑ Cᵢ Fᵢ` modulo `J`, for forms `Fᵢ` of degree `dᵢ`
and `Cᵢ` of degree `n - dᵢ`, and let `yᵢ ≡ Fᵢ(a)` modulo `J ^ (dᵢ + 1)`. Then `E(a)` is a
combination of the `yᵢ` modulo `Jⁿ⁺¹`. -/
private lemma eval_mem_sup_of_map_eq_sum {S σ ι : Type*} [CommRing S] [Fintype ι] {a : σ → S}
    {J : Ideal S} (ha : ∀ i, a i ∈ J) {n : ℕ} {E : MvPolynomial σ S} (hE : E.IsHomogeneous n)
    {F C : ι → MvPolynomial σ S} {d : ι → ℕ} (hF : ∀ i, (F i).IsHomogeneous (d i))
    (hC : ∀ i, (C i).IsHomogeneous (n - d i)) (hC0 : ∀ i, n < d i → C i = 0)
    (hEC : map (Ideal.Quotient.mk J) E = ∑ i, map (Ideal.Quotient.mk J) (C i * F i)) {y : ι → S}
    (hy : ∀ i, y i - eval a (F i) ∈ J ^ (d i + 1)) {D : ℕ} (hD : ∀ i, d i ≤ D) :
    eval a E ∈ J ^ (n - D) * Ideal.span (Set.range y) ⊔ J ^ (n + 1) := by
  have hCn (i) : (C i * F i).IsHomogeneous n := by
    rcases lt_or_ge n (d i) with h | h
    · rw [hC0 i h, zero_mul]; exact isHomogeneous_zero _ _ _
    · exact Nat.sub_add_cancel h ▸ (hC i).mul (hF i)
  have hCJ (i) : eval a (C i) ∈ J ^ (n - d i) :=
    Ideal.pow_right_mono (Ideal.span_le.2 (Set.range_subset_iff.2 ha)) _
      ((Ideal.mem_span_pow_iff_exists_isHomogeneous a _).2 ⟨C i, hC i, rfl⟩)
  have hE' : eval a (E - ∑ i, C i * F i) ∈ J ^ (n + 1) := by
    refine eval_mem_pow_succ ha (hE.sub (.sum _ _ _ fun i _ ↦ hCn i)) fun m ↦ ?_
    simp [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, map_sum, hEC, sub_self]
  have hx : eval a E = ∑ i, eval a (C i) * y i +
      (eval a (E - ∑ i, C i * F i) - ∑ i, eval a (C i) * (y i - eval a (F i))) := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hx]
  refine Submodule.add_mem_sup (Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_mul
    (Ideal.pow_le_pow_right (Nat.sub_le_sub_left (hD i) n) (hCJ i)) (Ideal.subset_span ⟨i, rfl⟩))
    (Ideal.sub_mem _ hE' (Ideal.sum_mem _ fun i _ ↦ ?_))
  rcases lt_or_ge n (d i) with h | h
  · rw [hC0 i h, _root_.map_zero, zero_mul]; exact zero_mem _
  · have := Ideal.mul_mem_mul (hCJ i) (hy i)
    rwa [← pow_add, ← add_assoc, Nat.sub_add_cancel h] at this

open MvPolynomial in
/-- Let `J` be finitely generated with `S ⧸ J` Noetherian, and `K` an ideal. Then there are a
finitely generated ideal `K' ⊆ K` and `D` such that `K ∩ Jⁿ ⊆ Jⁿ⁻ᴰ K' + Jⁿ⁺¹` for all `n`: the
leading forms of the elements of `K` generate an ideal of the polynomial ring over `S ⧸ J`. -/
private lemma exists_fg_le_forall_inf_pow_le {S : Type*} [CommRing S] {J : Ideal S} (hJ : J.FG)
    [IsNoetherianRing (S ⧸ J)] (K : Ideal S) :
    ∃ K' ≤ K, K'.FG ∧ ∃ D, ∀ n, K ⊓ J ^ n ≤ J ^ (n - D) * K' ⊔ J ^ (n + 1) := by
  obtain ⟨t, a, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hJ
  set J := Ideal.span (Set.range a)
  have ha (i) : a i ∈ J := Ideal.subset_span ⟨i, rfl⟩
  let π := map (σ := Fin t) (Ideal.Quotient.mk J)
  let H : Set (MvPolynomial (Fin t) (S ⧸ J)) := {G | ∃ n F, F.IsHomogeneous n ∧ π F = G ∧
    ∃ y ∈ K, y - eval a F ∈ J ^ (n + 1)}
  obtain ⟨T, hTH, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset H).1
    (IsNoetherian.noetherian (Ideal.span H))
  choose d F hF hFG y hyK hy using fun G : T ↦ hTH G.2
  refine ⟨Ideal.span (Set.range y), Ideal.span_le.2 (Set.range_subset_iff.2 hyK),
    Submodule.fg_span (Set.finite_range y), Finset.univ.sup d, fun n x hx ↦ ?_⟩
  obtain ⟨E, hE, rfl⟩ := (Ideal.mem_span_pow_iff_exists_isHomogeneous a x).1 hx.2
  have hEH : π E ∈ Ideal.span (Set.range fun G : T ↦ G.1) := by
    have h : π E ∈ Submodule.span _ (T : Set _) :=
      hT ▸ Submodule.subset_span (show π E ∈ H from ⟨n, E, hE, rfl, _, hx.1, by simp⟩)
    simpa [Ideal.span] using h
  obtain ⟨c, hc, hcE⟩ := exists_isHomogeneous_sum_mul_eq
    (fun G ↦ hFG G ▸ (hF G).map _) (hE.map _) hEH
  choose C hC hCc hC0 using fun i ↦ exists_isHomogeneous_map_eq (hc i).1
  refine eval_mem_sup_of_map_eq_sum ha hE hF hC (fun i h ↦ hC0 i ((hc i).2 h)) ?_ hy
    fun i ↦ Finset.le_sup (Finset.mem_univ i)
  exact hcE.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [← hCc i, ← hFG i, map_mul])

private lemma le_sup_pow_of_forall_inf_pow_le {S : Type*} [CommRing S] {J K K' : Ideal S}
    (hK : K' ≤ K) {D : ℕ} (h : ∀ n, K ⊓ J ^ n ≤ J ^ (n - D) * K' ⊔ J ^ (n + 1)) (n : ℕ) :
    K ≤ K' ⊔ J ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (ih hx)
    have hzK : z ∈ K := (Submodule.add_mem_iff_right K (hK hy)).1 hx
    exact add_mem (Ideal.mem_sup_left hy)
      (sup_le_sup (Ideal.mul_le_right (I := J ^ (n - D))) le_rfl (h n ⟨hzK, hz⟩))

private lemma exists_sub_sum_mul_mem {S : Type*} [CommRing S] {J K : Ideal S} {P : Finset S}
    (hK : Ideal.span P ≤ K) {D n : ℕ} {z : S} (hz : z ∈ K)
    (h : z ∈ J ^ (n + D - D) * Ideal.span P ⊔ J ^ (n + D + 1)) :
    ∃ g : S → S, (∀ p ∈ P, g p ∈ J ^ n) ∧ z - ∑ p ∈ P, p * g p ∈ K ⊓ J ^ (n + 1 + D) := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
  rw [Nat.add_sub_cancel, mul_comm] at hu
  have huK : u ∈ K := hK (Ideal.mul_le_left hu)
  obtain ⟨g, hg, hgu⟩ := mem_span_smul_decomp P _ _ hu
  refine ⟨g, hg, ?_⟩
  rw [show ∑ p ∈ P, p * g p = u from hgu.symm, add_sub_cancel_left, add_right_comm]
  exact ⟨(Submodule.add_mem_iff_right K huK).1 hz, hv⟩

private lemma eq_rec_sub_add_sum {S : Type*} [CommRing S] (P : Finset S) (g : ℕ → S → S → S) (x : S)
    {rem : ℕ → S} (h0 : rem 0 = x) (h : ∀ n, rem (n + 1) = rem n - ∑ p ∈ P, p * g n (rem n) p)
    (n : ℕ) : x = rem n + ∑ p ∈ P, p * ∑ t ∈ Finset.range n, g t (rem t) p := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    simp only [Finset.sum_range_succ, mul_add, Finset.sum_add_distrib, h]
    linear_combination ih

/-- Let `S` be `J`-adically complete and let `K' ⊆ K` be ideals with `K'` finitely generated. If
`K ∩ Jⁿ ⊆ Jⁿ⁻ᴰ K' + Jⁿ⁺¹` for all `n`, then `K ⊆ K'`. -/
private lemma le_of_forall_inf_pow_le {S : Type*} [CommRing S] {J : Ideal S} [IsAdicComplete J S]
    {K K' : Ideal S} (hK : K' ≤ K) (hfg : K'.FG) {D : ℕ}
    (h : ∀ n, K ⊓ J ^ n ≤ J ^ (n - D) * K' ⊔ J ^ (n + 1)) : K ≤ K' := by
  obtain ⟨P, rfl⟩ := hfg
  intro x hx
  obtain ⟨y, hy, x, hxJ, rfl⟩ := Submodule.mem_sup.1 (le_sup_pow_of_forall_inf_pow_le hK h D hx)
  refine add_mem hy ?_
  choose! g hgJ hgK using fun (n : ℕ) (z : S) (hz : z ∈ K ⊓ J ^ (n + D)) ↦
    exists_sub_sum_mul_mem hK hz.1 (h _ hz)
  let rem : ℕ → S := Nat.rec x fun n z ↦ z - ∑ p ∈ P, p * g n z p
  have hrem (n : ℕ) : rem n ∈ K ⊓ J ^ (n + D) := by
    induction n with
    | zero => exact ⟨(Submodule.add_mem_iff_right K (hK hy)).1 hx, by rwa [zero_add]⟩
    | succ n ih => exact hgK n _ ih
  choose! w hw using fun (p : S) (hp : p ∈ P) ↦ exists_sum_range_smodEq (J := J)
    (fun t ↦ g t (rem t) p) fun t ↦ by simpa using hgJ t _ (hrem t) p hp
  have hxw : x - ∑ p ∈ P, p * w p = 0 := by
    refine IsHausdorff.haus (I := J) inferInstance _ fun n ↦ SModEq.zero.2 ?_
    rw [eq_rec_sub_add_sum P g x (rem := rem) rfl (fun _ ↦ rfl) n, add_sub_assoc,
      ← Finset.sum_sub_distrib]
    simp only [← mul_sub, smul_eq_mul, Ideal.mul_top]
    refine add_mem (Ideal.pow_le_pow_right (Nat.le_add_right n D) (hrem n).2)
      (Ideal.sum_mem _ fun p hp ↦ Ideal.mul_mem_left _ _ ?_)
    simpa using SModEq.sub_mem.1 (hw p hp n)
  rw [sub_eq_zero.1 hxw]
  exact Ideal.sum_mem _ fun p hp ↦ Ideal.mul_mem_right _ _ (Ideal.subset_span hp)

/-- A ring that is complete along a finitely generated ideal `J` with `S ⧸ J` Noetherian is
Noetherian. -/
@[ega "0 7.2.6" "special case", ega "0 7.2.8" "sufficiency", ega "I 10.6.4" "special case"]
lemma isNoetherianRing_of_isAdicComplete_of_fg
    (S : Type*) [CommRing S] (J : Ideal S)
    (hJ : J.FG) (hcomp : IsAdicComplete J S) (hquot : IsNoetherianRing (S ⧸ J)) :
    IsNoetherianRing S := by
  refine (isNoetherianRing_iff_ideal_fg S).2 fun K ↦ ?_
  obtain ⟨K', hK, hfg, D, h⟩ := exists_fg_le_forall_inf_pow_le hJ K
  exact le_antisymm (le_of_forall_inf_pow_le hK hfg h) hK ▸ hfg

/-- A local ring `R` that is complete for its maximal-ideal-adic topology and whose maximal
ideal is finitely generated is Noetherian. -/
@[stacks 032B, ega "0 7.2.6" "special case", ega "I 10.6.4" "special case"]
theorem isNoetherianRing_of_isAdicComplete_maximalIdeal
    (R : Type*) [CommRing R] [IsLocalRing R]
    (hcomplete : IsAdicComplete (IsLocalRing.maximalIdeal R) R)
    (hfg : (IsLocalRing.maximalIdeal R).FG) :
    IsNoetherianRing R :=
  isNoetherianRing_of_isAdicComplete_of_fg R _ hfg hcomplete
    (inferInstanceAs (IsNoetherianRing (IsLocalRing.ResidueField R)))

/-- If `R ⧸ I` is Noetherian and `I` is finitely generated, then `R^∧ ⧸ I R^∧` is Noetherian. -/
lemma isNoetherianRing_adicCompletion_quotient_map
    (R : Type*) [CommRing R] (I : Ideal R)
    (h1 : IsNoetherianRing (R ⧸ I)) (h2 : I.FG) :
    IsNoetherianRing ((AdicCompletion I R) ⧸ (I.map (algebraMap R (AdicCompletion I R)))) := by
  rw [← AdicCompletion.ker_evalOneₐ_eq_map I h2]
  exact isNoetherianRing_of_ringEquiv (R ⧸ I)
    (RingHom.quotientKerEquivOfSurjective
      (f := (evalOneₐ I).toRingHom) (evalOneₐ_surjective I)).symm

/-- Let `I` be an ideal of a commutative ring `R` with `R / I` Noetherian and `I` finitely
generated.  Then the `I`-adic completion `R^∧ = AdicCompletion I R` is a Noetherian ring, and
it is complete with respect to `I R^∧ = I.map (algebraMap R (AdicCompletion I R))`. -/
@[stacks 05GH,
  ega "0 7.3.1" "more general",
  ega "0 7.6.11" "more general",
  ega "0 7.6.18" "partial",
  ega "I 10.6.4" "special case",
  ega "I 10.8.6" "special case",
  ega "IV 8.11.4" "partial", sga "3 VIIB 5.5.2" "Noetherianity of Â", sga "3 X 4.0" "partial"]
theorem isNoetherianRing_and_isAdicComplete_adicCompletion
    (R : Type*) [CommRing R] (I : Ideal R)
    (h1 : IsNoetherianRing (R ⧸ I)) (h2 : I.FG) :
    IsNoetherianRing (AdicCompletion I R) ∧
    IsAdicComplete (I.map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) := by
  set S := AdicCompletion I R
  set J := I.map (algebraMap R (AdicCompletion I R)) with hJdef
  have hcomp : IsAdicComplete J (AdicCompletion I R) := by
    rw [hJdef, IsAdicComplete.map_algebraMap_iff]
    exact AdicCompletion.isAdicComplete h2
  refine ⟨?_, hcomp⟩
  -- Conjunct (1): Noetherianness via the abstract kernel lemma.
  refine isNoetherianRing_of_isAdicComplete_of_fg S J ?_ hcomp ?_
  · -- `J = I.map ι` is finitely generated because `I` is.
    exact Ideal.FG.map h2 _
  · -- `S / J ≅ R / I` is Noetherian.
    exact isNoetherianRing_adicCompletion_quotient_map R I h1 h2

/-- The completion of a Noetherian ring along an ideal is Noetherian. -/
@[stacks 0316]
instance AdicCompletion.isNoetherianRing {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) :=
  (isNoetherianRing_and_isAdicComplete_adicCompletion R I inferInstance
    (Ideal.fg_of_isNoetherianRing I)).1
