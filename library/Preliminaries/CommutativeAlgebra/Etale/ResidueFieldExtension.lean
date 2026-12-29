/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/ResidueFieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Residue fields of étale and unramified algebras

## Main results

* `Algebra.exists_etale_liesOver_residueFieldRingEquiv`: a finite separable extension of the residue
  field of `R` at a prime is the residue field of an étale `R`-algebra at a prime over it.
* `Algebra.IsEtaleAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField`: if `R → S` is étale
  at a prime `q` over `p`, then `p S_q` is the maximal ideal and the extension of residue fields is
  finite separable.

## References

* [Stacks Project, Tag 00U4](https://stacks.math.columbia.edu/tag/00U4)
* [Stacks Project, Tag 00UD](https://stacks.math.columbia.edu/tag/00UD)
* [Stacks Project, Tag 00UE](https://stacks.math.columbia.edu/tag/00UE)
* [Stacks Project, Tag 00UW](https://stacks.math.columbia.edu/tag/00UW)
-/

@[expose] public section

universe u v

namespace DCAG.Etale.ResidueFieldRealization

open Polynomial

/-- The derivative companion of `Polynomial.scaleRoots_eval_mul`: rescaling the root of
`p.scaleRoots c` back by `c` rescales the derivative by `c ^ (p.natDegree - 1)`. -/
public lemma scaleRoots_aeval_derivative_mul {K : Type*} [CommRing K] {L : Type*} [CommRing L]
    [Algebra K L] (p : K[X]) (c : K) (x : L) :
    aeval (algebraMap K L c * x) (derivative (p.scaleRoots c)) =
      algebraMap K L (c ^ (p.natDegree - 1)) * aeval x (derivative p) := by
  have hs : (p.scaleRoots c).natDegree = p.natDegree := natDegree_scaleRoots p c
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · simp [derivative_of_natDegree_zero hn, derivative_of_natDegree_zero (hs.trans hn)]
  · set n := p.natDegree with hnd
    have hd : ∀ q : K[X], q.natDegree = n → (derivative q).natDegree < n := fun q hq =>
      hq ▸ natDegree_derivative_lt (by omega)
    have hd1 := hd _ hs
    have hd2 := hd p rfl
    rw [aeval_eq_sum_range' hd1, aeval_eq_sum_range' hd2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [coeff_derivative, coeff_derivative, coeff_scaleRoots, Algebra.smul_def, Algebra.smul_def,
      mul_pow, ← map_pow]
    simp only [← mul_assoc, ← map_mul]
    congr 2
    have h : p.natDegree - (i + 1) + i = n - 1 := by omega
    rw [← h]
    ring

/-- Clearing denominators in a monic polynomial over a fraction field: for `q` monic over
`K = Frac A` there is a unit `c` of `K` such that all the coefficients of `q.scaleRoots c`,
namely `c ^ (q.natDegree - i) * q.coeff i`, come from `A`. -/
public lemma exists_isUnit_and_scaleRoots_mem_lifts {A K : Type*} [CommRing A] [Field K]
    [Algebra A K] [IsFractionRing A K] {q : K[X]} (hq : q.Monic) :
    ∃ c : K, IsUnit c ∧ q.scaleRoots c ∈ Polynomial.lifts (algebraMap A K) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (S := K) (nonZeroDivisors A)
    (Finset.range q.natDegree) (fun i => q.coeff i)
  refine ⟨algebraMap A K b, IsLocalization.map_units K b, ?_⟩
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro i
  change _ ∈ (algebraMap A K).range
  rw [coeff_scaleRoots]
  rcases lt_trichotomy i q.natDegree with hi | hi | hi
  · obtain ⟨a, ha⟩ := hb i (Finset.mem_range.mpr hi)
    obtain ⟨m, hm⟩ : ∃ m, q.natDegree - i = m + 1 := ⟨q.natDegree - i - 1, by omega⟩
    have key : q.coeff i * algebraMap A K b ^ (q.natDegree - i)
        = algebraMap A K b ^ m * algebraMap A K a := by
      rw [ha, Algebra.smul_def, hm]; ring
    have hb' : algebraMap A K b ∈ (algebraMap A K).range := ⟨b, rfl⟩
    have ha' : algebraMap A K a ∈ (algebraMap A K).range := ⟨a, rfl⟩
    rw [key]
    exact mul_mem (pow_mem hb' _) ha'
  · subst hi
    simp only [Nat.sub_self, pow_zero, mul_one]
    rw [show q.coeff q.natDegree = 1 from hq]
    exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    exact zero_mem _

/-- The polynomial data the source extracts from a finite separable extension `L/κ(p)`: a monic
`f ∈ R[X]` and a primitive element `β` of `L` over `κ(p)` which is a root of `f` at which the
derivative of `f` is invertible. -/
public lemma exists_monic_aeval_eq_zero_and_adjoin_eq_top {R : Type u} [CommRing R] (p : Ideal R)
    [p.IsPrime] (L : Type v) [Field L] [Algebra p.ResidueField L]
    [Module.Finite p.ResidueField L] [Algebra.IsSeparable p.ResidueField L] [Algebra R L]
    [IsScalarTower R p.ResidueField L] :
    ∃ (f : R[X]) (β : L), f.Monic ∧ aeval β f = 0 ∧ IsUnit (aeval β (derivative f)) ∧
      IntermediateField.adjoin p.ResidueField {β} = ⊤ := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element p.ResidueField L
  have hmon : (minpoly p.ResidueField α).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral α)
  obtain ⟨c, hc, hlifts⟩ := exists_isUnit_and_scaleRoots_mem_lifts
    (A := R ⧸ p) (K := p.ResidueField) hmon
  have hlifts' : (minpoly p.ResidueField α).scaleRoots c ∈
      Polynomial.lifts (algebraMap R p.ResidueField) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hlifts ⊢
    intro i
    obtain ⟨a, ha⟩ := hlifts i
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨r, by rw [← ha, Ideal.algebraMap_quotient_residueField_mk]⟩
  obtain ⟨f, hfmap, -, hfmonic⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlifts' ((monic_scaleRoots_iff c).mpr hmon)
  refine ⟨f, algebraMap p.ResidueField L c * α, hfmonic, ?_, ?_, ?_⟩
  · rw [← Polynomial.aeval_map_algebraMap p.ResidueField, hfmap]
    exact scaleRoots_aeval_eq_zero (minpoly.aeval p.ResidueField α)
  · rw [← Polynomial.aeval_map_algebraMap p.ResidueField, ← Polynomial.derivative_map, hfmap,
      scaleRoots_aeval_derivative_mul]
    refine IsUnit.mul ((hc.pow _).map (algebraMap p.ResidueField L)) ?_
    obtain ⟨u, v, huv⟩ : IsCoprime (minpoly p.ResidueField α)
        (derivative (minpoly p.ResidueField α)) := Algebra.IsSeparable.isSeparable _ α
    have h1 := congrArg (Polynomial.aeval (R := p.ResidueField) α) huv
    simp only [map_add, map_mul, map_one, minpoly.aeval, mul_zero, zero_add] at h1
    exact isUnit_iff_exists_inv.mpr ⟨aeval α v, by rw [mul_comm]; exact h1⟩
  · refine top_le_iff.mp ?_
    rw [← hα, IntermediateField.adjoin_simple_le_iff]
    have hmem : algebraMap p.ResidueField L c⁻¹ * (algebraMap p.ResidueField L c * α) ∈
        IntermediateField.adjoin p.ResidueField {algebraMap p.ResidueField L c * α} :=
      mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self _ _)
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc.ne_zero, map_one, one_mul] at hmem

/-- **Stacks 00UD.** Let `R` be a ring, `p` a prime of `R` and `L/κ(p)` a finite separable field
extension. Then there are an étale ring map `R → R'` and a prime `p'` of `R'` lying over `p`
together with an isomorphism `κ(p') ≃ L` of extensions of `κ(p)`, i.e. one carrying the canonical
map `κ(p) → κ(p')` induced by `R → R'` to the structure map `κ(p) → L`. -/
@[stacks 00UD "The isomorphism of extensions `κ(p')/κ(p) ≅ κ(p) ⊂ L` is pinned as a ring
isomorphism `e : κ(p') ≃+* L` with `e ∘ Ideal.ResidueField.map p p' (algebraMap R R') = algebraMap
κ(p) L`. Only `Algebra.Etale R R'` is asserted, as in the source's statement; that `R'` may be
taken standard étale is Proposition 00UE.", sga "2 XIV 3.4" "affine case"]
public theorem _root_.Algebra.exists_etale_liesOver_residueFieldRingEquiv {R : Type u} [CommRing R]
    (p : Ideal R)
    [p.IsPrime] (L : Type v) [Field L] [Algebra p.ResidueField L]
    [Module.Finite p.ResidueField L] [Algebra.IsSeparable p.ResidueField L] :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra R R') (_ : Algebra.Etale R R')
      (p' : Ideal R') (_ : p'.IsPrime) (_ : p'.LiesOver p) (e : p'.ResidueField ≃+* L),
      (e : p'.ResidueField →+* L).comp
        (Ideal.ResidueField.map p p' (algebraMap R R') (p'.over_def p)) =
          algebraMap p.ResidueField L := by
  let _ : Algebra R L :=
    ((algebraMap p.ResidueField L).comp (algebraMap R p.ResidueField)).toAlgebra
  have : IsScalarTower R p.ResidueField L := .of_algebraMap_eq' rfl
  obtain ⟨f, β, hfmon, hf0, hfu, hβ⟩ := exists_monic_aeval_eq_zero_and_adjoin_eq_top p L
  let P : StandardEtalePair R := ⟨f, hfmon, derivative f, ⟨1, 0, 1, by ring⟩⟩
  have hmap : P.HasMap β := ⟨hf0, hfu⟩
  let ψ : P.Ring →+* L := (P.lift β hmap : P.Ring →ₐ[R] L).toRingHom
  have hψalg : ∀ r : R, ψ (algebraMap R P.Ring r) = algebraMap R L r := (P.lift β hmap).commutes
  set p' : Ideal P.Ring := RingHom.ker ψ with hp'def
  have hp'prime : p'.IsPrime := RingHom.ker_isPrime ψ
  have hkerRL : RingHom.ker (algebraMap R L) = p := by
    ext x
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply R p.ResidueField L,
      map_eq_zero_iff _ (algebraMap p.ResidueField L).injective,
      Ideal.algebraMap_residueField_eq_zero]
  have hlo : p'.LiesOver p := ⟨by
    rw [Ideal.under_def, hp'def, RingHom.comap_ker, ← hkerRL]
    congr 1
    exact (RingHom.ext hψalg).symm⟩
  let e0 : p'.ResidueField →+* L := IsFractionRing.lift (RingHom.kerLift_injective ψ)
  have he0 : ∀ y : P.Ring, e0 (algebraMap P.Ring p'.ResidueField y) = ψ y := by
    intro y
    rw [← Ideal.algebraMap_quotient_residueField_mk p' y]
    exact (IsFractionRing.lift_algebraMap _ _).trans (RingHom.kerLift_mk ψ y)
  have heq : e0.comp (Ideal.ResidueField.map p p' (algebraMap R P.Ring) (p'.over_def p)) =
      algebraMap p.ResidueField L := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ p)) ?_
    ext r
    simp only [RingHom.comp_apply, Ideal.algebraMap_quotient_residueField_mk,
      Ideal.ResidueField.map_algebraMap, he0, hψalg]
    rw [IsScalarTower.algebraMap_apply R p.ResidueField L]
  have hsurj : Function.Surjective e0 := by
    have hmem : ∀ x : p.ResidueField, algebraMap p.ResidueField L x ∈ e0.fieldRange := fun x =>
      ⟨_, by rw [← RingHom.comp_apply, heq]⟩
    have hle : (⊤ : IntermediateField p.ResidueField L) ≤
        (e0.fieldRange).toIntermediateField hmem := by
      rw [← hβ, IntermediateField.adjoin_simple_le_iff]
      exact ⟨algebraMap P.Ring p'.ResidueField P.X, (he0 _).trans (P.lift_X β hmap)⟩
    exact fun y => RingHom.mem_fieldRange.mp (hle IntermediateField.mem_top)
  exact ⟨P.Ring, inferInstance, inferInstance, inferInstance, p', hp'prime, hlo,
    RingEquiv.ofBijective e0 ⟨e0.injective, hsurj⟩, heq⟩

/-- A root, in a field extension `M` of `L`, of a monic polynomial over `L` which splits over `L`
lies in the image of `L`. -/
public lemma mem_range_of_eval_map_eq_zero {L M : Type*} [Field L] [Field M]
    (χ : L →+* M) {h : Polynomial L} (hm : h.Monic) (hs : h.Splits) {z : M}
    (hz : (h.map χ).eval z = 0) : z ∈ Set.range χ := by
  rw [hs.eq_prod_roots_of_monic hm] at hz
  simp only [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hz
  obtain ⟨b, -, hb0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
  exact ⟨b, by linear_combination -hb0⟩

/-- **Every element becomes purely inseparable over a splitting field of its separable part.** Let
`E/F` be algebraic, let `L/F` be an extension in which the minimal polynomial over `F` of every
separable element of `E` splits, and let `ψ : E → M` and `χ : L → M` be maps into a field `M` which
agree on `F`. Then for every `x : E` some `e ^ n`-th power of `ψ x` lies in the image of `L`,
where `e` is the exponential characteristic of `F`.

This is the mechanism of the first étale extension in the source's proof of Stacks 00UL: an element
of `E` is an `e`-power root of a separable element, and that separable element is a root of a
polynomial which splits in `L`, hence lies in the image of `L`. -/
public lemma exists_pow_mem_range_of_splits {F E L M : Type*} [Field F] [Field E] [Field L]
    [Field M] [Algebra F E] [Algebra F L] [Algebra.IsAlgebraic F E] (e : ℕ) [ExpChar F e]
    (ψ : E →+* M) (χ : L →+* M) (hχ : χ.comp (algebraMap F L) = ψ.comp (algebraMap F E))
    (hL : ∀ z : E, IsSeparable F z → ((minpoly F z).map (algebraMap F L)).Splits) (x : E) :
    ∃ n : ℕ, ψ x ^ e ^ n ∈ Set.range χ := by
  have : ExpChar ↥(separableClosure F E) e :=
    expChar_of_injective_ringHom (algebraMap F ↥(separableClosure F E)).injective e
  obtain ⟨n, β, hβ⟩ := (isPurelyInseparable_iff_pow_mem ↥(separableClosure F E) e).mp
    (separableClosure.isPurelyInseparable F E) x
  refine ⟨n, ?_⟩
  have hmonic : ((minpoly F (β : E)).map (algebraMap F L)).Monic :=
    (minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _
  have hroot : (((minpoly F (β : E)).map (algebraMap F L)).map χ).eval (ψ β) = 0 := by
    rw [Polynomial.map_map, hχ, Polynomial.eval_map, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  obtain ⟨y, hy⟩ :=
    mem_range_of_eval_map_eq_zero χ hmonic (hL _ (mem_separableClosure_iff.mp β.2)) hroot
  rw [← map_pow, ← hβ]
  exact ⟨y, by simpa using hy⟩

/-- **A finite separable extension splitting the separable parts of finitely many finite
extensions.** Given finitely many finite field extensions `E i` of `K`, there is a finite separable
extension `L/K` in which the minimal polynomial of every separable element of every `E i` splits.

This is the field `L` of the source's proof of Stacks 00UL: one takes the normal closure, inside
the separable closure of `K`, of the compositum of the separable closures of `K` in the `E i`. -/
public lemma exists_finite_isSeparable_splits {K : Type u} [Field K] {ι : Type*} [Finite ι]
    (E : ι → Type v) [∀ i, Field (E i)] [∀ i, Algebra K (E i)]
    [∀ i, FiniteDimensional K (E i)] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : Algebra.IsSeparable K L),
      ∀ (i : ι) (z : E i), IsSeparable K z →
        ((minpoly K z).map (algebraMap K L)).Splits := by
  set φ : ∀ i, separableClosure K (E i) →ₐ[K] SeparableClosure K :=
    fun _ => IsSepClosed.lift
  have hfr : ∀ i, FiniteDimensional K (φ i).fieldRange :=
    fun i => (φ i).toLinearMap.finiteDimensional_range
  have : FiniteDimensional K (⨆ i, (φ i).fieldRange : IntermediateField K (SeparableClosure K)) :=
    IntermediateField.finiteDimensional_iSup_of_finite
  set N : IntermediateField K (SeparableClosure K) :=
    IntermediateField.normalClosure K
      (⨆ i, (φ i).fieldRange : IntermediateField K (SeparableClosure K)) (SeparableClosure K)
  -- `normalClosure.algebraOfTower` wins the search for `Algebra K ↥N` over
  -- `IntermediateField.algebra'`, so the three class instances below and the minimal polynomial
  -- identification are given by explicit terms rather than left to `inferInstance` and `rw`,
  -- neither of which unfolds the two `Algebra K ↥N` to each other.
  have hfd : FiniteDimensional K ↥N := normalClosure.is_finiteDimensional _ _ _
  have hnormal : Normal K ↥N := normalClosure.normal _ _ _
  have hsep : Algebra.IsSeparable K ↥N := IntermediateField.isSeparable_tower_bot K N
  refine ⟨N, inferInstance, inferInstance, hfd, hsep, ?_⟩
  intro i z hz
  set w : separableClosure K (E i) := ⟨z, mem_separableClosure_iff.mpr hz⟩
  have hzw : minpoly K z = minpoly K w :=
    minpoly.algHom_eq (IsScalarTower.toAlgHom K _ (E i)) Subtype.val_injective w
  have hin : φ i w ∈ N :=
    IntermediateField.le_normalClosure _ (le_iSup (fun i => (φ i).fieldRange) i ⟨w, rfl⟩)
  have hsp := Normal.splits (F := K) hnormal (⟨φ i w, hin⟩ : N)
  have heq : minpoly K (⟨φ i w, hin⟩ : N) = minpoly K z :=
    (minpoly.algHom_eq N.val Subtype.val_injective (⟨φ i w, hin⟩ : N)).symm.trans
      ((minpoly.algHom_eq (φ i) (φ i).injective w).trans hzw.symm)
  rwa [heq] at hsp

end DCAG.Etale.ResidueFieldRealization

@[expose] public section

namespace Algebra

end Algebra

end

@[expose] public section

namespace DCAG.Etale.SeparableResidueAtPrime

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
  [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
  [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]

/-- **The ideal of `A` generated by the image of a prime `p` of `R` is the ideal generated by the
image of the maximal ideal of `R_p`,** for any `R`-algebra `A` through which `R → R_p` factors.
The analogue for the prime below of `Localization.AtPrime.map_eq_maximalIdeal`; the case
`A = S_q` for a prime `q` of `S` lying over `p` is the one used here. -/
public lemma map_algebraMap_eq_map_maximalIdeal {R : Type*} [CommRing R] (p : Ideal R)
    [p.IsPrime] (A : Type*) [CommRing A] [Algebra R A] [Algebra (Localization.AtPrime p) A]
    [IsScalarTower R (Localization.AtPrime p) A] :
    p.map (algebraMap R A) =
      (maximalIdeal (Localization.AtPrime p)).map (algebraMap (Localization.AtPrime p) A) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

/-- The unramified form of Stacks 00U4, which is the statement of Stacks 00UW: if `R → S` is
unramified at a prime `q` lying over `p` and `S_q` is essentially of finite type over `R`, then
`p S_q` is the maximal ideal of `S_q` and `κ(q)` is a finite separable extension of `κ(p)`.

This is `Algebra.isUnramifiedAt_iff_map_eq` in the direction used here, with essential finiteness
required of `S_q` over `R` rather than of `S` over `R`. -/
@[ega "IV 18.8.6" "partial"]
private lemma IsUnramifiedAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField
    [Algebra.EssFiniteType R (Localization.AtPrime q)] [Algebra.IsUnramifiedAt R q] :
    p.map (algebraMap R (Localization.AtPrime q)) = maximalIdeal (Localization.AtPrime q) ∧
      Module.Finite p.ResidueField q.ResidueField ∧
      Algebra.IsSeparable p.ResidueField q.ResidueField :=
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) := .of_comp R _ _
  ⟨(map_algebraMap_eq_map_maximalIdeal p (Localization.AtPrime q)).trans
      Algebra.FormallyUnramified.map_maximalIdeal,
    inferInstance, inferInstance⟩

open IsLocalRing in
/-- **Stacks 00U4.** Let `R → S` be a ring map and let `q` be a prime of `S` lying over a prime
`p` of `R`. If `R → S` is étale at `q` then (1) the ideal `p S_q` is the maximal ideal of the
local ring `S_q`, hence equals `q S_q`, and (2) the residue field extension `κ(q)/κ(p)` is finite
separable. -/
@[stacks 00U4 "The source's hypothesis that `R → S` be étale at `q` is taken in the weaker form of
its two consequences: `Algebra.IsEtaleAt R q`, and `S_q` essentially of finite type over `R`
(rather than finite presentation of `S` over `R`). Item (1) is recorded as `p S_q = m_{S_q}`; the
source's other half `q S_q = m_{S_q}` holds for any prime and is
`Localization.AtPrime.map_eq_maximalIdeal`.", sga "1 I 3.1" "(i)"]
public theorem _root_.Algebra.IsEtaleAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q)]
    [Algebra.EssFiniteType R (Localization.AtPrime q)] [Algebra.IsEtaleAt R q] :
    p.map (algebraMap R (Localization.AtPrime q)) = maximalIdeal (Localization.AtPrime q) ∧
      Module.Finite p.ResidueField q.ResidueField ∧
      Algebra.IsSeparable p.ResidueField q.ResidueField :=
  IsUnramifiedAt.map_eq_maximalIdeal_and_finite_isSeparable_residueField p q

end DCAG.Etale.SeparableResidueAtPrime

end

@[expose] public section

end

@[expose] public section

end
