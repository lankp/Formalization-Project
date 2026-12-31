/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DimensionFormula/GeneratorInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.DimensionFormula.HeightQuotient
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeDescent
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.RingTheory.KrullDimension.PID

/-!
# The dimension formula

Let `R ⊆ S` be domains with `R` Noetherian and `S` of finite type over `R`, and `q` a prime of `S`
over `p`.

## Main results

* `height_add_trdeg_residueField_le`: `ht q + trdeg_{κ(p)} κ(q) ≤ ht p + trdeg_R S`.
* `height_add_trdeg_residueField_eq`: equality for `R` universally catenary.
* `trdeg_residueField_eq_trdeg_quotient`: `trdeg_{κ(P)} κ(Q) = trdeg_{A ⧸ P} (B ⧸ Q)`.

## Implementation notes

The formula has no subtraction, since heights lie in `ℕ∞`. Transcendence degrees are
`Algebra.trdeg`, mapped to `ℕ∞` by `Cardinal.toNat`. The `κ(p)`-algebra `κ(q)` is
`Ideal.ResidueField.algebraOfLiesOver p q`, not an instance. For a polynomial ring the formula holds
over every Noetherian ring; the general case follows by writing `S` as a quotient of one.

## References

* [Stacks Project, Tag 02IJ](https://stacks.math.columbia.edu/tag/02IJ)
* [Stacks Project, Tag 02MA](https://stacks.math.columbia.edu/tag/02MA)
-/

@[expose] public section

open Polynomial Cardinal Algebra

universe u v w

/-! ### Residue fields -/

/-- The `κ(p)`-algebra `κ(q)` for a prime `q` over `p`. It is an abbreviation of
`Ideal.residueFieldAlgebra`. -/
noncomputable abbrev Ideal.ResidueField.algebraOfLiesOver {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    Algebra p.ResidueField q.ResidueField :=
  Ideal.residueFieldAlgebra p q

/-- The map of residue fields induced by a surjective ring homomorphism is surjective. -/
theorem residueField_map_surjective {R₀ : Type u} {S₀ : Type v} [CommRing R₀] [CommRing S₀]
    (I : Ideal R₀) [I.IsPrime] (J : Ideal S₀) [J.IsPrime] (f : R₀ →+* S₀)
    (hIJ : I = Ideal.comap f J) (hf : Function.Surjective f) :
    Function.Surjective (Ideal.ResidueField.map I J f hIJ) :=
  ((RingHom.surjectiveOnStalks_of_surjective hf).residueFieldMap_bijective I J hIJ).2

/-- Functoriality of `Ideal.ResidueField.map` under composition. -/
theorem residueField_map_comp {R₀ : Type u} {S₀ : Type v} {T₀ : Type w}
    [CommRing R₀] [CommRing S₀] [CommRing T₀]
    (I : Ideal R₀) [I.IsPrime] (J : Ideal S₀) [J.IsPrime] (K : Ideal T₀) [K.IsPrime]
    (f : R₀ →+* S₀) (g : S₀ →+* T₀) (hIJ : I = Ideal.comap f J) (hJK : J = Ideal.comap g K)
    (hIK : I = Ideal.comap (g.comp f) K) :
    (Ideal.ResidueField.map J K g hJK).comp (Ideal.ResidueField.map I J f hIJ) =
      Ideal.ResidueField.map I K (g.comp f) hIK :=
  Ideal.ResidueField.ringHom_ext <| RingHom.ext fun x ↦ by simp

section

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A)
  (Q : Ideal B) [P.IsPrime] [Q.IsPrime] [Q.LiesOver P]

/-- For a prime `Q` over `P`, one has `trdeg_{κ(P)} κ(Q) = trdeg_{A ⧸ P} (B ⧸ Q)`. -/
@[ega "IV 5.5.7" "more general"]
theorem trdeg_residueField_eq_trdeg_quotient :
    letI := Ideal.ResidueField.algebraOfLiesOver P Q
    Algebra.trdeg P.ResidueField Q.ResidueField = Algebra.trdeg (A ⧸ P) (B ⧸ Q) := by
  let := Ideal.ResidueField.algebraOfLiesOver P Q
  have := Ideal.isScalarTower_residueField P Q
  let : Algebra (A ⧸ P) Q.ResidueField :=
    ((algebraMap (B ⧸ Q) Q.ResidueField).comp (algebraMap (A ⧸ P) (B ⧸ Q))).toAlgebra
  have : IsScalarTower (A ⧸ P) (B ⧸ Q) Q.ResidueField := .of_algebraMap_eq' rfl
  have : IsScalarTower (A ⧸ P) P.ResidueField Q.ResidueField := by
    refine .of_algebraMap_eq' <| Ideal.Quotient.ringHom_ext <| RingHom.ext fun a ↦ ?_
    exact (IsScalarTower.algebraMap_apply A B Q.ResidueField a).symm.trans
      (IsScalarTower.algebraMap_apply A P.ResidueField Q.ResidueField a)
  have : Algebra.IsAlgebraic (A ⧸ P) P.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (A ⧸ P))
  have : Algebra.IsAlgebraic (B ⧸ Q) Q.ResidueField :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors (B ⧸ Q))
  have h₁ := lift_trdeg_add_eq (A ⧸ P) P.ResidueField Q.ResidueField
  have h₂ := trdeg_add_eq (A ⧸ P) (B ⧸ Q) (A := Q.ResidueField)
  rw [trdeg_eq_zero, lift_zero, zero_add] at h₁
  rw [trdeg_eq_zero (R := B ⧸ Q), add_zero] at h₂
  exact lift_injective (h₁.trans (congrArg lift h₂.symm))

/-- For `B` of finite type over `A`, the transcendence degree of `κ(Q)` over `κ(P)` is finite. -/
theorem trdeg_residueField_lt_aleph0 [Algebra.FiniteType A B] :
    letI := Ideal.ResidueField.algebraOfLiesOver P Q
    Algebra.trdeg P.ResidueField Q.ResidueField < ℵ₀ := by
  rw [trdeg_residueField_eq_trdeg_quotient P Q]
  have : Algebra.FiniteType (A ⧸ P) (B ⧸ Q) := .of_restrictScalars_finiteType A _ _
  exact trdeg_lt_aleph0_of_finiteType

end

/-! ### Polynomial rings -/

/-- The quotient of `D[X]` by a nonzero ideal is algebraic over the domain `D`. -/
private lemma isAlgebraic_quotient_of_ne_bot {D : Type*} [CommRing D] [IsDomain D] {n : Ideal D[X]}
    (hn : n ≠ ⊥) : Algebra.IsAlgebraic D (D[X] ⧸ n) := by
  obtain ⟨g, hgn, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have haeval (p : D[X]) : aeval (Ideal.Quotient.mk n X) p = Ideal.Quotient.mk n p := by
    simpa using aeval_algHom_apply (Ideal.Quotient.mkₐ D n) X p
  have h : (adjoin D {Ideal.Quotient.mk n X}).IsAlgebraic :=
    isAlgebraic_adjoin_singleton_iff.2 ⟨g, hg, by rwa [haeval, Ideal.Quotient.eq_zero_iff_mem]⟩
  refine ⟨fun b ↦ h b ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact haeval p ▸ aeval_mem_adjoin_singleton D _

attribute [local instance] Polynomial.algebra in
/-- A nonzero prime of `D[X]` that meets the domain `D` in zero has height one. -/
private lemma height_eq_one_of_comap_eq_bot {D : Type*} [CommRing D] [IsDomain D] (n : Ideal D[X])
    [n.IsPrime] (hn : n ≠ ⊥) (h : n.comap (algebraMap D D[X]) = ⊥) : n.height = 1 := by
  let M := (nonZeroDivisors D).map (C : D →+* D[X])
  have : IsLocalization M (FractionRing D)[X] :=
    Polynomial.isLocalization (nonZeroDivisors D) (FractionRing D)
  have hM : Disjoint (M : Set D[X]) n := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ han
    have : a ∈ n.comap (algebraMap D D[X]) := han
    rw [h, Ideal.mem_bot] at this
    exact nonZeroDivisors.ne_zero ha this
  have := IsLocalization.isPrime_of_isPrime_disjoint M (FractionRing D)[X] n ‹_› hM
  have hu := IsLocalization.under_map_of_isPrime_disjoint M (FractionRing D)[X] ‹_› hM
  have hne : n.map (algebraMap D[X] (FractionRing D)[X]) ≠ ⊥ := by
    rwa [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
  have := IsPrime.to_maximal_ideal hne
  rw [← hu, IsLocalization.height_under M]
  exact IsPrincipalIdealRing.height_eq_one_of_isMaximal _ (Polynomial.not_isField _)

/-- If a prime `n` of `D[X]` meets the domain `D` in zero, then `ht n + trdeg_D (D[X] ⧸ n) = 1`. -/
private lemma height_add_trdeg_quotient_of_comap_eq_bot {D : Type*} [CommRing D] [IsDomain D]
    (n : Ideal D[X]) [n.IsPrime] (h : n.comap (algebraMap D D[X]) = ⊥) :
    n.height + toENat (trdeg D (D[X] ⧸ n)) = 1 := by
  by_cases hn : n = ⊥
  · subst hn
    rw [(AlgEquiv.quotientBot D D[X]).trdeg_eq, Polynomial.trdeg_of_isDomain]
    simp
  · have := isAlgebraic_quotient_of_ne_bot hn
    rw [height_eq_one_of_comap_eq_bot n hn h, trdeg_eq_zero]
    simp

/-- The dimension formula for `A[X]` over a Noetherian ring `A`. -/
private lemma height_add_trdeg_quotient_polynomial {A : Type*} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) (Q : Ideal A[X]) [P.IsPrime] [Q.IsPrime] [Q.LiesOver P] :
    Q.height + toENat (trdeg (A ⧸ P) (A[X] ⧸ Q)) = P.height + 1 := by
  have hPQ : P.map C ≤ Q := Ideal.map_le_iff_le_comap.2 (Q.over_def P).le
  let g : (A ⧸ P)[X] →ₐ[A ⧸ P] A[X] ⧸ Q := aeval (Ideal.Quotient.mk Q X)
  have hg (f : A[X]) : g (f.map (Ideal.Quotient.mk P)) = Ideal.Quotient.mk Q f := by
    rw [aeval_def, eval₂_map]
    exact (hom_eval₂ f C (Ideal.Quotient.mk Q) X).symm.trans (by simp)
  have hsurj : Function.Surjective g := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨_, hg f⟩
  have : (RingHom.ker g).IsPrime := RingHom.ker_isPrime _
  have hbot : (RingHom.ker g).comap (algebraMap (A ⧸ P) (A ⧸ P)[X]) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have : g (algebraMap (A ⧸ P) (A ⧸ P)[X] x) = 0 := hx
    rwa [AlgHom.commutes, FaithfulSMul.algebraMap_eq_zero_iff] at this
  have hheight : (Q.map (Ideal.Quotient.mk (P.map (algebraMap A A[X])))).height =
      (RingHom.ker g).height := by
    rw [← P.polynomialQuotientEquivQuotientPolynomial.height_comap]
    congr 1
    ext x
    obtain ⟨f, rfl⟩ := Polynomial.map_surjective _ Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_comap, P.polynomialQuotientEquivQuotientPolynomial_map_mk, RingHom.mem_ker, hg,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_quotient_iff_mem hPQ
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown P Q, hheight, add_assoc,
    ← (Ideal.quotientKerAlgEquivOfSurjective hsurj).trdeg_eq,
    height_add_trdeg_quotient_of_comap_eq_bot _ hbot]

/-- The dimension formula for a polynomial ring in `n` variables over a Noetherian ring `A`. -/
private lemma height_add_trdeg_quotient_mvPolynomial {A : Type u} [CommRing A] [IsNoetherianRing A]
    (P : Ideal A) [P.IsPrime] (n : ℕ) (Q : Ideal (MvPolynomial (Fin n) A)) [Q.IsPrime]
    [Q.LiesOver P] :
    Q.height + toENat (trdeg (A ⧸ P) (MvPolynomial (Fin n) A ⧸ Q)) = P.height + n := by
  induction n with
  | zero =>
    let e : A ≃ₐ[A] MvPolynomial (Fin 0) A := (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm
    have h : P = Q.comap e := by
      rw [Q.over_def P]; ext; simp [e]
    have ht : (Q.comap e).height = Q.height := RingEquiv.height_comap (e : A ≃+* _) Q
    have hs : Function.Surjective (algebraMap (A ⧸ P) (MvPolynomial (Fin 0) A ⧸ Q)) := by
      refine .of_comp (g := Ideal.Quotient.mk P) ?_
      exact Ideal.Quotient.mk_surjective.comp e.surjective
    have := Algebra.isIntegral_of_surjective hs
    rw [trdeg_eq_zero, ← ht, ← h]
    simp
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv A n).symm
    let Q' : Ideal (MvPolynomial (Fin n) A)[X] := Q.comap e
    let P' := Q'.under (MvPolynomial (Fin n) A)
    have : Q'.LiesOver P := inferInstance
    have : P'.LiesOver P := inferInstance
    have : IsScalarTower (A ⧸ P) (MvPolynomial (Fin n) A ⧸ P')
        ((MvPolynomial (Fin n) A)[X] ⧸ Q') := .of_algebraMap_eq' <| Ideal.Quotient.ringHom_ext rfl
    have h := height_add_trdeg_quotient_polynomial P' Q'
    have ht : Q'.height = Q.height :=
      RingEquiv.height_comap (e : (MvPolynomial (Fin n) A)[X] ≃+* _) Q
    rw [← (Ideal.Quotient.algEquivOfEqComap P e (rfl : Q' = _)).trdeg_eq,
      ← trdeg_add_eq (A ⧸ P) (MvPolynomial (Fin n) A ⧸ P'), map_add, ← ht, add_left_comm, h,
      add_left_comm, ← add_assoc, ih, Nat.cast_add, Nat.cast_one, add_assoc]

/-! ### The dimension formula -/

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

/-- The two maps from cardinals to `ℕ∞` agree on finite cardinals. -/
private lemma natCast_toNat_eq_toENat {c : Cardinal} (h : c < ℵ₀) : (toNat c : ℕ∞) = toENat c := by
  obtain ⟨n, rfl⟩ := lt_aleph0.1 h
  simp

/-- Isomorphic algebras, in any universes, have the same transcendence degree in `ℕ∞`. -/
private lemma toENat_trdeg_eq {k : Type*} {A : Type*} {B : Type*} [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] (e : A ≃ₐ[k] B) :
    toENat (trdeg k A) = toENat (trdeg k B) := by
  simpa using congrArg toENat e.lift_trdeg_eq

/-- Let `N` be a prime of `R[X₁, …, Xₙ]` with `N ∩ R = 0`. Then
`ht N + trdeg_R (R[X₁, …, Xₙ] ⧸ N) = n`. -/
private lemma height_add_trdeg_mvPolynomial_quotient [IsNoetherianRing R] [IsDomain R] {n : ℕ}
    (N : Ideal (MvPolynomial (Fin n) R)) [N.IsPrime] [N.LiesOver (⊥ : Ideal R)] :
    N.height + toENat (trdeg R (MvPolynomial (Fin n) R ⧸ N)) = n := by
  have : Algebra.IsAlgebraic R (R ⧸ (⊥ : Ideal R)) :=
    (Algebra.isIntegral_of_surjective Ideal.Quotient.mk_surjective).isAlgebraic
  have : FaithfulSMul R (R ⧸ (⊥ : Ideal R)) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact (RingHom.injective_iff_ker_eq_bot _).2 Ideal.mk_ker
  have h := trdeg_add_eq R (R ⧸ (⊥ : Ideal R)) (A := MvPolynomial (Fin n) R ⧸ N)
  rw [trdeg_eq_zero, zero_add] at h
  simpa [h] using height_add_trdeg_quotient_mvPolynomial (⊥ : Ideal R) n N

/-- Writing `S` as a quotient of a polynomial ring in `n` variables by a prime `N`, and `q` as the
image of a prime `Q`: the dimension formula for `Q` and for `N`. -/
private lemma exists_mvPolynomial_height_add_trdeg [IsNoetherianRing R] [Algebra.FiniteType R S]
    [IsDomain R] [IsDomain S] (hinj : Function.Injective (algebraMap R S)) (p : Ideal R)
    (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    letI := Ideal.ResidueField.algebraOfLiesOver p q
    ∃ (n : ℕ) (N Q : Ideal (MvPolynomial (Fin n) R)) (_ : N.IsPrime) (_ : Q.IsPrime) (_ : N ≤ Q),
      N.height + (toNat (trdeg R S) : ℕ∞) = n ∧
      Q.height + (toNat (trdeg p.ResidueField q.ResidueField) : ℕ∞) = p.height + n ∧
      (Q.map (Ideal.Quotient.mk N)).height = q.height := by
  obtain ⟨n, π, hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R S›
  let N : Ideal (MvPolynomial (Fin n) R) := RingHom.ker π
  let e : (MvPolynomial (Fin n) R ⧸ N) ≃ₐ[R] S := Ideal.quotientKerAlgEquivOfSurjective hπ
  have : N.IsPrime := RingHom.ker_isPrime _
  have : N.LiesOver (⊥ : Ideal R) := by
    exact ⟨Eq.symm <| eq_bot_iff.2 fun x hx ↦ hinj (by simpa [N] using hx)⟩
  let e' : (MvPolynomial (Fin n) R ⧸ q.comap π) ≃ₐ[R ⧸ p] S ⧸ q :=
    .ofRingEquiv (f := .ofBijective (Ideal.quotientMap q π.toRingHom le_rfl)
      ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective hπ⟩) fun x ↦ by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact congrArg (Ideal.Quotient.mk q) (π.commutes a)
  refine ⟨n, N, q.comap π, ‹_›, inferInstance, Ideal.ker_le_comap _, ?_, ?_, ?_⟩
  · have h := height_add_trdeg_mvPolynomial_quotient N
    rwa [toENat_trdeg_eq e, ← natCast_toNat_eq_toENat trdeg_lt_aleph0_of_finiteType] at h
  · have h := height_add_trdeg_quotient_mvPolynomial p n (q.comap π)
    rwa [toENat_trdeg_eq e', ← trdeg_residueField_eq_trdeg_quotient p q,
      ← natCast_toNat_eq_toENat (trdeg_residueField_lt_aleph0 p q)] at h
  · rw [← RingEquiv.height_comap (e : (MvPolynomial (Fin n) R ⧸ N) ≃+* S) q]
    congr 1
    exact Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective (q.comap e)

/-- Let `R ⊆ S` be domains with `R` Noetherian and `S` of finite type over `R`, and `q` a prime of
`S` over `p`. Then `ht q + trdeg_{κ(p)} κ(q) ≤ ht p + trdeg_R S`. -/
@[stacks 02IJ,
  ega "IV 13.3.4" "partial",
  ega "IV 5.5.6" "partial",
  ega "IV 5.5.7" "more general",
  ega "IV 5.5.8" "more general",
  ega "IV 5.6.5" "special case"]
theorem height_add_trdeg_residueField_le
    [IsNoetherianRing R] [Algebra.FiniteType R S] [IsDomain R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S))
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    letI := Ideal.ResidueField.algebraOfLiesOver p q
    q.height + (Cardinal.toNat (Algebra.trdeg p.ResidueField q.ResidueField) : ℕ∞)
      ≤ p.height + (Cardinal.toNat (Algebra.trdeg R S) : ℕ∞) := by
  obtain ⟨n, N, Q, _, _, hNQ, hN, hQ, hq⟩ := exists_mvPolynomial_height_add_trdeg hinj p q
  refine (ENat.add_le_add_iff_right (N.height_ne_top Ideal.IsPrime.ne_top')).1 ?_
  rw [add_assoc p.height, add_comm _ N.height, add_comm _ N.height, hN, ← hQ, ← add_assoc, ← hq,
    add_comm N.height]
  gcongr
  exact height_map_quotient_add_height_le N Q hNQ

/-- If in addition `R` is universally catenary, then
`ht q + trdeg_{κ(p)} κ(q) = ht p + trdeg_R S`. -/
@[stacks 02IJ,
  ega "IV 13.3.4" "special case",
  ega "IV 5.5.6" "special case",
  ega "IV 5.5.7" "special case",
  ega "IV 5.6.5" "partial"]
theorem height_add_trdeg_residueField_eq
    [IsNoetherianRing R] [Algebra.FiniteType R S] [IsDomain R] [IsDomain S]
    (hinj : Function.Injective (algebraMap R S)) (hcat : IsUniversallyCatenary R)
    (p : Ideal R) (q : Ideal S) [p.IsPrime] [q.IsPrime] [q.LiesOver p] :
    letI := Ideal.ResidueField.algebraOfLiesOver p q
    q.height + (Cardinal.toNat (Algebra.trdeg p.ResidueField q.ResidueField) : ℕ∞)
      = p.height + (Cardinal.toNat (Algebra.trdeg R S) : ℕ∞) := by
  obtain ⟨n, N, Q, _, _, hNQ, hN, hQ, hq⟩ := exists_mvPolynomial_height_add_trdeg hinj p q
  refine (ENat.addLECancellable_of_ne_top (N.height_ne_top Ideal.IsPrime.ne_top')).inj_left.1 ?_
  rw [add_assoc p.height, add_comm _ N.height, add_comm _ N.height, hN, ← hQ, ← add_assoc, ← hq,
    height_eq_height_add_height_map_quotient hcat.trans N Q hNQ]
