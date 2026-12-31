/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/FiniteCaseTrim.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings,
proofs.
-/
module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Localization.Away.Lemmas
import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize
import SchemeTheory.EtaleCohomology.Descent.ShrunkStagePrime

/-!
# Algebras over a finite algebra after a localization of the base

## Main results

* `DCAG.EtaleCohomology.exists_away_algEquiv_pi_of_completeOrthogonalIdempotents`: for a finite
  `A'`-algebra `P` and an étale `P`-algebra `E` with idempotents that separate the primes over `p'`,
  `P[1/a]` is a finite product of algebras over `E`, for some `a ∉ p'`.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
-/

@[expose] public section

universe u v w t

namespace DCAG.EtaleCohomology

section Away

/-- Let `e₁` and `e₂` be idempotents. If `R[1/e₁]` is finite over `A`, then so is `R[1/(e₁ e₂)]`. -/
theorem moduleFinite_away_mul_of_isIdempotentElem {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] {e₁ e₂ : R} (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂)
    [Module.Finite A (Localization.Away e₁)] :
    Module.Finite A (Localization.Away (e₁ * e₂)) := by
  have h : IsIdempotentElem (e₁ * e₂) := h₁.mul h₂
  have hunit : IsUnit (algebraMap R (Localization.Away (e₁ * e₂)) e₁) :=
    IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_right e₁ e₂)
  let g : Localization.Away e₁ →ₐ[A] Localization.Away (e₁ * e₂) :=
    IsLocalization.Away.liftAlgHom (f := IsScalarTower.toAlgHom A R _) e₁ hunit
  refine Module.Finite.of_surjective g.toLinearMap fun z ↦ ?_
  obtain ⟨r, rfl⟩ :=
    IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem
      (S := Localization.Away (e₁ * e₂)) _ h z
  exact ⟨algebraMap R _ r, IsLocalization.Away.lift_eq _ hunit r⟩

/-- An `R`-algebra in which `x` is a unit is an algebra over the localization of `R` at `x`. -/
@[instance_reducible]
noncomputable def awayAlgebraOfIsUnit {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (x : R) [IsLocalization.Away x S]
    (hx : IsUnit (algebraMap R T x)) : Algebra S T :=
  (IsLocalization.Away.lift x hx).toAlgebra

/-- The scalar tower of `awayAlgebraOfIsUnit`. -/
theorem isScalarTower_awayAlgebraOfIsUnit {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (x : R) [IsLocalization.Away x S]
    (hx : IsUnit (algebraMap R T x)) :
    letI := awayAlgebraOfIsUnit (S := S) x hx
    IsScalarTower R S T :=
  let := awayAlgebraOfIsUnit (S := S) x hx
  .of_algebraMap_eq fun z ↦ (IsLocalization.Away.lift_eq x hx z).symm

end Away

section Subordinate

/-- The quotient `X / (1 - ε)` is isomorphic as a `P`-algebra to an algebra over the `P`-algebra
`E`. -/
def SubordinateFactor (P E X : Type u) [CommRing P] [CommRing E] [CommRing X] [Algebra P E]
    [Algebra P X] (ε : X) : Prop :=
  ∃ (G : Type u) (_ : CommRing G) (_ : Algebra P G) (_ : Algebra E G) (_ : IsScalarTower P E G),
    Nonempty ((X ⧸ Ideal.span {1 - ε}) ≃ₐ[P] G)

/-- A product of algebras over an index set and over its lift to another universe. -/
def piULiftAlgEquiv (R : Type*) [CommSemiring R] {L : Type v} (G : L → Type w)
    [∀ l, Semiring (G l)] [∀ l, Algebra R (G l)] :
    ((l : L) → G l) ≃ₐ[R] ((l : ULift.{t} L) → G l.down) where
  toFun x l := x l.down
  invFun y l := y (ULift.up l)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

end Subordinate

section PerIndex

/-- Let `E` be étale over `P`, and let `F = P[1/x]`, for an idempotent `x`, and `D = E[1/y]` satisfy
the assumptions of `exists_notMem_forall_dvd_bijective_awayMap_algebraMap_of_etale_pair`. Then the
factor of `P[1/a]` at `x` is an algebra over `E`, for some `a ∉ p'` and its multiples. -/
theorem exists_notMem_forall_dvd_subordinateFactor_of_etale_pair
    {A' P E F D : Type u} [CommRing A'] [CommRing P] [CommRing E] [CommRing F] [CommRing D]
    [Algebra A' P] [Algebra A' F] [Algebra A' D]
    [Algebra P E] [Algebra P F] [Algebra P D] [Algebra E D] [Algebra F D]
    [IsScalarTower A' P F]
    [IsScalarTower P E D] [IsScalarTower P F D] [IsScalarTower A' F D]
    [Algebra.Etale P E] [Module.Finite F D] [Module.Finite A' F]
    (p' : Ideal A') [p'.IsPrime]
    (x : P) (hx : IsIdempotentElem x) [IsLocalization.Away x F] (y : E)
    [IsLocalization.Away y D]
    (t : Ideal F) [t.IsPrime] [t.LiesOver p'] (s : Ideal D) [s.IsPrime] [s.LiesOver t]
    [s.LiesOver p']
    [Algebra (Localization.AtPrime p') (Localization.AtPrime t)]
    [IsScalarTower A' (Localization.AtPrime p') (Localization.AtPrime t)]
    [Algebra (Localization.AtPrime t) (Localization.AtPrime s)]
    [IsScalarTower F (Localization.AtPrime t) (Localization.AtPrime s)]
    [Algebra (Localization.AtPrime p') (Localization.AtPrime s)]
    [IsScalarTower A' (Localization.AtPrime p') (Localization.AtPrime s)]
    (huniqF : ∀ u : Ideal F, u.IsPrime → u.LiesOver p' → u = t)
    (huniq : ∀ q₁ q₂ : Ideal D, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      q₁ = q₂)
    (hres : IsPurelyInseparable p'.ResidueField s.ResidueField) :
    ∃ a ∉ p', ∀ a' : A', a ∣ a' →
      SubordinateFactor P E (Localization.Away (algebraMap A' P a'))
        (algebraMap P (Localization.Away (algebraMap A' P a')) x) := by
  obtain ⟨a, hap, hbij⟩ :=
    exists_notMem_forall_dvd_bijective_awayMap_algebraMap_of_etale_pair p' x y t s huniqF huniq
      hres
  refine ⟨a, hap, fun a' hdvd ↦ ?_⟩
  have hidem : IsIdempotentElem
      (algebraMap P (Localization.Away (algebraMap A' P a')) x) := hx.map _
  have : IsLocalization.Away (algebraMap P (Localization.Away (algebraMap A' P a')) x)
      (Localization.Away (algebraMap A' P a') ⧸
        Ideal.span {1 - algebraMap P (Localization.Away (algebraMap A' P a')) x}) :=
    IsLocalization.Away.quotient_of_isIdempotentElem hidem
  have : IsLocalization.Away (algebraMap A' P a' * x)
      (Localization.Away (algebraMap A' P a') ⧸
        Ideal.span {1 - algebraMap P (Localization.Away (algebraMap A' P a')) x}) :=
    IsLocalization.Away.mul' (Localization.Away (algebraMap A' P a')) _ _ _
  have : IsLocalization.Away (algebraMap P F (algebraMap A' P a'))
      (Localization.Away (algebraMap A' F a')) := by
    rw [← IsScalarTower.algebraMap_apply]; infer_instance
  have : IsLocalization.Away (algebraMap A' P a' * x)
      (Localization.Away (algebraMap A' F a')) :=
    IsLocalization.Away.mul F (Localization.Away (algebraMap A' F a')) x (algebraMap A' P a')
  refine ⟨Localization.Away (algebraMap F D (algebraMap A' F a')), inferInstance, inferInstance,
    inferInstance, inferInstance, ⟨?_⟩⟩
  refine (IsLocalization.algEquiv (Submonoid.powers (algebraMap A' P a' * x))
    (Localization.Away (algebraMap A' P a') ⧸
      Ideal.span {1 - algebraMap P (Localization.Away (algebraMap A' P a')) x})
    (Localization.Away (algebraMap A' F a'))).trans ?_
  exact AlgEquiv.ofBijective
    (Localization.awayMapₐ (IsScalarTower.toAlgHom P F D) (algebraMap A' F a'))
    (hbij a' hdvd)

/-- Let the prime `𝔰` of `E` lie over the prime `q` of `P`, let `F = P[1/β]` with `β ∉ q` and `D =
E[1/y]` with `y ∉ 𝔰`. Then `𝔰 D` lies over `q F`. -/
theorem liesOver_map_map_of_notMem {P E F D : Type*} [CommRing P] [CommRing E] [CommRing F]
    [CommRing D] [Algebra P E] [Algebra P F] [Algebra P D] [Algebra E D] [Algebra F D]
    [IsScalarTower P E D] [IsScalarTower P F D] (β : P) [IsLocalization.Away β F] (y : E)
    [IsLocalization.Away y D] (q : Ideal P) (s : Ideal E) [s.IsPrime] [s.LiesOver q]
    (hy : y ∉ s) : (s.map (algebraMap E D)).LiesOver (q.map (algebraMap P F)) := by
  have h : (s.map (algebraMap E D)).under P = q := by
    rw [← Ideal.under_under (A := P) (B := E) (𝔓 := s.map (algebraMap E D)),
      under_map_algebraMap_of_notMem y s hy]
    exact (s.over_def q).symm
  refine ⟨?_⟩
  rw [← IsLocalization.map_under (Submonoid.powers β) F ((s.map (algebraMap E D)).under F),
    Ideal.under_under, h]

/-- `exists_notMem_forall_dvd_subordinateFactor` for `F = P[1/β]` and `D = E[1/y]` with a
homomorphism `F ⟶ D`. -/
private theorem exists_notMem_forall_dvd_subordinateFactor_of_away
    {A' P E F D : Type u} [CommRing A'] [CommRing P] [CommRing E] [CommRing F] [CommRing D]
    [Algebra A' P] [Algebra A' E] [Algebra A' F] [Algebra A' D]
    [Algebra P E] [Algebra P F] [Algebra P D] [Algebra E D] [Algebra F D]
    [IsScalarTower A' P F] [IsScalarTower A' E D]
    [IsScalarTower P E D] [IsScalarTower P F D] [IsScalarTower A' F D]
    [Algebra.Etale P E] [Module.Finite F D] [Module.Finite A' F]
    (p' : Ideal A') [p'.IsPrime] {β : P} (hβ : IsIdempotentElem β) [IsLocalization.Away β F]
    (y : E) [IsLocalization.Away y D]
    (q : Ideal P) [q.IsPrime] [q.LiesOver p'] (hβq : β ∉ q)
    (sE : Ideal E) [sE.IsPrime] [sE.LiesOver q] [sE.LiesOver p'] (hys : y ∉ sE)
    (hbuniq : ∀ q₁ q₂ : Ideal P, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      β ∉ q₁ → β ∉ q₂ → q₁ = q₂)
    (hcuniq : ∀ u₁ u₂ : Ideal E, u₁.IsPrime → u₂.IsPrime → u₁.LiesOver p' → u₂.LiesOver p' →
      y ∉ u₁ → y ∉ u₂ → u₁ = u₂)
    (hcres : letI := Localization.AtPrime.algebraOfLiesOver p' sE
      IsPurelyInseparable p'.ResidueField sE.ResidueField) :
    ∃ a ∉ p', ∀ a' : A', a ∣ a' →
      SubordinateFactor P E (Localization.Away (algebraMap A' P a'))
        (algebraMap P (Localization.Away (algebraMap A' P a')) β) := by
  let t := q.map (algebraMap P F)
  let s := sE.map (algebraMap E D)
  have : t.IsPrime := isPrime_map_algebraMap_of_notMem β q hβq
  have : t.LiesOver p' := liesOver_map_algebraMap_of_notMem β p' q hβq
  have : s.IsPrime := isPrime_map_algebraMap_of_notMem y sE hys
  have : s.LiesOver t := liesOver_map_map_of_notMem β y q sE hys
  have : s.LiesOver p' := Ideal.LiesOver.trans s t p'
  let := Localization.AtPrime.algebraOfLiesOver p' t
  let := Localization.AtPrime.algebraOfLiesOver t s
  let := Localization.AtPrime.algebraOfLiesOver p' s
  have hres : IsPurelyInseparable p'.ResidueField s.ResidueField :=
    isPurelyInseparable_residueField_of_surjectiveOnStalks p' (IsScalarTower.toAlgHom A' E D)
      (RingHom.surjectiveOnStalks_of_isLocalization (Submonoid.powers y) _) sE _
      (under_map_algebraMap_of_notMem y sE hys).symm hcres
  exact exists_notMem_forall_dvd_subordinateFactor_of_etale_pair p' β hβ y t s
    (forall_eq_map_of_forall_eq_away β p' hbuniq q hβq)
    (forall_eq_of_forall_eq_away y p' hcuniq) hres

/-- Let `P` be finite over `A'` and `E` étale over `P`, and let `β ∈ P` and `γ ∈ E` be idempotents
such that `P[1/β]` and `E[1/γ]` are finite over `A'` with at most one prime over `p'`, the latter
with purely inseparable residue field. If a prime of `E` without `γ` lies over a prime of `P`
without `β`, then the factor of `P[1/a]` at `β` is an algebra over `E`, for some `a ∉ p'` and its
multiples. -/
private theorem exists_notMem_forall_dvd_subordinateFactor
    {A' P E : Type u} [CommRing A'] [CommRing P] [CommRing E]
    [Algebra A' P] [Algebra A' E] [Algebra P E] [IsScalarTower A' P E]
    [Algebra.Etale P E]
    (p' : Ideal A') [p'.IsPrime]
    {β : P} (hβ : IsIdempotentElem β) [Module.Finite A' (Localization.Away β)]
    {γ : E} (hγ : IsIdempotentElem γ) [Module.Finite A' (Localization.Away γ)]
    (q : Ideal P) [q.IsPrime] [q.LiesOver p'] (hβq : β ∉ q)
    (sE : Ideal E) [sE.IsPrime] [sE.LiesOver q] [sE.LiesOver p'] (hγs : γ ∉ sE)
    (hbuniq : ∀ q₁ q₂ : Ideal P, q₁.IsPrime → q₂.IsPrime → q₁.LiesOver p' → q₂.LiesOver p' →
      β ∉ q₁ → β ∉ q₂ → q₁ = q₂)
    (hcuniq : ∀ u₁ u₂ : Ideal E, u₁.IsPrime → u₂.IsPrime → u₁.LiesOver p' → u₂.LiesOver p' →
      γ ∉ u₁ → γ ∉ u₂ → u₁ = u₂)
    (hcres : letI := Localization.AtPrime.algebraOfLiesOver p' sE
      IsPurelyInseparable p'.ResidueField sE.ResidueField) :
    ∃ a ∉ p', ∀ a' : A', a ∣ a' →
      SubordinateFactor P E (Localization.Away (algebraMap A' P a'))
        (algebraMap P (Localization.Away (algebraMap A' P a')) β) := by
  have hunit : IsUnit (algebraMap P (Localization.Away (γ * algebraMap P E β)) β) := by
    rw [IsScalarTower.algebraMap_apply P E (Localization.Away (γ * algebraMap P E β))]
    exact IsLocalization.Away.isUnit_of_dvd _ (dvd_mul_left (algebraMap P E β) γ)
  let : Algebra (Localization.Away β) (Localization.Away (γ * algebraMap P E β)) :=
    awayAlgebraOfIsUnit β hunit
  have : IsScalarTower P (Localization.Away β) (Localization.Away (γ * algebraMap P E β)) :=
    isScalarTower_awayAlgebraOfIsUnit β hunit
  have : IsScalarTower A' (Localization.Away β) (Localization.Away (γ * algebraMap P E β)) :=
    .to₁₃₄ A' P _ _
  have : Module.Finite A' (Localization.Away (γ * algebraMap P E β)) :=
    moduleFinite_away_mul_of_isIdempotentElem hγ (hβ.map _)
  have : Module.Finite (Localization.Away β) (Localization.Away (γ * algebraMap P E β)) :=
    moduleFinite_of_moduleFinite_base A' _ _
  exact exists_notMem_forall_dvd_subordinateFactor_of_away (F := Localization.Away β)
    (D := Localization.Away (γ * algebraMap P E β)) p' hβ (γ * algebraMap P E β) q hβq sE
    (fun hm ↦ (‹sE.IsPrime›.mem_or_mem hm).elim hγs (notMem_algebraMap_of_liesOver q sE hβq))
    hbuniq (fun u₁ u₂ h₁ h₂ o₁ o₂ n₁ n₂ ↦ hcuniq u₁ u₂ h₁ h₂ o₁ o₂
      (fun hm ↦ n₁ (Ideal.mul_mem_right _ _ hm)) fun hm ↦ n₂ (Ideal.mul_mem_right _ _ hm)) hcres

end PerIndex

section Main

open Classical in
/-- Let `P` be finite over `A'` and `E` étale over `P` with surjective `Spec E ⟶ Spec P`, with
idempotents `b i` and `c i` as in `exists_etale_completeOrthogonalIdempotents_tensorBaseChange`.
Then `P[1/a]` is a finite product of algebras over `E`, for some `a ∉ p'`. -/
theorem exists_away_algEquiv_pi_of_completeOrthogonalIdempotents
    {A' P E : Type u} [CommRing A'] [CommRing P] [CommRing E]
    [Algebra A' P] [Algebra A' E] [Algebra P E] [IsScalarTower A' P E]
    [Module.Finite A' P] [Algebra.Etale P E]
    (hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap P E)))
    (p' : Ideal A') [p'.IsPrime] {n : ℕ} (b : Fin (n + 1) → P) (c : Fin (n + 1) → E)
    (hb : CompleteOrthogonalIdempotents b) (hc : CompleteOrthogonalIdempotents c)
    (hbfin : ∀ i : Fin n, Module.Finite A' (Localization.Away (b i.castSucc)))
    (hbuniq : ∀ (i : Fin n) (q₁ q₂ : Ideal P), ∀ _ : q₁.IsPrime, ∀ _ : q₂.IsPrime,
      q₁.LiesOver p' → q₂.LiesOver p' → b i.castSucc ∉ q₁ → b i.castSucc ∉ q₂ → q₁ = q₂)
    (hblast : ∀ q : Ideal P, ∀ _ : q.IsPrime, q.LiesOver p' → b (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q)
    (hcfin : ∀ i : Fin n, Module.Finite A' (Localization.Away (c i.castSucc)))
    (hcuniq : ∀ (i : Fin n) (q₁ q₂ : Ideal E), ∀ _ : q₁.IsPrime, ∀ _ : q₂.IsPrime,
      q₁.LiesOver p' → q₂.LiesOver p' → c i.castSucc ∉ q₁ → c i.castSucc ∉ q₂ → q₁ = q₂)
    (hcres : ∀ (i : Fin n) (q : Ideal E), ∀ _ : q.IsPrime, ∀ _ : q.LiesOver p',
      c i.castSucc ∉ q →
      letI := Localization.AtPrime.algebraOfLiesOver p' q
      IsPurelyInseparable p'.ResidueField q.ResidueField)
    (hclast : ∀ q : Ideal E, ∀ _ : q.IsPrime, q.LiesOver p' → c (Fin.last n) ∉ q →
      ¬ Algebra.QuasiFiniteAt A' q) :
    ∃ a ∉ p', ∃ (L : Type u) (_ : Finite L) (F : L → Type u) (_ : ∀ l, CommRing (F l))
      (_ : ∀ l, Algebra P (F l)) (_ : ∀ l, Algebra E (F l))
      (_ : ∀ l, IsScalarTower P E (F l)),
      Nonempty (Localization.Away (algebraMap A' P a) ≃ₐ[P] (∀ l, F l)) := by
  have hper : ∀ l : {i : Fin n // ∃ q : Ideal P, ∃ _ : q.IsPrime,
        q.LiesOver p' ∧ b i.castSucc ∉ q},
      ∃ a ∉ p', ∀ a' : A', a ∣ a' →
        SubordinateFactor P E (Localization.Away (algebraMap A' P a'))
          (algebraMap P (Localization.Away (algebraMap A' P a')) (b l.1.castSucc)) := by
    intro l
    obtain ⟨q, _, _, hbq⟩ := l.2
    obtain ⟨sE, hsEp, _, j, hjs⟩ := exists_liesOver_notMem_castSucc p' hc hclast hsurj q
    have : sE.LiesOver p' := Ideal.LiesOver.trans sE q p'
    have := hbfin l.1
    have := hcfin j
    exact exists_notMem_forall_dvd_subordinateFactor p' (hb.idem _) (hc.idem _) q hbq sE hjs
      (hbuniq l.1) (hcuniq j) (hcres j sE hsEp ‹_› hjs)
  obtain ⟨a₁, ha₁, hfam⟩ :=
    exists_notMem_forall_dvd_completeOrthogonalIdempotents_liesOver p' hb hblast
  obtain ⟨a₂, ha₂, hsub⟩ := exists_notMem_forall_dvd_of_forall_exists p' _ hper
  choose G hGring hGalgP hGalgE hGtower hGequiv using hsub (a₁ * a₂) (dvd_mul_left a₂ a₁)
  let instGring := hGring
  let instGalgP := hGalgP
  let instGalgE := hGalgE
  let instGtower := hGtower
  refine ⟨a₁ * a₂, fun hmem ↦ (‹p'.IsPrime›.mem_or_mem hmem).elim ha₁ ha₂,
    ULift.{u} {i : Fin n // ∃ q : Ideal P, ∃ _ : q.IsPrime, q.LiesOver p' ∧ b i.castSucc ∉ q},
    inferInstance, fun l ↦ G l.down, fun l ↦ hGring l.down, fun l ↦ hGalgP l.down,
    fun l ↦ hGalgE l.down, fun l ↦ hGtower l.down, ⟨?_⟩⟩
  exact ((completeOrthogonalIdempotentsAlgEquivPi (A := P)
      (hfam (a₁ * a₂) (dvd_mul_right a₁ a₂))).trans
    (AlgEquiv.piCongrRight fun l ↦ (hGequiv l).some)).trans (piULiftAlgEquiv P G)

end Main

end DCAG.EtaleCohomology
