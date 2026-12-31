/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/Height.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Unramified.LocalStructure

/-!
# Étale ring maps preserve heights of primes

## Main results

* `Ideal.height_le_height_of_liesOver_of_hasGoingDown`: `p.height ≤ q.height` for `q` over `p`, if
  `A → B` satisfies going down.
* `Ideal.height_le_height_of_liesOver_of_etale`: `q.height ≤ p.height`, if `A → B` is étale.
* `RingHom.Etale.height_eq_height`, `RingHom.Etale.ringKrullDim_localization_atPrime_eq`: the
  heights and the dimensions of the local rings agree.

## References

* [Stacks Project, Tag 07QP](https://stacks.math.columbia.edu/tag/07QP)
-/

@[expose] public section

/-- If the prime `q` of `B` lies over the prime `p` of `A` and `A → B` satisfies going down, then
`p.height ≤ q.height`. -/
theorem Ideal.height_le_height_of_liesOver_of_hasGoingDown {A B : Type*} [CommRing A]
    [CommRing B] [Algebra A B] [Algebra.HasGoingDown A B] (p : Ideal A) (q : Ideal B)
    [hp : p.IsPrime] [hq : q.IsPrime] [q.LiesOver p] : p.height ≤ q.height := by
  rw [(⟨p, hp⟩ : PrimeSpectrum A).height_eq_orderHeight,
      (⟨q, hq⟩ : PrimeSpectrum B).height_eq_orderHeight]
  apply Order.height_le
  intro s hs
  have : q.LiesOver s.last.asIdeal := by rwa [hs]
  obtain ⟨t, hlen, hlast, -⟩ := Ideal.exists_ltSeries_of_hasGoingDown s q
  exact hlen ▸ Order.length_le_height hlast.le

/-- If `A → B` is étale and the prime `q` of `B` lies over the prime `p` of `A`, then
`q.height ≤ p.height`. -/
theorem Ideal.height_le_height_of_liesOver_of_etale {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.Etale A B] (p : Ideal A) (q : Ideal B) [hp : p.IsPrime]
    [hq : q.IsPrime] [q.LiesOver p] : q.height ≤ p.height := by
  rw [(⟨q, hq⟩ : PrimeSpectrum B).height_eq_orderHeight,
      (⟨p, hp⟩ : PrimeSpectrum A).height_eq_orderHeight]
  apply Order.height_le
  intro s hs
  have hstep : ∀ i : Fin s.length, PrimeSpectrum.comap (algebraMap A B) (s.toFun i.castSucc) <
      PrimeSpectrum.comap (algebraMap A B) (s.toFun i.succ) := fun i ↦ by
    have hlt : s.toFun i.castSucc < s.toFun i.succ := s.step i
    exact lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun heq ↦ hlt.ne <| PrimeSpectrum.ext <|
      Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) _ _ hlt.le
        (congrArg PrimeSpectrum.asIdeal heq)
  let t : LTSeries (PrimeSpectrum A) :=
    ⟨s.length, fun i ↦ PrimeSpectrum.comap (algebraMap A B) (s.toFun i), hstep⟩
  have hlast : t.last = (⟨p, hp⟩ : PrimeSpectrum A) := PrimeSpectrum.ext <|
    (congrArg (fun x : PrimeSpectrum B ↦ (x.comap (algebraMap A B)).asIdeal) hs).trans
      (Ideal.LiesOver.over (p := p) (P := q)).symm
  exact Order.length_le_height hlast.le

/-- For an étale ring map `f : A →+* B` and a prime `q` of `B` over the prime `p` of `A`, the
heights of `p` and `q` agree. -/
theorem RingHom.Etale.height_eq_height {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.Etale) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] (hlo : p = q.comap f) :
    p.height = q.height := by
  let := f.toAlgebra
  have : Algebra.Etale A B := hf
  have : Algebra.HasGoingDown A B := Algebra.HasGoingDown.of_flat
  have : q.LiesOver p := ⟨hlo⟩
  exact le_antisymm (Ideal.height_le_height_of_liesOver_of_hasGoingDown p q)
    (Ideal.height_le_height_of_liesOver_of_etale p q)

/-- For an étale ring map `f : A →+* B` and a prime `q` of `B` over the prime `p` of `A`, the local
rings `A_p` and `B_q` have the same Krull dimension. -/
@[stacks 07QP]
theorem RingHom.Etale.ringKrullDim_localization_atPrime_eq {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} (hf : f.Etale) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (hlo : p = q.comap f) :
    ringKrullDim (Localization.AtPrime p) = ringKrullDim (Localization.AtPrime q) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p),
      IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      RingHom.Etale.height_eq_height hf p q hlo]

attribute [stacks 0AGY "Lemma 07QP of the section"]
  RingHom.Etale.ringKrullDim_localization_atPrime_eq
