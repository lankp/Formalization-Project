/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Syntomic/SplittingExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection

/-!
# Splitting a monic polynomial

## Main results

* `Polynomial.Monic.exists_finite_free_faithfullyFlat_syntomic_map_eq_prod_X_sub_C`: a monic
  polynomial over `A` is a product of linear factors over an `A`-algebra that is finite free,
  faithfully flat and syntomic.

## References

* [Stacks Project, Tag 00SL](https://stacks.math.columbia.edu/tag/00SL)
* [Stacks Project, Tag 00SP](https://stacks.math.columbia.edu/tag/00SP)
* [Stacks Project, Tag 03HS](https://stacks.math.columbia.edu/tag/03HS)
-/

@[expose] public section

universe u

namespace DCAG.Syntomic.SplittingAlgebra

open Polynomial

/-- `n = m + 1` monic linear factors indexed by `Fin.cons a v` are the factor `x - a` times the
`m` factors indexed by `v`; this is `Fin.prod_univ_succ` transported along `n = m + 1`. -/
private lemma prod_X_sub_C_cons {R : Type*} [CommRing R] {n m : ℕ} (hn : n = m + 1) (a : R)
    (v : Fin m → R) :
    ∏ i : Fin n, (X - C (Fin.cons (α := fun _ => R) a v (finCongr hn i))) =
      (X - C a) * ∏ i, (X - C (v i)) := by
  subst hn; simp [Fin.prod_univ_succ]

/-- A monic polynomial with a root `b` in a nontrivial ring splits off the factor `x - b`: it is
`(x - b) q` with `q` monic of degree one less. -/
private lemma exists_monic_eq_X_sub_C_mul_of_isRoot {B : Type*} [CommRing B] [Nontrivial B]
    {P : B[X]} (hP : P.Monic) {b : B} (hb : P.IsRoot b) :
    ∃ q : B[X], q.Monic ∧ P.natDegree = q.natDegree + 1 ∧ P = (X - C b) * q := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hb
  have hqm : q.Monic := .of_mul_monic_left (monic_X_sub_C b) (hq ▸ hP)
  refine ⟨q, hqm, ?_, hq⟩
  rw [hq, (monic_X_sub_C b).natDegree_mul hqm, natDegree_X_sub_C, Nat.add_comm]

/-- A presentation `A' = A[x_i, i ∈ ι]/(f_j, j ∈ σ)` of a module-finite algebra with as many
relations as variables is a relative global complete intersection (Definition 00SP): a nonempty
fibre `κ(p) ⊗_A A'` is a finite-dimensional algebra over the field `κ(p)`, hence artinian, hence
of Krull dimension `0 = #ι - #σ`. -/
private lemma isRelativeGlobalCompleteIntersection_of_card_eq {A A' : Type*} [CommRing A]
    [CommRing A'] [Algebra A A'] [Module.Finite A A'] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation A A' ι σ) (h : Nat.card σ = Nat.card ι) :
    P.IsRelativeGlobalCompleteIntersection :=
  ⟨fun p _ _ => by
    have : IsArtinianRing (p.Fiber A') := IsArtinianRing.of_finite p.ResidueField _
    rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance]
    simp [h]⟩

/-- `A'` **has a square presentation** over `A` if it can be written as
`A[x_1, …, x_m]/(f_1, …, f_m)` with as many relations as variables. Together with
`Module.Finite A A'` this is what makes `A → A'` a relative global complete intersection
(Definition 00SP), the fibre dimension being `0 = m - m`. -/
private def HasSquarePresentation (A A' : Type*) [CommRing A] [CommRing A'] [Algebra A A'] :
    Prop :=
  ∃ m : ℕ, Nonempty (Algebra.Presentation A A' (Fin m) (Fin m))

/-- A ring has a square presentation over itself: no variables and no relations. -/
private lemma HasSquarePresentation.refl (A : Type*) [CommRing A] : HasSquarePresentation A A :=
  ⟨0, ⟨(Algebra.Presentation.id A : Algebra.Presentation A A PEmpty.{1} PEmpty.{1}).reindex
    (Equiv.equivPEmpty _) (Equiv.equivPEmpty _)⟩⟩

/-- A tower of two square presentations is a square presentation: variables and relations are
each added by `Algebra.Presentation.comp`. -/
private lemma HasSquarePresentation.trans {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (h₁ : HasSquarePresentation A B) (h₂ : HasSquarePresentation B C) :
    HasSquarePresentation A C := by
  obtain ⟨m, ⟨P⟩⟩ := h₁
  obtain ⟨m', ⟨Q⟩⟩ := h₂
  exact ⟨m' + m, ⟨(Q.comp P).reindex finSumFinEquiv.symm finSumFinEquiv.symm⟩⟩

/-- Adjoining a root of a polynomial is a square presentation: `A[x]/(P)` is presented by the one
variable `x_1` and the one relation `P(x_1)`. -/
private lemma HasSquarePresentation.adjoinRoot {A : Type*} [CommRing A] (P : A[X]) :
    HasSquarePresentation A (AdjoinRoot P) := by
  have e : MvPolynomial (Fin 1) A ≃ₐ[A] A[X] := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  refine ⟨1, ⟨(Algebra.Presentation.naive (v := fun _ : Fin 1 => e.symm P)).ofAlgEquiv
    (Ideal.quotientEquivAlg _ (Ideal.span {P}) e ?_)⟩⟩
  rw [Ideal.map_span]
  simp

/-- An algebra that is finite as a module and has a square presentation is a relative global
complete intersection (Definition 00SP). -/
private lemma HasSquarePresentation.isRelativeGlobalCompleteIntersection {A A' : Type*}
    [CommRing A] [CommRing A'] [Algebra A A'] [Module.Finite A A']
    (h : HasSquarePresentation A A') : Algebra.IsRelativeGlobalCompleteIntersection A A' :=
  have ⟨m, ⟨P⟩⟩ := h
  ⟨m, m, P, isRelativeGlobalCompleteIntersection_of_card_eq P rfl⟩

/-- The extension of 03HS, with syntomicity replaced by the square presentation from which, given
finiteness, it follows. This is the induction: `A' = A` when `P` is a unit, and otherwise
`A ⊂ A[x]/(P) ⊂ A'` with `A'` splitting the complementary factor of `x - β_1`. -/
private lemma exists_aux {A : Type u} [CommRing A] {P : A[X]} (hP : P.Monic) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Module.Finite A A')
      (_ : Module.Free A A') (_ : Module.FaithfullyFlat A A') (β : Fin P.natDegree → A'),
      HasSquarePresentation A A' ∧ P.map (algebraMap A A') = ∏ i, (X - C (β i)) := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing A with | h n IH =>
  by_cases hpu : IsUnit P
  · obtain rfl := hP.eq_one_of_isUnit hpu
    obtain rfl : n = 0 := by simpa using hn.symm
    exact ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun _ => 0, .refl A, by simp⟩
  · have : Nontrivial (AdjoinRoot P) := Ideal.Quotient.nontrivial_iff.mpr (by simpa)
    have := hP.free_adjoinRoot
    have := hP.finite_adjoinRoot
    obtain ⟨q, hqm, hdq, hq⟩ := exists_monic_eq_X_sub_C_mul_of_isRoot
      (hP.map (algebraMap A (AdjoinRoot P))) (b := AdjoinRoot.root P)
      (by rw [AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.isRoot_root P)
    have hdd : n = q.natDegree + 1 := by
      rw [← hn, ← hP.natDegree_map (algebraMap A (AdjoinRoot P)), hdq]
    obtain ⟨A', _, _, _, _, _, β', hpres, hβ'⟩ := IH q.natDegree (by omega) hqm rfl
    algebraize [(algebraMap (AdjoinRoot P) A').comp (algebraMap A (AdjoinRoot P))]
    have : Module.FaithfullyFlat A A' := Module.FaithfullyFlat.trans A (AdjoinRoot P) A'
    refine ⟨A', ‹_›, ‹_›, .trans (AdjoinRoot P) _, .trans (S := AdjoinRoot P) .., ‹_›,
      fun i => Fin.cons (α := fun _ => A')
        (algebraMap (AdjoinRoot P) A' (AdjoinRoot.root P)) β' (finCongr hdd i),
      (HasSquarePresentation.adjoinRoot P).trans hpres, ?_⟩
    rw [prod_X_sub_C_cons hdd, ← hβ', IsScalarTower.algebraMap_eq A (AdjoinRoot P) A',
      ← Polynomial.map_map, hq, Polynomial.map_mul]
    simp

open Polynomial in
/-- **Stacks 03HS.** Let `A` be a ring and let `P ∈ A[x]` be monic. There is a finite free,
faithfully flat, syntomic extension `A ⊂ A'` and elements `β_1, …, β_n ∈ A'`, `n = deg P`, with
`P = ∏ (x - β_i)` in `A'[x]`. The inclusion `A ⊂ A'` is the faithful flatness: it gives
`FaithfulSMul A A'`, hence `algebraMap A A'` injective. -/
@[stacks 03HS "The source's finite free faithfully flat *extension* `A ⊂ A'`: the injectivity of
`algebraMap A A'` is not a conjunct, being `FaithfulSMul.algebraMap_injective` applied to
`Module.FaithfullyFlat A A'`. The splitting is the explicit product over `Fin P.natDegree`, which
names the roots the consumers use and is stronger than `Polynomial.Splits`. Unlike the Mathlib
sibling `Polynomial.Monic.exists_splits_map`, no `Nontrivial A` is assumed and the extension is
also faithfully flat and syntomic (Definition 00SL)."]
public theorem
    _root_.Polynomial.Monic.exists_finite_free_faithfullyFlat_syntomic_map_eq_prod_X_sub_C
    {A : Type u} [CommRing A] {P : A[X]} (hP : P.Monic) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Module.Finite A A')
      (_ : Module.Free A A') (_ : Module.FaithfullyFlat A A') (_ : Algebra.Syntomic A A')
      (β : Fin P.natDegree → A'), P.map (algebraMap A A') = ∏ i, (X - C (β i)) := by
  obtain ⟨A', hring, halg, hfin, hfree, hflat, β, hpres, hβ⟩ := exists_aux hP
  have := hpres.isRelativeGlobalCompleteIntersection
  exact ⟨A', hring, halg, hfin, hfree, hflat,
    Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection A A', β, hβ⟩

end DCAG.Syntomic.SplittingAlgebra

@[expose] public section

end
