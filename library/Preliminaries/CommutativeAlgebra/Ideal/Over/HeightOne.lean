/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/Over/HeightOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.IntermediateRingNoetherian

/-!
# Primes over a ring of dimension one

## Main results

* `Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient`: finiteness of the fibres of
  the spectrum over a Noetherian domain of dimension `≤ 1` (Krull–Akizuki).
* `IsLocalRing.finite_residueField_of_isFractionRing_quotient`,
  `IsLocalRing.finite_residueField_of_finite_residueField_liesOver`,
  `IsLocalRing.finite_residueField_of_quasiFiniteAt`: let `A → B` be a local homomorphism of local
  rings with `A` Noetherian of dimension `≤ 1`. If `κ(q)` is finite over `κ(p)` for some prime `q`
  of `B` over `p`, then the residue field of `B` is finite over that of `A`.

## References

* [Stacks Project, Tag 031F](https://stacks.math.columbia.edu/tag/031F)
-/

@[expose] public section

namespace DCAG.PrimesOver.KrullAkizuki

open Pointwise

/-- A further quotient of a quotient that is finite over the base is finite over the base. -/
private lemma module_finite_quotient_of_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I J : Ideal S} (h : I ≤ J) [Module.Finite R (S ⧸ I)] : Module.Finite R (S ⧸ J) :=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ R h).toLinearMap
    (Ideal.Quotient.factor_surjective h)

/-- If `R` is a field, then an `R`-module that embeds into a finite-dimensional vector space over a
field of fractions of `R` is finite. -/
private lemma module_finite_of_isField (R K V N : Type*) [CommRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module R V] [IsScalarTower R K V]
    [AddCommGroup N] [Module R N] (hR : IsField R)
    (f : N →ₗ[R] V) (hf : Function.Injective f) : Module.Finite R N := by
  let _ : Field R := hR.toField
  -- `R → K` is onto, since every nonzero element of `R` is already invertible.
  have : Module.Finite R K := Module.Finite.of_surjective (Algebra.linearMap R K)
    (IsField.localization_map_bijective zero_notMem_nonZeroDivisors hR).surjective
  have : Module.Finite R V := Module.Finite.trans K V
  exact Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm

/-- Let `R` be a Noetherian domain of dimension `≤ 1` with field of fractions `K`, and let the
`R`-algebra `S` embed into a finite-dimensional `K`-vector space. Then `S ⧸ mS` is finite over `R`
for every maximal ideal `m`. -/
private lemma module_finite_quotient_map (R S K V : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [CommRing S] [Algebra R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module R V] [IsScalarTower R K V]
    (f : S →ₗ[R] V) (hf : Function.Injective f) (m : Ideal R) [m.IsMaximal] :
    Module.Finite R (S ⧸ m.map (algebraMap R S)) := by
  rcases eq_or_ne m ⊥ with rfl | hm
  · have := module_finite_of_isField R K V S (Ring.isField_iff_maximal_bot.mpr ‹_›) f hf
    exact Module.Finite.quotient R _
  · obtain ⟨x, hxm, hx⟩ := (Submodule.ne_bot_iff m).mp hm
    have := module_finite_quotient_span_singleton R S K V f hf hx
    exact module_finite_quotient_of_le
      ((Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_map_of_mem _ hxm))

/-- If the fibre ring `S/J` has finitely many primes and every prime of `S` lying over `m`
contains `J`, then only finitely many primes of `S` lie over `m`: such a prime is the contraction
of its image in `S/J`. -/
private lemma finite_primesOver_of_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (m : Ideal R) (J : Ideal S) [Finite (PrimeSpectrum (S ⧸ J))]
    (hJ : ∀ n ∈ m.primesOver S, J ≤ n) : (m.primesOver S).Finite := by
  refine Set.Finite.subset (Set.finite_range fun p : PrimeSpectrum (S ⧸ J) ↦
    p.asIdeal.comap (Ideal.Quotient.mk J)) fun n hn ↦ ?_
  have := hn.1
  exact ⟨⟨n.map (Ideal.Quotient.mk J), Ideal.isPrime_map_quotientMk_of_isPrime (hJ n hn)⟩,
    Ideal.comap_map_mk (hJ n hn)⟩

/-- Let `R` be a Noetherian domain of dimension `≤ 1` with field of fractions `K`, `L/K` a finite
extension, and `S` an `R`-algebra with field of fractions `L`. Let `m` be a maximal ideal of `R`.
Then the primes of `S` over `m` are maximal and finite in number, their residue fields are finite
over `κ(m)`, and `S ⧸ mS` is finite over `κ(m)`. -/
@[stacks 031F]
theorem _root_.Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient
    (R S K L : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
    [CommRing S] [IsDomain S] [Algebra R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra S L] [IsFractionRing S L]
    [Algebra K L] [FiniteDimensional K L] [Algebra R L] [IsScalarTower R K L]
    [IsScalarTower R S L] (m : Ideal R) [m.IsMaximal] :
    (∀ (n : Ideal S) [n.IsPrime] [n.LiesOver m], n.IsMaximal) ∧
      (m.primesOver S).Finite ∧
      (∀ (n : Ideal S) [n.IsPrime] [n.LiesOver m], Module.Finite (R ⧸ m) (S ⧸ n)) ∧
      Module.Finite (R ⧸ m) (S ⧸ m.map (algebraMap R S)) := by
  -- Every prime of `S` lying over `m` contains `mS`.
  have hle : ∀ n : Ideal S, n.LiesOver m → m.map (algebraMap R S) ≤ n := fun n hn ↦
    Ideal.map_le_iff_le_comap.mpr hn.over.le
  have hfibre : Module.Finite R (S ⧸ m.map (algebraMap R S)) :=
    module_finite_quotient_map R S K L (IsScalarTower.toAlgHom R S L).toLinearMap
      (IsFractionRing.injective S L) m
  -- `S/mS` and each `S/n` are finite-dimensional `κ(m)`-algebras, hence Artinian rings.
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  have hres : ∀ (n : Ideal S) [n.IsPrime] [n.LiesOver m], Module.Finite (R ⧸ m) (S ⧸ n) := by
    intro n _ hn
    have := module_finite_quotient_of_le (R := R) (hle n hn)
    exact Module.Finite.of_restrictScalars_finite R (R ⧸ m) (S ⧸ n)
  have hfin : Module.Finite (R ⧸ m) (S ⧸ m.map (algebraMap R S)) :=
    Module.Finite.of_restrictScalars_finite R (R ⧸ m) _
  have : IsArtinianRing (S ⧸ m.map (algebraMap R S)) :=
    IsArtinianRing.of_finite (R ⧸ m) _
  refine ⟨fun n _ _ ↦ ?_, finite_primesOver_of_le m _ fun n hn ↦ hle n hn.2, hres, hfin⟩
  -- `S/n` is an Artinian domain, hence a field.
  have := hres n
  have : IsArtinianRing (S ⧸ n) := IsArtinianRing.of_finite (R ⧸ m) _
  exact Ideal.Quotient.maximal_of_isField n (IsArtinianRing.isField_of_isDomain _)

end DCAG.PrimesOver.KrullAkizuki

namespace IsLocalRing

/-- Let `A` be a Noetherian local ring of dimension `≤ 1` and `A → B` a local homomorphism of local
rings. Let `q` be a prime of `B` over `p`, and `K` and `L` fields of fractions of `A ⧸ p` and
`B ⧸ q`. If `L` is finite over `K`, then the residue field of `B` is finite over that of `A`. -/
theorem finite_residueField_of_isFractionRing_quotient
    {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    (K L : Type*) [Field K] [Field L]
    [Algebra (A ⧸ p) K] [IsFractionRing (A ⧸ p) K]
    [Algebra (B ⧸ q) L] [IsFractionRing (B ⧸ q) L]
    [Algebra K L] [Algebra (A ⧸ p) L] [IsScalarTower (A ⧸ p) K L]
    [IsScalarTower (A ⧸ p) (B ⧸ q) L] [Module.Finite K L]
    (hdim : ringKrullDim A ≤ 1) :
    Module.Finite (ResidueField A) (ResidueField B) := by
  have hpm : p ≤ maximalIdeal A := le_maximalIdeal_of_isPrime p
  have hqm : q ≤ maximalIdeal B := le_maximalIdeal_of_isPrime q
  have hkd : Ring.KrullDimLE 1 (A ⧸ p) :=
    Ring.krullDimLE_iff.mpr ((ringKrullDim_quotient_le p).trans (by exact_mod_cast hdim))
  have hm : ((maximalIdeal A).map (Ideal.Quotient.mk p)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le hpm)
  have hn : ((maximalIdeal B).map (Ideal.Quotient.mk q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (Ideal.mk_ker.trans_le hqm)
  have hlo : ((maximalIdeal B).map (Ideal.Quotient.mk q)).LiesOver
      ((maximalIdeal A).map (Ideal.Quotient.mk p)) := by
    refine ⟨Ideal.ext fun a ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.mem_quotient_iff_mem hpm, Ideal.mem_comap,
      Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.mem_quotient_iff_mem hqm,
      ← Ideal.mem_comap, ← Ideal.under_def,
      ((maximalIdeal B).over_def (maximalIdeal A)).symm]
  have := (Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient (A ⧸ p) (B ⧸ q) K L
    ((maximalIdeal A).map (Ideal.Quotient.mk p))).2.2.1
    ((maximalIdeal B).map (Ideal.Quotient.mk q))
  refine Module.Finite.of_equiv_equiv (DoubleQuot.quotQuotEquivQuotOfLE hpm)
    (DoubleQuot.quotQuotEquivQuotOfLE hqm) (RingHom.ext fun a ↦ ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rfl

/-- Let `A` be a Noetherian local ring of dimension `≤ 1` and `A → B` a local homomorphism of local
rings. If `κ(q)` is finite over `κ(p)` for some prime `q` of `B` over `p`, then the residue field of
`B` is finite over that of `A`. -/
theorem finite_residueField_of_finite_residueField_liesOver
    {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q)]
    [Module.Finite p.ResidueField q.ResidueField]
    (hdim : ringKrullDim A ≤ 1) :
    Module.Finite (ResidueField A) (ResidueField B) := by
  let _ : Algebra (A ⧸ p) q.ResidueField :=
    ((algebraMap p.ResidueField q.ResidueField).comp
      (algebraMap (A ⧸ p) p.ResidueField)).toAlgebra
  have _ : IsScalarTower (A ⧸ p) p.ResidueField q.ResidueField :=
    IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsScalarTower (A ⧸ p) (B ⧸ q) q.ResidueField := by
    refine IsScalarTower.of_algebraMap_eq fun a ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change algebraMap p.ResidueField q.ResidueField
        (algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p a)) = _
    rw [Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply A
      p.ResidueField q.ResidueField, Ideal.Quotient.algebraMap_mk_of_liesOver,
      Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply A B]
  exact finite_residueField_of_isFractionRing_quotient p q p.ResidueField q.ResidueField hdim

/-- Let `A` be a Noetherian local ring of dimension `≤ 1` and `A → B` a local homomorphism of local
rings. If `B` is quasi-finite over `A` at some prime, then the residue field of `B` is finite over
that of `A`. -/
theorem finite_residueField_of_quasiFiniteAt
    {A B : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
    (q : Ideal B) [q.IsPrime] [Algebra.QuasiFiniteAt A q]
    (hdim : ringKrullDim A ≤ 1) :
    Module.Finite (ResidueField A) (ResidueField B) := by
  let _ := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  have _ : IsScalarTower A (Localization.AtPrime (q.under A)) (Localization.AtPrime q) :=
    inferInstance
  exact finite_residueField_of_finite_residueField_liesOver (q.under A) q hdim

end IsLocalRing
