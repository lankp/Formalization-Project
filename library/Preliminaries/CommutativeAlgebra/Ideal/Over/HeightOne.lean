/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Ideal/Over/HeightOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.IntermediateRingNoetherian
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
import Preliminaries.CommutativeAlgebra.Artinian.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Primes over a ring of dimension one

## Main results

* `Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient`: let `R` be a Noetherian domain
  of dimension `≤ 1`, `L` a finite extension of its fraction field and `S` an `R`-algebra with
  fraction field `L`. Over a maximal ideal `m` of `R` lie finitely many primes of `S`, all maximal
  with finite residue field extension, and `S ⧸ mS` is finite over `R ⧸ m`.
* `IsLocalRing.finite_residueField_of_isFractionRing_quotient`: let `A → B` be a local homomorphism
  of local rings with `A` Noetherian of dimension `≤ 1`. If `κ(q)` is finite over `κ(p)` for a prime
  `q` of `B` over a prime `p` of `A`, then the residue field of `B` is finite over that of `A`; here
  `κ(p)` and `κ(q)` are any fraction fields of `A ⧸ p` and `B ⧸ q`.
* `IsLocalRing.finite_residueField_of_finite_residueField_liesOver`: the same with
  `Ideal.ResidueField`.
* `IsLocalRing.finite_residueField_of_quasiFiniteAt`: the same if `B` is quasi-finite over `A` at
  `q`.

## References

* [Stacks Project, Tag 031F](https://stacks.math.columbia.edu/tag/031F)
-/

@[expose] public section

section

@[expose] public section

end

end

namespace DCAG.PrimesOver.KrullAkizuki

open Pointwise

/-- A further quotient of a quotient that is finite over the base is finite over the base. -/
private lemma module_finite_quotient_of_le {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {I J : Ideal S} (h : I ≤ J) [Module.Finite R (S ⧸ I)] : Module.Finite R (S ⧸ J) :=
  Module.Finite.of_surjective (Ideal.Quotient.factorₐ R h).toLinearMap
    (Ideal.Quotient.factor_surjective h)

/-- If `R` is a field with fraction field `K`, then an `R`-module which embeds `R`-linearly in a
finite-dimensional `K`-vector space is a finite `R`-module.

This is the degenerate case `m = ⊥` of Stacks 031F: a Noetherian domain of Krull dimension at
most one may be a field, and then the length argument has no nonzero `x ∈ m` to run with. -/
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

/-- **Stacks 00PE, applied to an embedding of `S` in a finite-dimensional `K`-vector space.** If
`R` is a Noetherian domain of Krull dimension at most one with fraction field `K`, and the
`R`-algebra `S` embeds `R`-linearly in a finite-dimensional `K`-vector space `V`, then `S/xS` is
a finite `R`-module for every nonzero `x : R`. -/
private lemma module_finite_quotient_span_singleton (R S K V : Type*) [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [Ring.KrullDimLE 1 R] [CommRing S] [Algebra R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module R V] [IsScalarTower R K V]
    (f : S →ₗ[R] V) (hf : Function.Injective f) {x : R} (hx : x ≠ 0) :
    Module.Finite R (S ⧸ Ideal.span {algebraMap R S x}) := by
  -- The length bound `length_R (M/xM) ≤ finrank K V · length_R (R/xR)` for `M = range f`, whose
  -- right-hand side is finite because `x` is a nonzerodivisor.
  have hlen : IsFiniteLength R (QuotSMulTop x (LinearMap.range f)) := by
    rw [← Module.length_ne_top_iff]
    refine ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _) ?_)
      (length_quotient_smul_le_finrank_mul R K (LinearMap.range f) hx)
    exact Module.length_ne_top_iff.mpr
      (isFiniteLength_quotient_span_singleton R (mem_nonZeroDivisors_of_ne_zero hx))
  have : IsNoetherian R (QuotSMulTop x S) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp
      ((QuotSMulTop.congr x (LinearEquiv.ofInjective f hf).symm).isFiniteLength hlen)).1
  have : Module.Finite R (QuotSMulTop x S) := ⟨IsNoetherian.noetherian ⊤⟩
  -- As an `R`-submodule of `S`, the ideal `xS` is `x • ⊤`.
  have hxS : (x • ⊤ : Submodule R S)
      = Submodule.restrictScalars R (Ideal.span {algebraMap R S x}) := by
    rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_top_eq_map, Ideal.map_span,
      Set.image_singleton]
  exact Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ hxS).trans
    (Submodule.Quotient.restrictScalarsEquiv R (Ideal.span {algebraMap R S x})))

/-- **The fibre of Stacks 031F.** If `R` is a Noetherian domain of Krull dimension at most one
with fraction field `K`, the `R`-algebra `S` embeds `R`-linearly in a finite-dimensional
`K`-vector space `V`, and `m` is a maximal ideal of `R`, then the fibre ring `S/mS` is a finite
`R`-module.

For `m ≠ ⊥` this is the length bound applied to a nonzero `x ∈ m`, since `S/mS` is a quotient of
`S/xS`; for `m = ⊥` the ring `R` is a field and already `S` is finite over `R`. -/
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
  refine Set.Finite.subset (Set.finite_range fun p : PrimeSpectrum (S ⧸ J) =>
    p.asIdeal.comap (Ideal.Quotient.mk J)) fun n hn => ?_
  have := hn.1
  exact ⟨⟨n.map (Ideal.Quotient.mk J), Ideal.isPrime_map_quotientMk_of_isPrime (hJ n hn)⟩,
    Ideal.comap_map_mk (hJ n hn)⟩

/-- Let `R` be a Noetherian domain of Krull dimension at most one with fraction field `K`, let
`L/K` be a finite field extension, and let `S` be a domain with fraction field `L` which is an
`R`-algebra compatibly with `K ⊆ L`. Then, for every maximal ideal `m` of `R`, every prime `n` of
`S` lying over `m` is maximal, only finitely many primes of `S` lie over `m`, each residue field
extension `κ(n)/κ(m)` is finite, and moreover `S/mS` is a finite-dimensional `κ(m)`-vector
space. -/
@[stacks 031F "The three assertions of the tag, for an arbitrary maximal ideal `m` of a Noetherian
domain with `Ring.KrullDimLE 1` rather than for the maximal ideal of a local ring of dimension
one, together with the finite-dimensionality of `S/mS` over `κ(m)` from which the author's proof
deduces them."]
public theorem _root_.Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient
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
  have hle : ∀ n : Ideal S, n.LiesOver m → m.map (algebraMap R S) ≤ n := fun n hn =>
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
    finite_dimensional_algebra_is_artinian (R ⧸ m) _
  refine ⟨fun n _ _ => ?_, finite_primesOver_of_le m _ fun n hn => hle n hn.2, hres, hfin⟩
  -- `S/n` is an Artinian domain, hence a field.
  have := hres n
  have : IsArtinianRing (S ⧸ n) := finite_dimensional_algebra_is_artinian (R ⧸ m) _
  exact Ideal.Quotient.maximal_of_isField n (IsArtinianRing.isField_of_isDomain _)

end DCAG.PrimesOver.KrullAkizuki

namespace Ideal

end Ideal

namespace IsLocalRing

/-- **Krull–Akizuki, local residue field form.** Let `A` be a Noetherian local ring of Krull
dimension at most one and let `B` be a local `A`-algebra whose structure map is a local
homomorphism. Let `q` be a prime of `B` lying over a prime `p` of `A`, and let `K` and `L` be
fraction fields of `A ⧸ p` and of `B ⧸ q`, that is, the residue fields `κ(p)` and `κ(q)`, with
`L` finite over `K`. Then the residue field of `B` is finite over the residue field of `A`. -/
public theorem finite_residueField_of_isFractionRing_quotient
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
    refine ⟨Ideal.ext fun a => ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.mem_quotient_iff_mem hpm, Ideal.mem_comap,
      Ideal.Quotient.algebraMap_mk_of_liesOver, Ideal.mem_quotient_iff_mem hqm,
      ← Ideal.mem_comap, ← Ideal.under_def,
      ((maximalIdeal B).over_def (maximalIdeal A)).symm]
  have := (Ideal.isMaximal_and_finite_primesOver_and_module_finite_quotient (A ⧸ p) (B ⧸ q) K L
    ((maximalIdeal A).map (Ideal.Quotient.mk p))).2.2.1
    ((maximalIdeal B).map (Ideal.Quotient.mk q))
  refine Module.Finite.of_equiv_equiv (DoubleQuot.quotQuotEquivQuotOfLE hpm)
    (DoubleQuot.quotQuotEquivQuotOfLE hqm) (RingHom.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [RingHom.coe_comp, Function.comp_apply]
  rfl

/-- **Krull–Akizuki, local residue field form.** Let `A` be a Noetherian local ring of Krull
dimension at most one and let `B` be a local `A`-algebra whose structure map is a local
homomorphism. If `q` is a prime of `B` lying over a prime `p` of `A` and `κ(q)` is finite over
`κ(p)`, then the residue field of `B` is finite over the residue field of `A`. -/
public theorem finite_residueField_of_finite_residueField_liesOver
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
    refine IsScalarTower.of_algebraMap_eq fun a => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    change algebraMap p.ResidueField q.ResidueField
        (algebraMap (A ⧸ p) p.ResidueField (Ideal.Quotient.mk p a)) = _
    rw [Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply A
      p.ResidueField q.ResidueField, Ideal.Quotient.algebraMap_mk_of_liesOver,
      Ideal.algebraMap_quotient_residueField_mk, ← IsScalarTower.algebraMap_apply A B]
  exact finite_residueField_of_isFractionRing_quotient p q p.ResidueField q.ResidueField hdim

/-- **Krull–Akizuki, local quasi-finiteness form.** Let `A` be a Noetherian local ring of Krull
dimension at most one and let `B` be a local `A`-algebra whose structure map is a local
homomorphism. If `B` is quasi-finite over `A` at some prime `q` of `B`, then the residue field
of `B` is finite over the residue field of `A`. -/
public theorem finite_residueField_of_quasiFiniteAt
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
