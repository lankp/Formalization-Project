/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MorphismsOfSchemes.LocalCompleteIntersection

import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
import Preliminaries.CommutativeAlgebra.Serre.Reduced
import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen

/-!
# Integrality of a scheme which is locally cut out by few equations

Let $Y$ be a scheme locally of finite type over a field and let $V$ be an irreducible open subset
whose local rings are regular.  Suppose that $Y$ has a nonempty open subset of dimension $d$, that
it is covered by open subschemes which are defined in an affine space of dimension $c + d$ by $c$
equations, and that no irreducible component of such a subscheme is disjoint from $V$.  Then $Y$ is
integral of dimension $d$ and a local complete intersection: $V$ is dense, so that $Y$ is
irreducible of dimension $d$; hence the subschemes are complete intersections, so that $Y$ is
Cohen--Macaulay; and a Cohen--Macaulay scheme which is regular at its generic point is reduced.

## Main results

* `IsLocalCompleteIntersection.isReduced`: a local complete intersection which is regular at its
  generic points is reduced.
* `AlgebraicGeometry.isIntegral_of_charts`: integrality of a scheme which is locally cut out by few
  equations.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A21, 02JN and 031R.

## Tags

local complete intersection, integral scheme, Cohen–Macaulay
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A local complete intersection over a field whose local rings at the minimal primes are regular
is reduced [Stacks, Tag 031R]. -/
theorem _root_.IsLocalCompleteIntersection.isReduced {k S : Type*} [Field k] [CommRing S]
    [Algebra k S] (h : IsLocalCompleteIntersection k S)
    (hr : ∀ (p : Ideal S) [p.IsPrime], p ∈ minimalPrimes S →
      IsRegularLocalRing (Localization.AtPrime p)) : _root_.IsReduced S := by
  have : Algebra.FiniteType k S := by
    obtain ⟨s, hs, hg⟩ := h
    exact .of_span_eq_top_target s hs fun g hgs ↦ (hg g hgs).finiteType
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  refine (isReduced_iff_hasPropertyRk_zero_and_hasS1 S).2
    ⟨fun p _ hp ↦ hr p (Ideal.height_eq_zero_iff.1 (by simpa using hp)),
      fun p _ ↦ (min_le_right _ _).trans ?_⟩
  have h1 := h.isMaximalCohenMacaulay_localization p
  rw [Module.IsMaximalCohenMacaulay, IsLocalization.AtPrime.ringKrullDim_eq_height p] at h1
  have h2 : Module.depthSup (Localization.AtPrime p)
      (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) =
      Module.depth (Localization.AtPrime p)
        (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) := by
    rw [Module.depth, ite_eq_right, Module.depthSup_eq_iSup]
    rw [smul_eq_mul, Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [h2]
  exact (WithBot.coe_injective h1).ge

variable (k : Type u) [Field k] {Y : Scheme.{u}} (V : Y.Opens)

omit V in
/-- The local rings of a scheme at the points of an affine open subscheme `Spec B` are the
localizations of `B`. -/
theorem nonempty_ringEquiv_stalk {B : Type u} [CommRing B] (m : Spec (.of B) ⟶ Y)
    [IsOpenImmersion m] (p : PrimeSpectrum B) :
    Nonempty (Localization.AtPrime p.asIdeal ≃+* Y.presheaf.stalk (m (p : Spec (.of B)))) := by
  let x : Spec (.of B) := p
  exact ⟨(StructureSheaf.stalkIso B p).toRingEquiv.trans
    (asIso (m.stalkMap x)).commRingCatIsoToRingEquiv.symm⟩

/-- An open subset which meets every irreducible component of every member of an affine open cover
is dense. -/
theorem dense_of_forall_mem_minimalPrimes
    (h : ∀ y : Y, ∃ (B : Type u) (_ : CommRing B) (m : Spec (.of B) ⟶ Y), IsOpenImmersion m ∧
      y ∈ Set.range m ∧ ∀ p : PrimeSpectrum B, p.asIdeal ∈ minimalPrimes B →
        m (p : Spec (.of B)) ∈ V) : Dense (V : Set Y) := by
  refine dense_iff_inter_open.2 fun W hW ⟨y, hy⟩ ↦ ?_
  obtain ⟨B, _, m, _, ⟨x, rfl⟩, hm⟩ := h y
  have : (PrimeSpectrum.asIdeal x).IsPrime := PrimeSpectrum.isPrime x
  obtain ⟨p, hp, hpx⟩ :=
    Ideal.exists_minimalPrimes_le (I := ⊥) (J := PrimeSpectrum.asIdeal x) bot_le
  refine ⟨m ((⟨p, hp.1.1⟩ : PrimeSpectrum B) : Spec (.of B)), ?_, hm ⟨p, hp.1.1⟩ hp⟩
  have hs : ((⟨p, hp.1.1⟩ : PrimeSpectrum B) : Spec (.of B)) ⤳ x :=
    (PrimeSpectrum.le_iff_specializes ⟨p, hp.1.1⟩ x).1 hpx
  exact (hs.map m.continuous).mem_open hW hy

omit V in
/-- An open subscheme of an irreducible scheme of dimension `d` that is given in an affine space of
dimension `c + d` by `c` equations is a complete intersection. -/
private theorem isLocalCompleteIntersection_of_isOpenImmersion [IrreducibleSpace Y]
    (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] {d : ℕ} (hdim : topologicalKrullDim Y = d)
    {c : ℕ} {f : Fin c → MvPolynomial (Fin (c + d)) k}
    (m : Spec (.of (MvPolynomial (Fin (c + d)) k ⧸ Ideal.span (Set.range f))) ⟶ Y)
    [IsOpenImmersion m] (hm : (Set.range m).Nonempty) :
    IsLocalCompleteIntersection k (MvPolynomial (Fin (c + d)) k ⧸ Ideal.span (Set.range f)) := by
  refine IsGlobalCompleteIntersection.isLocalCompleteIntersection
    (.inr ⟨c + d, c, f, .refl, Nat.le_add_right c d, ?_⟩)
  rw [Nat.add_sub_cancel_left, ← hdim, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    topologicalKrullDim_eq_of_isOpen k Y g _ m.isOpenEmbedding.isOpen_range hm]
  exact IsHomeomorph.topologicalKrullDim_eq _
    (m.isOpenEmbedding.toIsEmbedding.toHomeomorph).isHomeomorph

/-- **Integrality of a scheme which is locally cut out by few equations.**  Let `Y` be locally of
finite type over `k`, let `V` be an irreducible open subset with regular local rings, and let `U` be
a nonempty open subset of dimension `d`.  Suppose that `Y` is covered by open subschemes which are
given in an affine space of dimension `c + d` by `c` equations and have no irreducible component
outside `V`.  Then `Y` is integral of dimension `d` and a local complete intersection over `k`. -/
theorem isIntegral_of_charts (g : Y ⟶ Spec (.of k)) [LocallyOfFiniteType g] {d : ℕ}
    (hV : IsIrreducible (V : Set Y)) (hr : ∀ y ∈ V, IsRegularLocalRing (Y.presheaf.stalk y))
    {U : Y.Opens} (hU : (U : Set Y).Nonempty) (hd : topologicalKrullDim U = d)
    (h : ∀ y : Y, ∃ (n c : ℕ) (_ : n = c + d) (f : Fin c → MvPolynomial (Fin n) k)
      (I : Ideal (MvPolynomial (Fin n) k)) (_ : I = Ideal.span (Set.range f))
      (m : Spec (.of (MvPolynomial (Fin n) k ⧸ I)) ⟶ Y), IsOpenImmersion m ∧ y ∈ Set.range m ∧
        ∀ p : PrimeSpectrum (MvPolynomial (Fin n) k ⧸ I),
          p.asIdeal ∈ minimalPrimes _ → m (p : Spec (.of _)) ∈ V) :
    IsIntegral Y ∧ topologicalKrullDim Y = d ∧ Scheme.IsLocalCompleteIntersectionOver k g := by
  have hdense : Dense (V : Set Y) := dense_of_forall_mem_minimalPrimes V fun y ↦ by
    obtain ⟨n, c, -, f, I, -, m, hm, hy, hp⟩ := h y
    exact ⟨_, _, m, hm, hy, hp⟩
  have hirr : IrreducibleSpace Y :=
    (irreducibleSpace_def _).2 (hdense.closure_eq ▸ hV.closure : IsIrreducible Set.univ)
  have hdim : topologicalKrullDim Y = d :=
    (topologicalKrullDim_eq_of_isOpen k Y g U U.isOpen hU).trans hd
  have hred : IsReduced Y := by
    refine @isReduced_of_isReduced_stalk _ fun y ↦ ?_
    obtain ⟨_, c, rfl, f, _, rfl, m, _, ⟨x, rfl⟩, hm⟩ := h y
    have hB := isLocalCompleteIntersection_of_isOpenImmersion k g hdim m ⟨_, x, rfl⟩
    have hBr := hB.isReduced fun p _ hp ↦ by
      obtain ⟨e⟩ := nonempty_ringEquiv_stalk m ⟨p, inferInstance⟩
      have := hr _ (hm ⟨p, inferInstance⟩ hp)
      exact IsRegularLocalRing.of_ringEquiv e.symm
    obtain ⟨e⟩ := nonempty_ringEquiv_stalk m x
    exact isReduced_of_injective e.symm e.symm.injective
  refine ⟨isIntegral_of_irreducibleSpace_of_isReduced Y, hdim, ?_⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian g
  refine (Scheme.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionOver k g).1 fun y ↦ ?_
  obtain ⟨_, c, rfl, f, _, rfl, m, _, ⟨x, rfl⟩, -⟩ := h y
  have hl :=
    (LocalCompleteIntersection.isLocalCompleteIntersection_iff_isLocalCompleteIntersectionRing k
      _).1 (isLocalCompleteIntersection_of_isOpenImmersion k g hdim m ⟨_, x, rfl⟩)
  obtain ⟨e⟩ := nonempty_ringEquiv_stalk m x
  have : (PrimeSpectrum.asIdeal x).IsPrime := PrimeSpectrum.isPrime x
  have : IsNoetherianRing (Localization.AtPrime (PrimeSpectrum.asIdeal x)) :=
    IsLocalization.isNoetherianRing (PrimeSpectrum.asIdeal x).primeCompl _ inferInstance
  exact LocalCompleteIntersection.isCompleteIntersectionRing_of_ringEquiv e
    (hl (PrimeSpectrum.asIdeal x))

end AlgebraicGeometry
