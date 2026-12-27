/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Local
import FourierMukai.ForStacks.RingTheory.RegularLocalRing.ParameterTransfer

/-!
# Kummer algebras over regular rings are regular

Let `B` be a regular ring in which `w` is a unit, and let $(a_i)$ be a finite family such that at
every prime ideal the members which vanish there form part of a regular system of parameters.  Then
the algebra $B[t_i]/(t_i^w - a_i)$ is regular, and the $t_i$ have the same property.

Localization at a prime ideal `p` of `B` reduces this to the case of a regular local ring, which is
in `FourierMukai.ForStacks.RingTheory.KummerAlgebra.Local`.

## Main results

* `KummerAlgebra.isRegularRing`, `KummerAlgebra.isPartOfRegularParametersAt_root`: the algebra is
  regular, and the roots form part of regular systems of parameters.
* `KummerAlgebra.isRegularSystemOfParameters_of_forall_notMem`: outside the zero loci of the $a_i$ a
  regular system of parameters stays one.
* `KummerAlgebra.map_under_eq_maximalIdeal_of_forall_notMem`: the algebra is unramified there.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.20 (1).
-/

public section

open IsLocalRing

namespace KummerAlgebra

variable {B ι : Type*} [CommRing B] (a : ι → B) (w : ℕ)

/-- For an enumeration of the members which vanish at `p`, the notion is AxiomMath's. -/
theorem _root_.isPartOfRegularParametersAt_iff {n : ℕ} (p : Ideal B) [p.IsPrime]
    (e : Fin n ≃ {j // a j ∈ p}) :
    IsPartOfRegularParametersAt a p ↔ IsPartOfRegularSystemOfParameters fun k ↦
      (⟨algebraMap B (Localization.AtPrime p) (a (e k)),
        (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p _).2 (e k).2⟩ :
        maximalIdeal (Localization.AtPrime p)) :=
  (linearIndependent_equiv e).symm

/-- **Lemma 9.20 (1)**, for a localization of the base: the algebra over a local ring `A` which is a
localization of `B` is a localization of the algebra over `B`, so that a local ring `C` of the
latter is one of the former if `C` dominates `A`. -/
theorem isRegularLocalRing_and_linearIndependent_of_isLocalization [Finite ι] [NeZero w]
    {A C : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra B A] [CommRing C]
    [IsLocalRing C] [Algebra (KummerAlgebra a w) C] [Algebra A C] [Algebra B C]
    [IsScalarTower B A C] [IsScalarTower B (KummerAlgebra a w) C] [IsLocalHom (algebraMap A C)]
    (S : Submonoid B) [IsLocalization S A] (N : Submonoid (KummerAlgebra a w)) [IsLocalization N C]
    (hSN : Algebra.algebraMapSubmonoid (KummerAlgebra a w) S ≤ N) (hw : IsUnit (w : B))
    {ν : Type*} [Fintype ν] [Fintype {j // algebraMap B A (a j) ∈ maximalIdeal A}]
    {x : ν → maximalIdeal A}
    (hx : Ideal.span (Set.range fun i ↦ ((Sum.elim (fun j : {j // algebraMap B A (a j) ∈
      maximalIdeal A} ↦ (⟨algebraMap B A (a j), j.2⟩ : maximalIdeal A)) x i : maximalIdeal A) : A))
        = maximalIdeal A)
    (hdim : (Fintype.card ({j // algebraMap B A (a j) ∈ maximalIdeal A} ⊕ ν) : WithBot ℕ∞) =
      ringKrullDim A)
    {t : {j // algebraMap B A (a j) ∈ maximalIdeal A} ⊕ ν → maximalIdeal C}
    (ht : ∀ i, (t i : C) = Sum.elim (fun j : {j // algebraMap B A (a j) ∈ maximalIdeal A} ↦
      algebraMap _ C (root a w j)) (fun i ↦ algebraMap A C (x i)) i) :
    IsRegularLocalRing C ∧
      (LinearIndependent (ResidueField C) fun i ↦ (maximalIdeal C).toCotangent (t i)) ∧
      Ideal.span (Set.range fun i ↦ (t i : C)) = maximalIdeal C := by
  let := (map a w A).toAlgebra
  let φ : KummerAlgebra (fun i ↦ algebraMap B A (a i)) w →ₐ[A] C :=
    lift (fun i ↦ algebraMap _ C (root a w i)) fun i ↦ by
      rw [← map_pow, root_pow, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hφ (i) : φ (root _ w i) = algebraMap _ C (root a w i) := lift_root _ _ i
  let := φ.toAlgebra
  have : IsScalarTower A (KummerAlgebra (fun i ↦ algebraMap B A (a i)) w) C :=
    .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  have h : (φ.restrictScalars B).comp (map a w A) = IsScalarTower.toAlgHom B _ C := by
    ext i
    exact (congrArg φ (map_root a w A i)).trans (hφ i)
  have : IsScalarTower (KummerAlgebra a w) (KummerAlgebra (fun i ↦ algebraMap B A (a i)) w) C :=
    .of_algebraMap_eq' (congrArg AlgHom.toRingHom h.symm)
  have := isLocalization_map a w A S
  have := IsLocalization.isLocalization_of_submonoid_le
    (KummerAlgebra (fun i ↦ algebraMap B A (a i)) w) C _ N hSN
  refine isRegularLocalRing_and_linearIndependent _ w C (N.map (algebraMap _ _)) hx
    (by simpa using hw.map (algebraMap B A)) hdim fun i ↦ (ht i).trans ?_
  rcases i with j | i
  · exact (hφ j).symm
  · rfl

section Local

variable [Finite ι] [NeZero w] (p : Ideal B) [p.IsPrime] (q : Ideal (KummerAlgebra a w))
  [q.IsPrime] [q.LiesOver p] [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
  [IsScalarTower B (Localization.AtPrime p) (Localization.AtPrime q)]

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer`), at a point: if the $a_j$ which vanish at `p` and
elements $x_i$ form a regular system of parameters of the local ring at `p`, then the local ring at
a point `q` over `p` is regular, and the $t_j$ and the $x_i$ form a regular system of parameters of
it. -/
theorem isRegularLocalRing_and_linearIndependent_localization [IsNoetherianRing B]
    (hw : IsUnit (w : B)) {ν : Type*} [Fintype ν] [Fintype {j // a j ∈ p}]
    {x : ν → maximalIdeal (Localization.AtPrime p)}
    (hx : Ideal.span (Set.range (Sum.elim (fun j : {j // a j ∈ p} ↦ algebraMap B _ (a j))
      (fun i ↦ (x i : Localization.AtPrime p)))) = maximalIdeal (Localization.AtPrime p))
    (hdim : (Fintype.card ({j // a j ∈ p} ⊕ ν) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p))
    {t : {j // a j ∈ p} ⊕ ν → maximalIdeal (Localization.AtPrime q)}
    (ht : ∀ i, (t i : Localization.AtPrime q) = Sum.elim (fun j : {j // a j ∈ p} ↦
      algebraMap _ _ (root a w j)) (fun i ↦ algebraMap (Localization.AtPrime p) _ (x i : _)) i) :
    IsRegularLocalRing (Localization.AtPrime q) ∧
      (LinearIndependent (ResidueField (Localization.AtPrime q)) fun i ↦
        (maximalIdeal (Localization.AtPrime q)).toCotangent (t i)) ∧
      Ideal.span (Set.range fun i ↦ (t i : Localization.AtPrime q)) =
        maximalIdeal (Localization.AtPrime q) := by
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  have hM : Algebra.algebraMapSubmonoid (KummerAlgebra a w) p.primeCompl ≤ q.primeCompl := by
    rintro _ ⟨c, hc, rfl⟩ h
    exact hc ((Ideal.mem_of_liesOver q p c).2 h)
  let e : {j // algebraMap B _ (a j) ∈ maximalIdeal (Localization.AtPrime p)} ≃ {j // a j ∈ p} :=
    .subtypeEquivRight fun j ↦ IsLocalization.AtPrime.to_map_mem_maximal_iff _ p (a j)
  have := Fintype.ofEquiv _ e.symm
  have h := isRegularLocalRing_and_linearIndependent_of_isLocalization a w p.primeCompl
    q.primeCompl hM hw (x := x) ?_ ?_ (t := t ∘ e.sumCongr (.refl ν)) ?_
  · exact ⟨h.1, (linearIndependent_equiv (e.sumCongr (.refl ν))).1 h.2.1,
      (congrArg _ ((e.sumCongr (.refl ν)).surjective.range_comp _)).symm.trans h.2.2⟩
  · refine Eq.trans ?_ hx
    rw [← (e.sumCongr (.refl ν)).surjective.range_comp]
    congr! 2
    funext i
    rcases i with j | i <;> rfl
  · rw [← hdim, Fintype.card_congr (e.sumCongr (.refl ν))]
  · rintro (j | i)
    · exact ht (.inl (e j))
    · exact ht (.inr i)

/-- **Lemma 9.20 (1) (c)** (`lem:vanishing-kummer`).

Source statement: "if no $z_j$ vanishes at $y^\prime$, then a regular system of parameters of
$\mathcal{O}_{Y_1,y^\prime}$ is a regular system of parameters of $\mathcal{O}_{U,u^\prime}$." -/
@[paper Lan26m "lem:vanishing-kummer" "(1, (c))"]
theorem isRegularSystemOfParameters_of_forall_notMem [IsNoetherianRing B]
    [IsRegularLocalRing (Localization.AtPrime p)] (hw : IsUnit (w : B)) (hp : ∀ i, a i ∉ p) {n : ℕ}
    {y : Fin n → maximalIdeal (Localization.AtPrime p)} (hy : IsRegularSystemOfParameters y)
    {y' : Fin n → maximalIdeal (Localization.AtPrime q)}
    (h : ∀ i, (y' i : Localization.AtPrime q) =
      algebraMap (Localization.AtPrime p) (Localization.AtPrime q) (y i)) :
    IsRegularSystemOfParameters y' := by
  have : IsEmpty {j // a j ∈ p} := ⟨fun j ↦ hp j j.2⟩
  have hspan := span_range_toCotangent_eq_top_iff.1 hy.span_eq_top
  have hdim : ((Fintype.card (Fin n) : ℕ) : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
    rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace _).1 inferInstance]
    exact congrArg _ (Module.finrank_eq_card_basis
      (.mk hy.linearIndependent hy.span_eq_top.ge)).symm
  have := Fintype.ofFinite {j // a j ∈ p}
  have h1 := isRegularLocalRing_and_linearIndependent_localization a w p q hw (x := y) ?_ ?_
    (t := y' ∘ Equiv.emptySum _ _) (by rintro (j | i); exacts [isEmptyElim j, h i])
  · exact ⟨(linearIndependent_equiv (Equiv.emptySum _ _)).1 h1.2.1,
      span_range_toCotangent_eq_top_iff.2
        ((congrArg _ ((Equiv.emptySum _ _).surjective.range_comp _)).symm.trans h1.2.2)⟩
  · refine Eq.trans ?_ hspan
    rw [← (Equiv.emptySum {j // a j ∈ p} (Fin n)).surjective.range_comp]
    congr! 2
    funext i
    rcases i with j | i
    exacts [isEmptyElim j, rfl]
  · rw [← hdim, Fintype.card_congr (Equiv.emptySum _ _)]

end Local

/-- If no $a_i$ vanishes at the preimage `p` of the prime ideal `q`, then `p` generates the maximal
ideal of the local ring at `q`. -/
theorem map_under_eq_maximalIdeal_of_forall_notMem [Finite ι] [NeZero w] [IsRegularRing B]
    (hw : IsUnit (w : B)) (q : Ideal (KummerAlgebra a w)) [q.IsPrime]
    (hq : ∀ i, a i ∉ q.under B) :
    (q.under B).map (algebraMap B (Localization.AtPrime q)) =
      maximalIdeal (Localization.AtPrime q) := by
  let p := q.under B
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  let b := Module.finBasis (ResidueField (Localization.AtPrime p))
    (CotangentSpace (Localization.AtPrime p))
  choose y hy using fun i ↦ (maximalIdeal (Localization.AtPrime p)).toCotangent_surjective (b i)
  have h := isRegularSystemOfParameters_of_forall_notMem a w p q hw hq (y := y)
    ⟨by simpa only [hy] using b.linearIndependent, by simpa only [hy] using b.span_eq⟩
    (y' := fun i ↦ ⟨algebraMap (Localization.AtPrime p) _ (y i), map_nonunit _ _ (y i).2⟩)
    fun i ↦ rfl
  have hm : Ideal.span (Set.range fun i ↦ (y i : Localization.AtPrime p)) =
      maximalIdeal (Localization.AtPrime p) :=
    span_range_toCotangent_eq_top_iff.1 (by simpa only [hy] using b.span_eq)
  refine Eq.trans ?_ (span_range_toCotangent_eq_top_iff.1 h.span_eq_top)
  rw [IsScalarTower.algebraMap_eq B (Localization.AtPrime p) (Localization.AtPrime q),
    ← Ideal.map_map, IsLocalization.AtPrime.map_eq_maximalIdeal p]
  refine (congrArg (Ideal.map _) hm.symm).trans ((Ideal.map_span _ _).trans ?_)
  rw [← Set.range_comp]
  rfl

section Regular

variable [Finite ι] [NeZero w] [IsRegularRing B]
  (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))

include ha hw

/-- Regularity at a point, with the part of a regular system of parameters given by the roots which
vanish there. -/
theorem isRegularLocalRing_and_isPartOfRegularParametersAt_root (q : Ideal (KummerAlgebra a w))
    [q.IsPrime] : IsRegularLocalRing (Localization.AtPrime q) ∧
      IsPartOfRegularParametersAt (root a w) q := by
  let p := q.under B
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  obtain ⟨n, x, _, hx, hdim⟩ := IsRegularLocalRing.exists_span_sumElim_eq_maximalIdeal (ha p)
  let t : {j // a j ∈ p} ⊕ Fin n → maximalIdeal (Localization.AtPrime q) :=
    Sum.elim (fun j ↦ ⟨algebraMap _ _ (root a w j),
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q _).2 ((root_mem_iff a w q j).2 j.2)⟩)
      fun i ↦ ⟨algebraMap (Localization.AtPrime p) _ (x i), map_nonunit _ _ (x i).2⟩
  have h := isRegularLocalRing_and_linearIndependent_localization a w p q hw (x := x) ?_ hdim
    (t := t) (by rintro (j | i) <;> rfl)
  · exact ⟨h.1, h.2.1.comp
      (fun j : {j // root a w j ∈ q} ↦ .inl ⟨j.1, (root_mem_iff a w q j.1).1 j.2⟩)
      fun i j hij ↦ Subtype.ext (by simpa using hij)⟩
  · refine Eq.trans ?_ hx
    congr! 2
    funext i
    rcases i with j | i <;> rfl

/-- **Lemma 9.20 (1)** (`lem:vanishing-kummer`), regularity.

Source statement: "$U$ is regular." -/
@[paper Lan26m "lem:vanishing-kummer" "(1, regular)"]
theorem isRegularRing : IsRegularRing (KummerAlgebra a w) :=
  isRegularRing_iff.2 fun q _ ↦
    (isRegularLocalRing_and_isPartOfRegularParametersAt_root a w ha hw q).1

/-- **Lemma 9.20 (1) (b)** (`lem:vanishing-kummer`).

Source statement: "those $s_j$ which vanish at $u^\prime$ form part of a regular system of
parameters of $\mathcal{O}_{U,u^\prime}$". -/
@[paper Lan26m "lem:vanishing-kummer" "(1, (b))"]
theorem isPartOfRegularParametersAt_root (q : Ideal (KummerAlgebra a w)) [q.IsPrime] :
    IsPartOfRegularParametersAt (root a w) q :=
  (isRegularLocalRing_and_isPartOfRegularParametersAt_root a w ha hw q).2

end Regular

end KummerAlgebra
