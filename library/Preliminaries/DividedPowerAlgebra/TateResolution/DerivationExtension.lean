/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationIterate
public import Preliminaries.DividedPowerAlgebra.TateResolution.MinimalIndecomposables
public import Preliminaries.Tags.Attribute

/-!
# Extension of derivations across the adjunction of a variable

Let `A = P⟨X⟩` be a graded divided power polynomial algebra with a differential `d` compatible with
the divided powers, `V` a finite set of variables whose boundaries lie in the subalgebra
$P\langle V\rangle$, and `S` a further variable with boundary `s` in $P\langle V\rangle$.  A
derivation `j` of the differential graded algebra $P\langle V\rangle$ extends to
$P\langle V\rangle\langle S\rangle$ if and only if $j(s)$ is a boundary there.

## Main definitions

* `…GradedDividedPowerPolynomial.IsStageDerivation`: the derivations of the differential graded
  algebra $P\langle V\rangle$.

## Main results

* `…IsGammaDerivation.map_mem_of_mem_stage`: where a Γ-derivation sends $P\langle V\rangle$, in
  terms of its values on the variables in `V`.
* `…IsGammaDerivation.map_mul_variablePower_succ`: the value at $xS^{(k)}$.
* `…IsStageDerivation.exists_insert`: the extension with a prescribed value at `S`.
* `…IsStageDerivation.exists_insert_iff`: the criterion for the existence of an extension.

## Implementation notes

A derivation of $P\langle V\rangle$ is given by a Γ-derivation of `A`, of which only the restriction
to $P\langle V\rangle$ matters.  The signs are those of `GammaDerivation`: a derivation $\vartheta$
of degree $-n$ satisfies $\vartheta(xy)=\vartheta(x)y+(-1)^{n|x|}x\vartheta(y)$ and
$d\vartheta=(-1)^n\vartheta d$.  The map $j(x)=(-1)^{n|x|}\vartheta(x)$ then satisfies
$j(xy)=(-1)^{n|y|}j(x)y+xj(y)$ and $dj=jd$, the conditions for a derivation in the convention of
[Gul68].

## References

* [Gul68] T. H. Gulliksen, *A proof of the existence of minimal R-algebra resolutions*.

## Tags

divided powers, derivation, Tate resolution, adjunction of a variable
-/

@[expose] public section

universe u v w

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} {G : GradedDividedPowerPolynomial 𝒜 γ ι}
  {V W : Finset G.Variable} {n : ℕ} {ϑ ϑ' : A →ₗ[R] A} {a : G.Variable}

/-- A subring which contains the coefficients, the variables of `V` and their divided powers
contains the stage on `V`. -/
theorem stage_le {K : Subring A} (hι : ∀ p, ι p ∈ K)
    (hV : ∀ i ∈ V, ∀ k, (Odd (G.varDegree i) → k ≤ 1) → G.variablePower i k ∈ K) :
    G.stage V ≤ K := by
  refine (Subring.closure_le (t := K)).2 ?_
  rintro _ (⟨p, rfl⟩ | ⟨i, hi, rfl | ⟨k, rfl⟩⟩)
  · exact hι p
  · simpa using hV i hi 1 fun _ ↦ le_rfl
  · rcases Nat.even_or_odd (G.varDegree i) with he | ho
    · rw [← G.variablePower_of_even he]
      exact hV i hi k fun ho ↦ absurd he (Nat.not_even_iff_odd.2 ho)
    · by_cases hpos : G.generator i ∈ positiveEvenPart 𝒜
      · have h0 : G.generator i = 0 := by
          rcases positiveEven_homogeneous_eq_zero_or_grade 𝒜 (G.generator_mem_grade i) hpos with
            h | ⟨e, he⟩
          · exact h
          · exact absurd ho (Nat.not_odd_iff_even.2 (he ▸ even_two_mul _))
        cases k with
        | zero => rw [γ.dpow_zero hpos]; exact one_mem _
        | succ k => rw [h0, dpow_zero_eq_zero γ k.succ_ne_zero]; exact zero_mem _
      · rw [γ.dpow_null hpos]
        exact zero_mem _

/-- A variable of `V` lies in the stage on `V`. -/
theorem generator_mem_stage {i : G.Variable} (hi : i ∈ V) : G.generator i ∈ G.stage V := by
  simpa using G.variablePower_mem_stage hi 1

/-- The grading signs preserve the stage on `V`. -/
theorem signRingHom_mem_stage (m : ℕ) {x : A} (hx : x ∈ G.stage V) :
    signRingHom 𝒜 m x ∈ G.stage V := by
  refine stage_le (K := (G.stage V).comap (signRingHom 𝒜 m)) (fun p ↦ ?_) (fun i hi k hk ↦ ?_) hx
  · rw [Subring.mem_comap, signRingHom_of_mem 𝒜 m 0 (G.coefficient_mem p)]
    exact G.smul_mem_stage V _ (G.coeff_mem_stage V p)
  · rw [Subring.mem_comap, signRingHom_of_mem 𝒜 m _ (G.variablePower_mem_grade i k hk)]
    exact G.smul_mem_stage V _ (G.variablePower_mem_stage hi k)

namespace IsGammaDerivation

/-- A Γ-derivation maps $P\langle V\rangle$ into an additive subgroup which contains its values on
the variables in `V` and is stable under multiplication by $P\langle V\rangle$ on both sides. -/
theorem map_mem_of_mem_stage (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    {N : AddSubgroup A} (hr : ∀ v ∈ N, ∀ x ∈ G.stage V, v * x ∈ N)
    (hl : ∀ v ∈ N, ∀ x ∈ G.stage V, x * v ∈ N) (hV : ∀ i ∈ V, ϑ (G.generator i) ∈ N) {x : A}
    (hx : x ∈ G.stage V) : ϑ x ∈ N := by
  let K : Subring A :=
    { carrier := {x | x ∈ G.stage V ∧ ϑ x ∈ N}
      mul_mem' := fun hx hy ↦ ⟨mul_mem hx.1 hy.1, by
        rw [h.map_mul_self]
        exact add_mem (hr _ hx.2 _ hy.1) (hl _ hy.2 _ (signRingHom_mem_stage n hx.1))⟩
      one_mem' := ⟨one_mem _, by rw [h.map_one]; exact zero_mem _⟩
      add_mem' := fun hx hy ↦ ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
      zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
      neg_mem' := fun hx ↦ ⟨neg_mem hx.1, by rw [map_neg]; exact neg_mem hx.2⟩ }
  refine (stage_le (K := K) (fun p ↦ ⟨G.coeff_mem_stage V p, ?_⟩) (fun i hi k hk ↦
    ⟨G.variablePower_mem_stage hi k, ?_⟩) hx).2
  · rw [h.map_coefficient]
    exact zero_mem _
  · cases k with
    | zero => rw [variablePower_zero, h.map_one]; exact zero_mem _
    | succ k =>
      rw [h.map_variablePower_succ i k hk]
      exact hr _ (hV i hi) _ (G.variablePower_mem_stage hi k)

/-- A Γ-derivation which vanishes at the variables in `V` vanishes on $P\langle V\rangle$. -/
theorem map_eq_zero_of_mem_stage (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (hV : ∀ i ∈ V, ϑ (G.generator i) = 0) {x : A} (hx : x ∈ G.stage V) : ϑ x = 0 :=
  h.map_mem_of_mem_stage (N := ⊥) (by simp) (by simp) hV hx

/-- Two Γ-derivations of the same degree with the same values on the variables in `V` agree on
$P\langle V\rangle$. -/
theorem eqOn_stage (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (h' : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ')
    (hV : ∀ i ∈ V, ϑ (G.generator i) = ϑ' (G.generator i)) {x : A} (hx : x ∈ G.stage V) :
    ϑ x = ϑ' x :=
  sub_eq_zero.1 ((h.sub h').map_eq_zero_of_mem_stage (fun i hi ↦ sub_eq_zero.2 (hV i hi)) hx)

/-- **Formulas (2) and (3)** of [Gul68]: $\vartheta(xS^{(k+1)})=\vartheta(x)S^{(k+1)}\pm
x\,\vartheta(S)S^{(k)}$ for a variable `S`, with `k = 0` if `S` has odd degree; the sign is
$(-1)^{n|x|}$. -/
theorem map_mul_variablePower_succ
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ) (x : A) (k : ℕ)
    (hk : Odd (G.varDegree a) → k + 1 ≤ 1) :
    ϑ (x * G.variablePower a (k + 1)) = ϑ x * G.variablePower a (k + 1) +
      signRingHom 𝒜 n x * (ϑ (G.generator a) * G.variablePower a k) := by
  rw [h.map_mul_self, h.map_variablePower_succ a k hk]

variable {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]

/-- A Γ-derivation `ϑ` of degree $-n$ satisfies $d\vartheta=(-1)^n\vartheta d$ on
$P\langle V\rangle$ if it does at the variables in `V`. -/
theorem d_apply_of_mem_stage (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (hV : ∀ i ∈ V, d (ϑ (G.generator i)) =
      DifferentialGraded.gradedSign R n • ϑ (d (G.generator i))) {x : A} (hx : x ∈ G.stage V) :
    d (ϑ x) = DifferentialGraded.gradedSign R n • ϑ (d x) := by
  have h' := h.comp_sub_smul_comp (d := d) (δ := d) (fun hv ↦ d_mem_cohomologicalGrade 𝒜 d hv)
    fun {p v i b} hv hb ↦ by
      rcases eq_zero_or_exists_of_mem_cohomologicalGrade 𝒜 hv with rfl | ⟨m, rfl, hm⟩
      · simp
      · rw [op_smul_eq_mul, op_smul_eq_mul, op_smul_eq_mul,
          IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) hm hb, DifferentialGraded.gradedSign,
          Int.natAbs_neg, Int.natAbs_natCast]
  exact sub_eq_zero.1 (map_eq_zero_of_mem_stage (n := n + 1) (by exact_mod_cast h')
    (fun i hi ↦ sub_eq_zero.2 (hV i hi)) hx)

end IsGammaDerivation

/-- **A derivation of the differential graded algebra $P\langle V\rangle$**, of degree $-n$: the
restriction to $P\langle V\rangle$ of a Γ-derivation `ϑ` of $P\langle X\rangle$ of degree $-n$
which maps $P\langle V\rangle$ to itself and satisfies $d\vartheta=(-1)^n\vartheta d$ there.  The
values of `ϑ` outside $P\langle V\rangle$ are not used. -/
structure IsStageDerivation (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A)
    (V : Finset G.Variable) (n : ℕ) (ϑ : A →ₗ[R] A) : Prop where
  /-- `ϑ` is a Γ-derivation of degree $-n$. -/
  isGammaDerivation : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ
  /-- `ϑ` maps $P\langle V\rangle$ to itself. -/
  map_mem_stage {x : A} (hx : x ∈ G.stage V) : ϑ x ∈ G.stage V
  /-- `ϑ` commutes with the differential on $P\langle V\rangle$, up to the sign $(-1)^n$. -/
  d_apply {x : A} (hx : x ∈ G.stage V) :
    d (ϑ x) = DifferentialGraded.gradedSign R n • ϑ (d x)

section

variable {d : A →ₗ[R] A} [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]

/-- A Γ-derivation is a derivation of the differential graded algebra $P\langle V\rangle$ if its
values at the variables in `V` lie in $P\langle V\rangle$ and it commutes with the differential at
these variables, up to the sign. -/
theorem IsGammaDerivation.isStageDerivation
    (h : G.IsGammaDerivation (cohomologicalGrade 𝒜) (-(n : ℤ)) ϑ)
    (hV : ∀ i ∈ V, ϑ (G.generator i) ∈ G.stage V)
    (hd : ∀ i ∈ V, d (ϑ (G.generator i)) =
      DifferentialGraded.gradedSign R n • ϑ (d (G.generator i))) :
    G.IsStageDerivation d V n ϑ where
  isGammaDerivation := h
  map_mem_stage hx := h.map_mem_of_mem_stage (N := (G.stage V).toAddSubgroup)
    (fun _ hv _ hx ↦ (G.stage V).mul_mem hv hx) (fun _ hv _ hx ↦ (G.stage V).mul_mem hx hv) hV
    hx
  d_apply hx := h.d_apply_of_mem_stage hd hx

namespace IsStageDerivation

omit [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d] in
/-- The zero derivation. -/
protected theorem zero (G : GradedDividedPowerPolynomial 𝒜 γ ι) (V : Finset G.Variable) (n : ℕ) :
    G.IsStageDerivation d V n 0 where
  isGammaDerivation := G.isGammaDerivation_zero _ _
  map_mem_stage _ := zero_mem _
  d_apply _ := by simp

variable [DecidableEq G.Variable]

/-- **The extension of a derivation across the adjunction of a variable**, with a prescribed value.
Let `ϑ` be a derivation of degree $-n$ of the differential graded algebra $P\langle V\rangle$, let
$S$ (the variable `a`) be a variable not in `V` whose boundary $s$ lies in $P\langle V\rangle$, and
let `g` be an element of $P\langle V\rangle\langle S\rangle$ of degree $|S|-n$ with
$dg=(-1)^n\vartheta(s)$.  There is a derivation of $P\langle V\rangle\langle S\rangle$ which extends
`ϑ` and has the value `g` at $S$. -/
theorem exists_insert (h : G.IsStageDerivation d V n ϑ) (ha : a ∉ V)
    (hVd : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) (hs : d (G.generator a) ∈ G.stage V)
    {g : A} (hg : g ∈ G.stage (insert a V))
    (hgn : g ∈ cohomologicalGrade 𝒜 (-(G.varDegree a : ℤ) + n))
    (hdg : d g = DifferentialGraded.gradedSign R n • ϑ (d (G.generator a))) :
    ∃ ϑ', G.IsStageDerivation d (insert a V) n ϑ' ∧ (∀ x ∈ G.stage V, ϑ' x = ϑ x) ∧
      ϑ' (G.generator a) = g := by
  obtain ⟨ϑ', ⟨hϑ', hgen⟩, -⟩ := G.existsUnique_isGammaDerivation (M := A) (cohomologicalGrade 𝒜)
    (fun p i v b hv hb ↦ by
      rw [op_smul_eq_mul, sub_eq_add_neg]
      exact SetLike.mul_mem_graded hv (by rwa [cohomologicalGrade_neg_natCast])) (-(n : ℤ))
    (fun i ↦ if i = a then g else ϑ (G.generator i)) fun i ↦ by
      split_ifs with hi
      · rwa [hi, sub_neg_eq_add]
      · exact h.isGammaDerivation.map_mem (G.generator_mem_grade i)
  have ha' : ϑ' (G.generator a) = g := (hgen a).trans (ite_eq_left rfl)
  have hV {i} (hi : i ∈ V) : ϑ' (G.generator i) = ϑ (G.generator i) :=
    (hgen i).trans (ite_eq_right (ne_of_mem_of_not_mem hi ha))
  have hext (x) (hx : x ∈ G.stage V) : ϑ' x = ϑ x :=
    hϑ'.eqOn_stage h.isGammaDerivation (fun i hi ↦ hV hi) hx
  refine ⟨ϑ', hϑ'.isStageDerivation (fun i hi ↦ ?_) (fun i hi ↦ ?_), hext, ha'⟩
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · rwa [ha']
    · rw [hV hi]
      exact G.stage_mono (Finset.subset_insert a V) (h.map_mem_stage (generator_mem_stage hi))
  · rcases Finset.mem_insert.1 hi with rfl | hi
    · rw [ha', hext _ hs, hdg]
    · rw [hV hi, h.d_apply (generator_mem_stage hi), hext _ (hVd i hi)]

/-- **Lemma** ([Gul68]). A derivation `j` of the differential graded algebra $P\langle V\rangle$
extends to $P\langle V\rangle\langle S\rangle$, $dS=s$, if and only if $j(s)$ is a boundary there.

Source statement: "Let $j$ be a derivation on an $R$-algebra $X$, and $s$ a cycle in $X$. Put
$Y=X\langle S\rangle;dS=s$. Then $j$ can be extended to a derivation $j'$ on $Y$ if and only if
$j(s)\in B(Y)$."

The algebra $X$ is $P\langle V\rangle$ for a finite set `V` of variables whose boundaries lie in
$P\langle V\rangle$ (`hVd`), and the derivations are compatible with the divided powers
(`IsStageDerivation`). The element of which $j(s)$ is the boundary is taken in the degree
$|S|-n$, for `j` of degree $-n$. On $xS^{(k)}$ the extension is given by the formulas (2) and (3) of
the source, `IsGammaDerivation.map_mul_variablePower_succ`. -/
@[paper Gul68 "Lemma" "for the subalgebras of a divided power polynomial algebra"]
theorem exists_insert_iff (h : G.IsStageDerivation d V n ϑ) (ha : a ∉ V)
    (hVd : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) (hs : d (G.generator a) ∈ G.stage V) :
    (∃ ϑ', G.IsStageDerivation d (insert a V) n ϑ' ∧ ∀ x ∈ G.stage V, ϑ' x = ϑ x) ↔
      ∃ g ∈ G.stage (insert a V), g ∈ cohomologicalGrade 𝒜 (-(G.varDegree a : ℤ) + n) ∧
        d g = DifferentialGraded.gradedSign R n • ϑ (d (G.generator a)) := by
  refine ⟨fun ⟨ϑ', h', hext⟩ ↦ ⟨ϑ' (G.generator a), ?_, ?_, ?_⟩, fun ⟨g, hg, hgn, hdg⟩ ↦ ?_⟩
  · exact h'.map_mem_stage (generator_mem_stage (Finset.mem_insert_self a V))
  · simpa using h'.isGammaDerivation.map_mem (G.generator_mem_grade a)
  · rw [h'.d_apply (generator_mem_stage (Finset.mem_insert_self a V)), hext _ hs]
  · obtain ⟨ϑ', h', hext, -⟩ := h.exists_insert ha hVd hs hg hgn hdg
    exact ⟨ϑ', h', hext⟩

end IsStageDerivation

end

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
