/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinEvenVariablesRegular
public import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.BaseChangeHomology
public import FourierMukai.Tags.Attribute
public import StacksFrontier.RingTheory.DividedPowers.TateResolution.EvenUniversalProperty

/-!
# Resolutions over a quotient by a regular sequence

Let $B$ be a differential graded algebra that resolves $S = Q/(s_1, \dots, s_e)$ over a ring $Q$,
let $x_1, \dots, x_e$ in $B_1$ satisfy $\partial x_i = s_i$, and let $f_1, \dots, f_r$ be a regular
sequence of $Q$ with $f_j = \sum_i a_{ij} s_i$ and $R = Q/(f)$.  By [Avr98, Theorem 6.1.8], the
algebra $S$ is resolved over $R$ by
$C = \bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = \sum_i a_{ij} \bar x_i\rangle$,
where $\bar B = R \otimes_Q B$ and the new variables are divided power variables of degree $2$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `exists_ringHom_adjoinEvenVariables_apply_eq`: an augmentation of $A$ extends to
  $A\langle x_1, \dots, x_r\rangle$, with the value $0$ on the variables.
* `projective_grade_adjoinEvenVariables`: if the $A_n$ are projective, so are the homogeneous
  pieces of $A\langle x_1, \dots, x_r\rangle$.
* `exists_isQuasiIso_adjoinEvenVariables_baseChange`: [Avr98, Theorem 6.1.8].

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorem 6.1.8.

## Tags

differential graded algebra, resolution, complete intersection, regular sequence, divided power
variable
-/

@[expose] public section

namespace DividedPowers.TateResolution.StrictCommDGAlgebra

open EvenVariableAlgebra
open scoped TensorProduct

universe u v w

/-! ### Augmentations -/

section Augmentation

variable {R : Type u} [CommRing R] {S : Type w} [CommRing S] [Algebra R S] (d : ℕ) (hd : Odd d)

/-- An augmentation $\varepsilon : A \to S$ of a differential graded algebra to a ring in degree $0$
extends to $A\langle x \mid \partial x = z\rangle$, with the value $0$ on the variable. -/
theorem exists_ringHom_adjoinEvenVariable_apply_eq (B : StrictCommDGAlgebra.{u, v} R)
    (z : B.cycles d) (ε : B.carrier →+* S)
    (hε : ∀ n ≠ 0, ∀ b ∈ B.grade n, ε b = 0)
    (hdε : ∀ b, ε (B.differential b) = 0) :
    ∃ γ : (B.adjoinEvenVariable d hd z).carrier →+* S,
      (∀ n ≠ 0, ∀ y ∈ (B.adjoinEvenVariable d hd z).grade n, γ y = 0) ∧
      (∀ y, γ ((B.adjoinEvenVariable d hd z).differential y) = 0) ∧
      ∀ b, γ (B.adjoinEvenVariableHom d hd z b) = ε b := by
  have hε' : ∀ n, ∀ b ∈ B.grade n, ε b ∈ degreeZeroGrade R S n
    | 0, _, _ => mem_degreeZeroGrade_zero R S _
    | n + 1, b, hb => (hε _ n.succ_ne_zero b hb).symm ▸ zero_mem _
  let γ := evenLift B.grade (degreeZeroGrade R S) (d + 1) d.succ_pos hd.add_one ε hε'
    (degreeZeroDividedPowers R S) 0 (zero_mem _)
  have hz : ε z = 0 := hε d hd.pos.ne' z z.2.1
  have hm (n : ℕ) (a : B.carrier) : γ (monomial n a) =
      ε a * (degreeZeroDividedPowers R S).dpow n 0 := evenLift_monomial _ _ _ _ _ _ _ _ _ _ _ _
  have hdγ (y : EvenVariableAlgebra B.carrier) :
      γ (evenPolynomialDifferential B.grade B.differential (z : B.carrier) y) = 0 := by
    induction y using EvenVariableAlgebra.induction_on with
    | zero => rw [map_zero, map_zero]
    | add n a y hy =>
      rw [map_add, map_add, hy, add_zero, evenPolynomialDifferential_monomial, map_add, hm, hdε,
        zero_mul, zero_add]
      split_ifs
      · exact map_zero γ
      · rw [hm, map_mul, hz, mul_zero, zero_mul]
  exact ⟨γ, fun n hn y hy ↦ eq_zero_of_mem_degreeZeroGrade R S hn
    (evenLift_mem_grade _ _ _ _ _ _ _ _ _ _ n y hy), fun y ↦ hdγ y,
    evenLift_coeffEmbedding _ _ _ _ _ _ _ _ _ _⟩

/-- An augmentation $\varepsilon : A \to S$ of a differential graded algebra to a ring in degree $0$
extends to $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$, with the value $0$ on the
variables. -/
theorem exists_ringHom_adjoinEvenVariables_apply_eq (r : ℕ) (B : StrictCommDGAlgebra.{u, v} R)
    (z : Fin r → B.cycles d) (ε : B.carrier →+* S)
    (hε : ∀ n ≠ 0, ∀ b ∈ B.grade n, ε b = 0)
    (hdε : ∀ b, ε (B.differential b) = 0) :
    ∃ γ : (adjoinEvenVariables d hd r B z).carrier →+* S,
      (∀ n ≠ 0, ∀ y ∈ (adjoinEvenVariables d hd r B z).grade n, γ y = 0) ∧
      (∀ y, γ ((adjoinEvenVariables d hd r B z).differential y) = 0) ∧
      ∀ b, γ (adjoinEvenVariablesHom d hd r B z b) = ε b := by
  induction r generalizing B with
  | zero => exact ⟨ε, hε, hdε, fun _ ↦ rfl⟩
  | succ r ih =>
    obtain ⟨ε', hε', hdε', h'⟩ := B.exists_ringHom_adjoinEvenVariable_apply_eq d hd (z 0) ε hε hdε
    obtain ⟨γ, hγ, hdγ, h⟩ := ih (B.adjoinEvenVariable d hd (z 0)) _ ε' hε' hdε'
    exact ⟨γ, hγ, hdγ, fun b ↦ (h _).trans (h' b)⟩

end Augmentation

/-! ### Projectivity -/

section Projective

variable {R : Type u} [CommRing R]

/-- If $A$ is projective, then so is $A\langle x_1, \dots, x_r\rangle$. -/
theorem projective_adjoinEvenVariables (d : ℕ) (hd : Odd d) (r : ℕ)
    (B : StrictCommDGAlgebra.{u, v} R) (z : Fin r → B.cycles d)
    [h : Module.Projective R B.carrier] :
    Module.Projective R (adjoinEvenVariables d hd r B z).carrier := by
  induction r generalizing B with
  | zero => exact h
  | succ r ih =>
    refine ih (B.adjoinEvenVariable d hd (z 0)) _ (h := ?_)
    let c : EvenVariableAlgebra B.carrier ≃ₗ[R] (ℕ →₀ B.carrier) :=
      { coeffEquiv with
        map_add' := coeff_add
        map_smul' := coeff_smul }
    exact Module.Projective.of_equiv (c.trans (finsuppLEquivDirectSum R B.carrier ℕ)).symm

/-- If the homogeneous pieces $A_n$ are projective, then so are the homogeneous pieces of
$A\langle x_1, \dots, x_r\rangle$. -/
theorem projective_grade_adjoinEvenVariables (d : ℕ) (hd : Odd d) (r : ℕ)
    (B : StrictCommDGAlgebra.{u, v} R) (z : Fin r → B.cycles d)
    (h : ∀ n, Module.Projective R (B.grade n)) (n : ℕ) :
    Module.Projective R ((adjoinEvenVariables d hd r B z).grade n) :=
  have := B.projective_carrier_iff.2 h
  (projective_carrier_iff _).1 (projective_adjoinEvenVariables d hd r B z) n

end Projective

/-! ### The resolution -/

section Resolution

variable {Q R : Type u} [CommRing Q] [CommRing R] [Algebra Q R] {S : Type w} [CommRing S]
  [Algebra Q S] [Algebra R S] [IsScalarTower Q R S]
  (B : StrictCommDGAlgebra.{u, v} Q) (β : B.carrier →ₐ[Q] S)
  {e r : ℕ} {s : Fin e → Q} {f : Fin r → Q} {a : Fin e → Fin r → Q} {x : Fin e → B.carrier}

variable (R) in
/-- The augmentation $\bar\beta : R \otimes_Q B \to S$ induced by $\beta : B \to S$. -/
noncomputable def baseChangeAugmentation : (B.baseChange R).carrier →ₐ[R] S :=
  Algebra.TensorProduct.lift (Algebra.ofId R S) β fun _ _ ↦ Commute.all _ _

/-- The augmentation $\bar\beta$ sends $1 \otimes b$ to $\beta(b)$. -/
theorem baseChangeAugmentation_one_tmul (b : B.carrier) :
    B.baseChangeAugmentation R β ((1 : R) ⊗ₜ[Q] b) = β b :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])

variable {β} (hβ : IsQuasiIso B.grade B.differential (degreeZeroGrade S S) 0 β.toRingHom)
include hβ

/-- The augmentation $\bar\beta$ vanishes in positive degrees. -/
theorem baseChangeAugmentation_eq_zero {n : ℕ} (hn : n ≠ 0) {y : (B.baseChange R).carrier}
    (hy : y ∈ (B.baseChange R).grade n) : B.baseChangeAugmentation R β y = 0 := by
  refine Submodule.baseChange_induction _ R
    (p := fun y ↦ B.baseChangeAugmentation R β y = 0) (map_zero _) (fun x y hx hy ↦ ?_)
    (fun t b hb ↦ ?_) hy
  · exact (map_add (B.baseChangeAugmentation R β) x y).trans
      ((congrArg₂ _ hx hy).trans (add_zero _))
  · refine (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_
    rw [show β b = 0 from eq_zero_of_mem_degreeZeroGrade S S hn (hβ.map_mem_grade n b hb),
      mul_zero]

/-- The augmentation $\bar\beta$ vanishes on the boundaries. -/
theorem baseChangeAugmentation_differential (y : (B.baseChange R).carrier) :
    B.baseChangeAugmentation R β ((B.baseChange R).differential y) = 0 := by
  induction y using TensorProduct.inductionOn with
  | add x y hx hy =>
    exact (congrArg _ (map_add _ x y)).trans ((map_add _ _ _).trans
      ((congrArg₂ _ hx hy).trans (add_zero _)))
  | tmul t b =>
    refine (congrArg _ (LinearMap.baseChange_tmul _ _ _)).trans
      ((Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans ?_)
    rw [show β (B.differential b) = 0 from hβ.map_differential b, mul_zero]

variable (hx : ∀ i, x i ∈ B.grade 1)
  (hdx : ∀ i, B.differential (x i) = algebraMap Q B.carrier (s i))
  (hfa : ∀ j, f j = ∑ i, a i j * s i) (hB : ∀ n, Module.Projective Q (B.grade n))
  (hf : RingTheory.Sequence.IsWeaklyRegular Q (List.ofFn f))
  (hR : Function.Surjective (algebraMap Q R))
  (hker : RingHom.ker (algebraMap Q R) = Ideal.span (Set.range f))
include hx hdx hfa hB hf hR hker

/-- The map $H_0(\bar B) \to S$ induced by $\bar\beta$ is injective: $H_0(\bar B)$ is the part of
degree $0$ of $H(\bar B) = \bigwedge S^r$. -/
theorem mem_boundaries_of_baseChangeAugmentation_eq_zero
    {y : (B.baseChange R).carrier} (hy : y ∈ (B.baseChange R).cycles 0)
    (hy0 : B.baseChangeAugmentation R β y = 0) : y ∈ (B.baseChange R).boundaries 0 := by
  obtain ⟨Φ, -, hΦ, -, -, hΦb⟩ := B.exists_ringHom_cycleSubring_baseChange hβ hx hdx hfa hB hf hR
    hker
  obtain ⟨b, hb, rfl⟩ : ∃ b ∈ B.grade 0, (1 : R) ⊗ₜ[Q] b = y := by
    refine Submodule.baseChange_induction _ R (p := fun y ↦ ∃ b ∈ B.grade 0, (1 : R) ⊗ₜ[Q] b = y)
      ⟨0, zero_mem _, TensorProduct.tmul_zero _ _⟩ ?_ (fun t b hb ↦ ?_) hy.1
    · rintro _ _ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
      exact ⟨b + c, add_mem hb hc, TensorProduct.tmul_add _ _ _⟩
    · obtain ⟨q, rfl⟩ := hR t
      exact ⟨q • b, Submodule.smul_mem _ _ hb, by
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.algebraMap_eq_smul_one]⟩
  refine mem_boundaries_iff.2 <| mem_homogeneousBoundaries_iff.1 <|
    mem_homogeneousBoundaries_of_mem_range hy.1 ((hΦ ⟨_, (mem_cycles_iff.1 hy).2⟩).1 ?_)
  rw [baseChangeAugmentation_one_tmul] at hy0
  rw [hΦb _ b hb rfl, hy0, map_zero]

variable (z : Fin r → (B.baseChange R).cycles 1)
  (hz : ∀ j, (z j : (B.baseChange R).carrier) = B.baseChangeRelation R a x j)
include hz

omit [Algebra R S] [IsScalarTower Q R S] in
/-- The algebra $C = \bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle$ has
no homology in positive degrees: the classes $w_j$ form a regular sequence on $H(\bar B)$ and
generate it in positive degrees, and $H(C) = H(\bar B)/(w_1, \dots, w_r)H(\bar B)$ by
[Avr98, Proposition 6.1.7]. -/
theorem cycles_adjoinEvenVariables_baseChange_le_boundaries (n : ℕ) (hn : 0 < n) :
    (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).cycles n ≤
      (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).boundaries n :=
  cycles_adjoinEvenVariables_le_boundaries (B.baseChange R) odd_one r z
    ((funext hz) ▸ B.isRegularCycleSequence_baseChangeRelation hβ hx hdx hfa hB hf hR hker)
    ((funext hz) ▸ B.isHomologyGeneratedFrom_baseChangeRelation hβ hx hdx hfa hB hf hR hker)
    (fun _ hm hm1 ↦ absurd hm1 (by lia)) n hn

/-- The map $H_0(C) \to S$, for
$C = \bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle$, is injective: every
cycle of degree $0$ comes from $\bar B$ modulo boundaries, and $H_0(\bar B) = S$. -/
theorem mem_boundaries_adjoinEvenVariables_baseChange_of_apply_eq_zero
    {γ : (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).carrier →+* S}
    (hdγ : ∀ y, γ ((adjoinEvenVariables 1 odd_one r (B.baseChange R) z).differential y) = 0)
    (hγ : ∀ y, γ (adjoinEvenVariablesHom 1 odd_one r (B.baseChange R) z y) =
      B.baseChangeAugmentation R β y)
    {y : (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).carrier}
    (hy : y ∈ (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).cycles 0) (hy0 : γ y = 0) :
    y ∈ (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).boundaries 0 := by
  obtain ⟨y', hy', hb⟩ := exists_sub_adjoinEvenVariablesHom_mem_boundaries
    (B.baseChange R) odd_one r z ((funext hz) ▸
      B.isRegularCycleSequence_baseChangeRelation hβ hx hdx hfa hB hf hR hker) 0 y hy
  obtain ⟨w, -, hdw⟩ := mem_boundaries_iff.1 hb
  have hy0' : B.baseChangeAugmentation R β y' = 0 := by
    rw [← hγ, ← sub_eq_zero.1 ((map_sub γ _ _).symm.trans ((congrArg γ hdw).symm.trans (hdγ w))),
      hy0]
  have hb := add_mem hb (adjoinEvenVariablesHom_mem_boundaries (B.baseChange R) 1 odd_one r z
      (B.mem_boundaries_of_baseChangeAugmentation_eq_zero hβ hx hdx hfa hB hf hR hker hy' hy0'))
  rwa [sub_add_cancel] at hb

/-- The map $\bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial x_{e+j} = z_j\rangle \to S$ is a
quasi-isomorphism ([Avr98, Theorem 6.1.8]). -/
theorem exists_isQuasiIso_adjoinEvenVariables_baseChangeRelation :
    ∃ γ : (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).carrier →ₐ[R] S,
      IsQuasiIso (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).grade
        (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).differential
        (degreeZeroGrade S S) 0 γ.toRingHom ∧
      ∀ b, γ (adjoinEvenVariablesHom 1 odd_one r (B.baseChange R) z ((1 : R) ⊗ₜ[Q] b)) = β b := by
  obtain ⟨γ, hγ, hdγ, h⟩ := exists_ringHom_adjoinEvenVariables_apply_eq 1 odd_one r
    (B.baseChange R) z (B.baseChangeAugmentation R β).toRingHom
    (fun n hn y hy ↦ B.baseChangeAugmentation_eq_zero hβ hn hy)
    (B.baseChangeAugmentation_differential hβ)
  have hγ' : ∀ n, ∀ y ∈ (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).grade n,
      γ y ∈ degreeZeroGrade S S n
    | 0, _, _ => mem_degreeZeroGrade_zero S S _
    | n + 1, y, hy => (hγ _ n.succ_ne_zero y hy).symm ▸ zero_mem _
  refine ⟨{ γ with commutes' := fun t ↦ ?_ }, ⟨hγ', hdγ, fun n y hy hdy c hc hyc ↦ ?_,
    fun n c hc _ ↦ ?_⟩, fun b ↦ (h _).trans (B.baseChangeAugmentation_one_tmul β b)⟩
  · exact (congrArg γ ((adjoinEvenVariablesHom 1 odd_one r _ z).commutes t)).symm.trans
      ((h _).trans ((B.baseChangeAugmentation R β).commutes t))
  · obtain rfl | hn := n.eq_zero_or_pos
    · exact B.mem_boundaries_adjoinEvenVariables_baseChange_of_apply_eq_zero hβ hx hdx hfa hB hf hR
        hker z hz hdγ h (mem_cycles_iff.2 ⟨hy, hdy⟩) hyc.symm
    · exact B.cycles_adjoinEvenVariables_baseChange_le_boundaries hβ hx hdx hfa hB hf hR hker z hz
        n hn
        (mem_cycles_iff.2 ⟨hy, hdy⟩)
  · obtain ⟨b, hb, hdb, w, hw, hdw⟩ := hβ.exists_map_add_differential n c hc rfl
    refine ⟨adjoinEvenVariablesHom 1 odd_one r (B.baseChange R) z ((1 : R) ⊗ₜ[Q] b),
      adjoinEvenVariablesHom_mem_grade 1 odd_one r _ z (Submodule.tmul_mem_baseChange_of_mem _ hb),
      ?_, w, hw, hdw.trans (congrArg (c - ·) ?_)⟩
    · refine (differential_adjoinEvenVariablesHom 1 odd_one r _ z _).trans ?_
      exact (congrArg _ ((LinearMap.baseChange_tmul _ _ _).trans
        ((congrArg _ hdb).trans (TensorProduct.tmul_zero _ _)))).trans (map_zero _)
    · exact ((h _).trans (B.baseChangeAugmentation_one_tmul β b)).symm

omit hz in
/-- **Theorem 6.1.8** ([Avr98]): the resolution over a quotient by a regular sequence.

Source statement: "Let $Q$ be a ring, let $B$ be a DG algebra resolution of
$S = Q/(s_1, \dots, s_e)$, and choose $x_1, \dots, x_e \in B_1$ such that $\partial(x_i) = s_i$ for
$i = 1, \dots, e$. For $f = f_1, \dots, f_r \in Q$ with $f_j = \sum_{i=1}^e a_{ij} s_i$ for
$j = 1, \dots, r$, set $z_j = \sum_{i=1}^e \bar a_{ij} \bar x_i$, where overlines denote images in
$R = Q/(f)$. If $f$ is $Q$-regular, then
$C = \bar B\langle x_{e+1}, \dots, x_{e+r} \mid \partial(x_{e+j}) = z_j\rangle$ resolves $S$ over
$R$."

The resolution $B$ is a strictly graded-commutative differential graded algebra over $Q$ with
projective homogeneous pieces and a quasi-isomorphism $\beta : B \to S$ to the ring $S$ in degree
$0$.  That $C$ resolves $S$ over $R$ means that its homogeneous pieces are projective over $R$ and
that there is a quasi-isomorphism $\gamma : C \to S$; it extends $\beta$.  The quotient $R$ is given
as a $Q$-algebra with surjective structure map and kernel $(f)$; that $(f) \ne Q$ is not assumed.
Of $S$ it is assumed only that it is the homology of $B$, through $\beta$. -/
@[paper Avr98 "6.1.8"]
theorem exists_isQuasiIso_adjoinEvenVariables_baseChange
    (hz : ∀ j, (z j : (B.baseChange R).carrier) =
      ∑ i, algebraMap Q R (a i j) • ((1 : R) ⊗ₜ[Q] x i)) :
    (∀ n, Module.Projective R ((adjoinEvenVariables 1 odd_one r (B.baseChange R) z).grade n)) ∧
      ∃ γ : (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).carrier →ₐ[R] S,
        IsQuasiIso (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).grade
          (adjoinEvenVariables 1 odd_one r (B.baseChange R) z).differential
          (degreeZeroGrade S S) 0 γ.toRingHom ∧
        ∀ b, γ (adjoinEvenVariablesHom 1 odd_one r (B.baseChange R) z ((1 : R) ⊗ₜ[Q] b)) =
          β b := by
  have := B.projective_carrier_iff.2 hB
  have hBR : Module.Projective R (B.baseChange R).carrier :=
    inferInstanceAs (Module.Projective R (R ⊗[Q] B.carrier))
  exact ⟨projective_grade_adjoinEvenVariables 1 odd_one r _ z ((projective_carrier_iff _).1 hBR),
    B.exists_isQuasiIso_adjoinEvenVariables_baseChangeRelation hβ hx hdx hfa hB hf hR hker z
      fun j ↦ (hz j).trans (B.baseChangeRelation_eq_sum j).symm⟩

end Resolution

end DividedPowers.TateResolution.StrictCommDGAlgebra
