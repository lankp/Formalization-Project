/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.DerivationExtension
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableSequence
public import Preliminaries.DividedPowerAlgebra.TateResolution.StageNilpotent
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionLeibniz
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionUnique

/-!
# The homology sequence of a variable, on the stages of a divided power polynomial algebra

Let `P⟨X⟩` be a graded divided power polynomial algebra with a differential compatible with the
divided powers, `V` a finite set of variables whose subalgebra $P\langle V\rangle$ (AxiomMath's
stage `G.stage V`) is stable under the differential, and `x` a further variable with
$z=\partial x\in P\langle V\rangle$.  Then $P\langle V,x\rangle$ is, as a differential graded
algebra, the algebra obtained from $P\langle V\rangle$ by adjoining one variable, and the exact
homology sequences of one variable apply.  This file states their consequences on elements of
`P⟨X⟩`.

## Main results

* `…GradedDividedPowerPolynomial.exists_oddVariableExtension_comparison`,
  `…GradedDividedPowerPolynomial.exists_evenVariableAlgebra_comparison`: the comparison with
  AxiomMath's algebras `OddVariableExtension` and `EvenVariableAlgebra`.
* `…exists_d_eq_of_lt_of_odd`, `…exists_eq_mul_add_d_of_odd`, `…exists_d_eq_of_mul_of_odd`: the
  exact sequence of a variable of odd degree.
* `…exists_d_eq_of_even`: the exact sequence of a variable of even degree.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remarks 6.1.5 and 6.1.6.

## Tags

divided powers, Tate resolution, homology exact sequence
-/

public section

universe u v w

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [CommRing P]
  [Algebra R P] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜]
  [IsStrictlyGradedComm 𝒜] {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A}
  (G : GradedDividedPowerPolynomial 𝒜 γ ι) (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d]
  [IsCompatibleWithDifferential γ d]

/-- The stage on `V` is graded by its homogeneous elements, if there is a variable outside `V`. -/
theorem exists_stage_grading {V : Finset G.Variable} {j : G.Variable} (hj : j ∉ V) :
    ∃ (_ : Algebra R (G.stage V)) (𝒮 : ℕ → Submodule R (G.stage V)) (_ : GradedAlgebra 𝒮),
      ∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m := by
  obtain ⟨aS, -, 𝒮, gS, cS, δS, -, hoddc, hevenc⟩ := G.successor V j hj
  let _ : Algebra R (G.stage V) := aS
  let _ : GradedAlgebra 𝒮 := gS
  let _ : IsStrictlyGradedComm 𝒮 := cS
  refine ⟨aS, 𝒮, gS, fun m b ↦ ?_⟩
  rcases Nat.even_or_odd (j.1 + 1) with he | ho
  · have _ : Fact (Even (j.1 + 1)) := ⟨he⟩
    obtain ⟨e, he_coeff, -, he_grade, -⟩ := hevenc he
    rw [← he_coeff b, ← he_grade m (EvenVariableAlgebra.coeffEmbedding b)]
    exact (EvenVariableAlgebra.coeffEmbedding_mem_grade_iff 𝒮 (j.1 + 1) m b).symm
  · obtain ⟨e, he_coeff, -, he_grade, -⟩ := hoddc ho
    rw [← he_coeff b, ← he_grade m (OddVariableExtension.inclusion 𝒮 _ b),
      OddVariableExtension.mem_grade_iff]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    rw [show (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b).snd = (0 : G.stage V) from rfl]
    split_ifs <;> simp

/-- The homogeneous components of an element of the stage on `V` lie in the stage. -/
theorem gradedPart_mem_stage {V : Finset G.Variable} {x : A} (hx : x ∈ G.stage V) (m : ℕ) :
    gradedPart 𝒜 x m ∈ G.stage V := by
  let K : Subring A :=
    { carrier := {x | ∀ m, gradedPart 𝒜 x m ∈ G.stage V}
      mul_mem' := fun {a b} ha hb m ↦ by
        obtain ⟨s, hs⟩ := exists_gradedPart_decomposition 𝒜 a
        obtain ⟨t, ht⟩ := exists_gradedPart_decomposition 𝒜 b
        have hkey := gradedPart_mul_sum 𝒜 (s := s) (t := t) (gradedPart 𝒜 a) (gradedPart 𝒜 b) m
        rw [← hs, ← ht] at hkey
        rw [hkey]
        refine sum_mem fun i _ ↦ sum_mem fun k _ ↦ ?_
        exact gradedPart_mem_subring_of_mem_grade 𝒜 (SetLike.mul_mem_graded (gradedPart_mem 𝒜 a i)
          (gradedPart_mem 𝒜 b k)) _ (mul_mem (ha i) (hb k)) m
      one_mem' := gradedPart_mem_subring_of_mem_grade 𝒜 (SetLike.one_mem_graded 𝒜) _ (one_mem _)
      add_mem' := fun ha hb m ↦ by rw [gradedPart_add]; exact add_mem (ha m) (hb m)
      zero_mem' := fun m ↦ by rw [gradedPart_zero]; exact zero_mem _
      neg_mem' := fun ha m ↦ by rw [gradedPart_neg]; exact neg_mem (ha m) }
  exact stage_le (K := K)
    (fun p ↦ gradedPart_mem_subring_of_mem_grade 𝒜 (G.coefficient_mem p) _ (G.coeff_mem_stage V p))
    (fun i hi k hk ↦ gradedPart_mem_subring_of_mem_grade 𝒜 (G.variablePower_mem_grade i k hk) _
      (G.variablePower_mem_stage hi k)) hx m

/-- The differential of `P⟨X⟩` restricts to a stage which contains the boundaries of its variables,
and makes it a differential graded algebra. -/
theorem exists_stage_differential {V : Finset G.Variable}
    (hV : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) [aS : Algebra R (G.stage V)]
    (haS : ∀ r : R, (algebraMap R (G.stage V) r : A) = algebraMap R A r)
    (𝒮 : ℕ → Submodule R (G.stage V)) [GradedAlgebra 𝒮]
    (h𝒮 : ∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) :
    ∃ dS : G.stage V →ₗ[R] G.stage V, IsDifferentialGradedAlgebra 𝒮 dS ∧
      ∀ b, (dS b : A) = d b := by
  have hsmul (r : R) (b : G.stage V) : ((r • b : G.stage V) : A) = r • (b : A) := by
    rw [Algebra.smul_def, Subring.coe_mul, haS, ← Algebra.smul_def]
  have hstable (b : G.stage V) : d b ∈ G.stage V := by
    induction b using DirectSum.Decomposition.inductionOn 𝒮 with
    | zero => simp
    | add b b' hb hb' => rw [Subring.coe_add, map_add]; exact add_mem hb hb'
    | @homogeneous n b => exact G.d_mem_stage d hV ((h𝒮 n b).1 b.2) b.1.2
  refine ⟨{ toFun := fun b ↦ ⟨d b, hstable b⟩
            map_add' := fun b b' ↦ Subtype.ext (map_add d _ _)
            map_smul' := fun r b ↦ Subtype.ext (by simp [hsmul]) }, ?_, fun b ↦ rfl⟩
  refine { d_grade_zero := fun {x} hx ↦ Subtype.ext ?_, d_mem := fun {n x} hx ↦ ?_,
           d_sq_zero := fun x ↦ Subtype.ext ?_, leibniz := fun {i j x y} hx hy ↦ Subtype.ext ?_ }
  · exact IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜) ((h𝒮 0 x).1 hx)
  · exact (h𝒮 n _).2 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) ((h𝒮 (n + 1) x).1 hx))
  · exact IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) (x : A)
  · have := IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := d) ((h𝒮 i x).1 hx) ((h𝒮 j y).1 hy)
    simpa [hsmul] using this

omit [IsDifferentialGradedAlgebra 𝒜 d] in
/-- The restriction of the differential to a stage is compatible with the divided powers of the
stage. -/
theorem isCompatibleWithDifferential_stage {V : Finset G.Variable} [Algebra R (G.stage V)]
    (𝒮 : ℕ → Submodule R (G.stage V)) [GradedAlgebra 𝒮] [IsStrictlyGradedComm 𝒮]
    (h𝒮 : ∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) (δ : DividedPowerStructure 𝒮)
    (hδ : ∀ (n : ℕ) (b : G.stage V), b ∈ positiveEvenPart 𝒮 → (δ.dpow n b : A) = γ.dpow n (b : A))
    (dS : G.stage V →ₗ[R] G.stage V) (hdS : ∀ b, (dS b : A) = d b) :
    IsCompatibleWithDifferential δ dS where
  d_dpow {n x} hn hx := Subtype.ext (by
    have hx' : (x : A) ∈ positiveEvenPart 𝒜 := by
      clear hn
      induction hx using Submodule.iSup_induction' with
      | mem k x hx => exact Submodule.mem_iSup_of_mem k ((h𝒮 _ x).1 hx)
      | zero => exact Submodule.zero_mem _
      | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    rw [hdS, hδ n x hx, Subring.coe_mul, hdS, hδ _ x hx,
      IsCompatibleWithDifferential.d_dpow (γ := γ) hn hx'])

omit [IsCompatibleWithDifferential γ d] in
/-- The isomorphism with an exterior extension commutes with the differentials if it does so on the
coefficients and on the variable. -/
private theorem coe_oddVariableExtension_differential {V T : Finset G.Variable} {j : G.Variable}
    (hjd : d (G.generator j) ∈ G.stage V) [Algebra R (G.stage V)]
    (haS : ∀ r : R, (algebraMap R (G.stage V) r : A) = algebraMap R A r)
    {𝒮 : ℕ → Submodule R (G.stage V)} [GradedAlgebra 𝒮]
    {dS : G.stage V →ₗ[R] G.stage V}
    {dT : OddVariableExtension 𝒮 (j.1 + 1) →ₗ[R] OddVariableExtension 𝒮 (j.1 + 1)}
    [IsDifferentialGradedAlgebra (OddVariableExtension.grade 𝒮 (j.1 + 1)) dT]
    (e : OddVariableExtension 𝒮 (j.1 + 1) ≃+* G.stage T)
    (h𝒮 : ∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) (hdSd : ∀ b, (dS b : A) = d b)
    (hdTi : ∀ b, dT (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b) =
      OddVariableExtension.inclusion 𝒮 (j.1 + 1) (dS b))
    (hdTg : dT (OddVariableExtension.generator 𝒮 (j.1 + 1)) =
      OddVariableExtension.inclusion 𝒮 (j.1 + 1) ⟨d (G.generator j), hjd⟩)
    (he_coeff : ∀ b : G.stage V, (e (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b) : A) = b)
    (he_gen : (e (OddVariableExtension.generator 𝒮 (j.1 + 1)) : A) = G.generator j)
    (x : OddVariableExtension 𝒮 (j.1 + 1)) : (e (dT x) : A) = d (e x) := by
  have he_smul (r : R) (x) : (e (r • x) : A) = r • (e x : A) := by
    rw [Algebra.smul_def, map_mul, Subring.coe_mul,
      show algebraMap R (OddVariableExtension 𝒮 (j.1 + 1)) r =
        OddVariableExtension.inclusion 𝒮 _ (algebraMap R (G.stage V) r) from rfl, he_coeff, haS,
      ← Algebra.smul_def]
  have hv (v : G.stage V) : (e (dT (OddVariableExtension.inclusion 𝒮 (j.1 + 1) v *
      OddVariableExtension.generator 𝒮 (j.1 + 1))) : A) = d (v * G.generator j) := by
    induction v using DirectSum.Decomposition.inductionOn 𝒮 with
    | zero => simp
    | add v v' hv hv' =>
      rw [map_add, add_mul, map_add, map_add, Subring.coe_add, hv, hv', Subring.coe_add, add_mul,
        map_add]
    | @homogeneous m v =>
      rw [IsDifferentialGradedAlgebra.leibniz (d := dT)
          (OddVariableExtension.inclusion_mem_grade 𝒮 (j.1 + 1) m v.2)
          (OddVariableExtension.generator_mem_grade 𝒮 (j.1 + 1)),
        IsDifferentialGradedAlgebra.leibniz (𝒜 := 𝒜) (d := d) ((h𝒮 m v).1 v.2)
          (G.generator_mem_grade j), hdTi, hdTg, map_add, Subring.coe_add, he_smul, map_mul,
        map_mul, Subring.coe_mul, Subring.coe_mul, he_coeff, he_coeff, he_coeff, he_gen, hdSd]
  rw [OddVariableExtension.eq_inclusion_add_inclusion_mul_generator 𝒮 (j.1 + 1) x,
    map_add, map_add, Subring.coe_add, hv, hdTi, he_coeff, hdSd, map_add e,
    Subring.coe_add, map_mul e, Subring.coe_mul, he_coeff, he_coeff, he_gen, map_add]

/-- For a variable $x_j$ of odd degree outside `V`, the stage on `V` and $x_j$ is isomorphic, as a
differential graded algebra, to the algebra obtained from the stage on `V` by adjoining an exterior
variable with boundary $\partial x_j$. The differential is the one of
`existsUnique_differential_oddVariableExtension` (Stacks, Tag 09PM). -/
theorem exists_oddVariableExtension_comparison {V T : Finset G.Variable}
    (hV : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) {j : G.Variable} (hj : j ∉ V)
    (hT : ∀ a, a ∈ T ↔ a = j ∨ a ∈ V)
    (hjd : d (G.generator j) ∈ G.stage V) (hodd : Odd (G.varDegree j)) :
    ∃ (_ : Algebra R (G.stage V)) (𝒮 : ℕ → Submodule R (G.stage V)) (_ : GradedAlgebra 𝒮)
      (_ : IsStrictlyGradedComm 𝒮) (dS : G.stage V →ₗ[R] G.stage V)
      (_ : IsDifferentialGradedAlgebra 𝒮 dS)
      (dT : OddVariableExtension 𝒮 (j.1 + 1) →ₗ[R] OddVariableExtension 𝒮 (j.1 + 1))
      (_ : IsDifferentialGradedAlgebra (OddVariableExtension.grade 𝒮 (j.1 + 1)) dT)
      (e : OddVariableExtension 𝒮 (j.1 + 1) ≃+* G.stage T),
      (∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) ∧ (∀ b, (dS b : A) = d b) ∧
      (∀ b, dT (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b) =
        OddVariableExtension.inclusion 𝒮 (j.1 + 1) (dS b)) ∧
      dT (OddVariableExtension.generator 𝒮 (j.1 + 1)) =
        OddVariableExtension.inclusion 𝒮 (j.1 + 1) ⟨d (G.generator j), hjd⟩ ∧
      (∀ b : G.stage V, (e (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b) : A) = b) ∧
      (∀ m x, x ∈ OddVariableExtension.grade 𝒮 (j.1 + 1) m ↔ (e x : A) ∈ 𝒜 m) ∧
      ∀ x, (e (dT x) : A) = d (e x) := by
  obtain ⟨aS, haS, 𝒮, gS, cS, δS, hdp, hoddc, -⟩ := G.successor V j hj
  let _ : Algebra R (G.stage V) := aS
  let _ : GradedAlgebra 𝒮 := gS
  let _ : IsStrictlyGradedComm 𝒮 := cS
  let _ : DecidableEq G.Variable := Classical.decEq _
  obtain rfl : T = insert j V := Finset.ext fun a ↦ (hT a).trans Finset.mem_insert.symm
  obtain ⟨e, he_coeff, he_gen, he_grade, -⟩ := hoddc hodd
  have h𝒮 (m : ℕ) (b : G.stage V) : b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m := by
    rw [← he_coeff b, ← he_grade m (OddVariableExtension.inclusion 𝒮 _ b),
      OddVariableExtension.mem_grade_iff]
    refine ⟨fun h ↦ ⟨h, ?_⟩, fun h ↦ h.1⟩
    rw [show (OddVariableExtension.inclusion 𝒮 (j.1 + 1) b).snd = (0 : G.stage V) from rfl]
    split_ifs <;> simp
  obtain ⟨dS, hdS, hdSd⟩ := G.exists_stage_differential d hV haS 𝒮 h𝒮
  have hcomp := G.isCompatibleWithDifferential_stage d 𝒮 h𝒮 δS hdp dS hdSd
  have hz : (⟨d (G.generator j), hjd⟩ : G.stage V) ∈ 𝒮 (j.1 + 1 - 1) :=
    (h𝒮 _ _).2 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (G.generator_mem j))
  obtain ⟨dT, ⟨hdT, hdTi, hdTg, -⟩, -⟩ := existsUnique_differential_oddVariableExtension 𝒮 δS dS
    (j.1 + 1) (Nat.succ_pos _) hodd _ hz
    (Subtype.ext ((hdSd _).trans (IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _)))
  exact ⟨aS, 𝒮, gS, cS, dS, hdS, dT, hdT, e, h𝒮, hdSd, hdTi, hdTg, he_coeff, he_grade,
    G.coe_oddVariableExtension_differential d hjd haS e h𝒮 hdSd hdTi hdTg he_coeff he_gen⟩

/-- A boundary of a stage is a boundary under an isomorphism of complexes with the stage. -/
private theorem exists_mem_grade_eq_of_equiv {G : GradedDividedPowerPolynomial 𝒜 γ ι}
    {d : A →ₗ[R] A} {T : Finset G.Variable} {B : Type*} [Ring B] [Algebra R B]
    {ℬ : ℕ → Submodule R B} {D : B →ₗ[R] B} (e : B ≃+* G.stage T)
    (heg : ∀ m x, x ∈ ℬ m ↔ (e x : A) ∈ 𝒜 m) (hed : ∀ x, (e (D x) : A) = d (e x)) {m : ℕ} {y : B}
    (h : ∃ c ∈ G.stageGrade T m, d c = e y) : ∃ w ∈ ℬ m, D w = y := by
  obtain ⟨c, hc, hdc⟩ := h
  exact ⟨e.symm ⟨c, hc.2⟩, (heg _ _).2 (by simpa using hc.1),
    e.injective (Subtype.ext ((hed _).trans (by rw [e.apply_symm_apply]; exact hdc)))⟩

section Odd

variable {G} {d} {V T : Finset G.Variable} (hV : ∀ i ∈ V, d (G.generator i) ∈ G.stage V)
  {j : G.Variable} (hj : j ∉ V) (hT : ∀ a, a ∈ T ↔ a = j ∨ a ∈ V)
  (hjd : d (G.generator j) ∈ G.stage V) (hodd : Odd (G.varDegree j))

include hV hj hT hjd hodd

/-- A cycle of $P\langle V\rangle$ of degree less than $|z|$ which is a boundary in $P\langle
V,x\rangle$, `x` of odd degree, is a boundary in $P\langle V\rangle$. -/
theorem exists_d_eq_of_lt_of_odd {n : ℕ} (hn : n < j.1) {a : A} (ha : a ∈ G.stageGrade V n)
    (hda : d a = 0) (h : ∃ c ∈ G.stageGrade T (n + 1), d c = a) :
    ∃ c ∈ G.stageGrade V (n + 1), d c = a := by
  obtain ⟨aS, 𝒮, gS, cS, dS, hdS, dT, hdT, e, h𝒮, hdSd, hdTi, hdTg, he, heg, hed⟩ :=
    G.exists_oddVariableExtension_comparison d hV hj hT hjd hodd
  obtain ⟨c, hc, hdc⟩ := h
  let a' : gradeCycles 𝒮 dS n := gradeCycles.ofMem 𝒮 dS ⟨a, ha.2⟩ ((h𝒮 _ _).2 ha.1)
    (Subtype.ext ((hdSd _).trans hda))
  have h0 : (Submodule.Quotient.mk a' : gradeHomology 𝒮 dS n) = 0 := by
    refine (injective_iff_map_eq_zero _).1
      (OddVariableExtension.homologyMap_injective_of_lt 𝒮 dS j.1 dT hdTi hn) _ ?_
    rw [OddVariableExtension.homologyMap, gradeHomologyMap_mk, gradeHomology_mk_eq_zero_iff]
    exact exists_mem_grade_eq_of_equiv e heg hed ⟨c, hc, hdc.trans (he ⟨a, ha.2⟩).symm⟩
  obtain ⟨w, hw, hdw⟩ := (gradeHomology_mk_eq_zero_iff 𝒮 dS a').1 h0
  exact ⟨w, ⟨(h𝒮 _ _).1 hw, w.2⟩, (hdSd w).symm.trans (congrArg Subtype.val hdw)⟩

/-- A cycle of $P\langle V\rangle$ which is a boundary in $P\langle V,x\rangle$, `x` of odd degree,
is homologous to a multiple of $z=\partial x$ by a cycle ([Avr98, Remark 6.1.5]). -/
theorem exists_eq_mul_add_d_of_odd {n : ℕ} {a : A} (ha : a ∈ G.stageGrade V (j.1 + n))
    (hda : d a = 0) (h : ∃ c ∈ G.stageGrade T (j.1 + n + 1), d c = a) :
    ∃ b ∈ G.stageGrade V n, d b = 0 ∧ ∃ c ∈ G.stageGrade V (j.1 + n + 1),
      a = d (G.generator j) * b + d c := by
  obtain ⟨aS, 𝒮, gS, cS, dS, hdS, dT, hdT, e, h𝒮, hdSd, hdTi, hdTg, he, heg, hed⟩ :=
    G.exists_oddVariableExtension_comparison d hV hj hT hjd hodd
  obtain ⟨c, hc, hdc⟩ := h
  have hz : (⟨d (G.generator j), hjd⟩ : G.stage V) ∈ 𝒮 j.1 :=
    (h𝒮 _ _).2 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (G.generator_mem j))
  have hdz : dS ⟨d (G.generator j), hjd⟩ = 0 :=
    Subtype.ext ((hdSd _).trans (IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _))
  let a' : gradeCycles 𝒮 dS (j.1 + n) := gradeCycles.ofMem 𝒮 dS ⟨a, ha.2⟩ ((h𝒮 _ _).2 ha.1)
    (Subtype.ext ((hdSd _).trans hda))
  have hker : (Submodule.Quotient.mk a' : gradeHomology 𝒮 dS (j.1 + n)) ∈
      LinearMap.ker (OddVariableExtension.homologyMap 𝒮 dS j.1 dT hdTi (j.1 + n)) := by
    rw [LinearMap.mem_ker, OddVariableExtension.homologyMap, gradeHomologyMap_mk,
      gradeHomology_mk_eq_zero_iff]
    exact exists_mem_grade_eq_of_equiv e heg hed ⟨c, hc, hdc.trans (he ⟨a, ha.2⟩).symm⟩
  obtain ⟨q, hq⟩ := (OddVariableExtension.range_gradeHomologyMulLeft_eq_ker_homologyMap 𝒮 dS j.1
    dT hdTi _ hz hdz hdTg n).ge hker
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [gradeHomologyMulLeft, gradeHomologyMap_mk, gradeHomology_mk_eq_mk_iff] at hq
  obtain ⟨w, hw, hdw⟩ := hq
  have hdw' : d (w : A) = d (G.generator j) * (((b : 𝒮 n) : G.stage V) : A) - a :=
    (hdSd w).symm.trans (congrArg Subtype.val hdw)
  refine ⟨((b : 𝒮 n) : G.stage V), ⟨(h𝒮 _ _).1 (b : 𝒮 n).2, ((b : 𝒮 n) : G.stage V).2⟩,
    (hdSd _).symm.trans (congrArg Subtype.val b.2), -w,
    Submodule.neg_mem _ ⟨(h𝒮 _ _).1 hw, w.2⟩, ?_⟩
  rw [map_neg, hdw']
  abel

/-- Let `a` be a cycle of degree `n` of $P\langle V\rangle$ such that $za$ is a boundary, for
$z=\partial x$ and `x` of odd degree. If the homology of $P\langle V,x\rangle$ vanishes in degree
$n+|x|$, then `a` is a boundary ([Avr98, Remark 6.1.5]). -/
theorem exists_d_eq_of_mul_of_odd {n : ℕ} {a : A} (ha : a ∈ G.stageGrade V n) (hda : d a = 0)
    (hza : ∃ c ∈ G.stageGrade V (j.1 + n + 1), d c = d (G.generator j) * a)
    (h : ∀ y ∈ G.stageGrade T (n + (j.1 + 1)), d y = 0 →
      ∃ c ∈ G.stageGrade T (n + (j.1 + 1) + 1), d c = y) :
    ∃ c ∈ G.stageGrade V (n + 1), d c = a := by
  obtain ⟨aS, 𝒮, gS, cS, dS, hdS, dT, hdT, e, h𝒮, hdSd, hdTi, hdTg, he, heg, hed⟩ :=
    G.exists_oddVariableExtension_comparison d hV hj hT hjd hodd
  obtain ⟨c, hc, hdc⟩ := hza
  have hz : (⟨d (G.generator j), hjd⟩ : G.stage V) ∈ 𝒮 j.1 :=
    (h𝒮 _ _).2 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (G.generator_mem j))
  have hdz : dS ⟨d (G.generator j), hjd⟩ = 0 :=
    Subtype.ext ((hdSd _).trans (IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _))
  let a' : gradeCycles 𝒮 dS n := gradeCycles.ofMem 𝒮 dS ⟨a, ha.2⟩ ((h𝒮 _ _).2 ha.1)
    (Subtype.ext ((hdSd _).trans hda))
  have hker : (Submodule.Quotient.mk a' : gradeHomology 𝒮 dS n) ∈
      LinearMap.ker (gradeHomologyMulLeft 𝒮 dS _ hz hdz n) := by
    rw [LinearMap.mem_ker, gradeHomologyMulLeft, gradeHomologyMap_mk,
      gradeHomology_mk_eq_zero_iff]
    exact ⟨⟨c, hc.2⟩, (h𝒮 _ _).2 hc.1, Subtype.ext ((hdSd _).trans hdc)⟩
  obtain ⟨q, hq⟩ := (OddVariableExtension.range_homologyCoeff_eq_ker_gradeHomologyMulLeft 𝒮 dS
    j.1 dT hdTi _ hz hdz hdTg n).ge hker
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hy0 : (Submodule.Quotient.mk y : gradeHomology _ dT (n + (j.1 + 1))) = 0 := by
    rw [gradeHomology_mk_eq_zero_iff]
    obtain ⟨c, hc, hdc⟩ := h _ ⟨(heg _ _).1 (gradeCycles.coe_mem y), (e _).2⟩
      ((hed _).symm.trans (by rw [gradeCycles.differential_coe]; simp))
    exact ⟨e.symm ⟨c, hc.2⟩, (heg _ _).2 (by simpa using hc.1),
      e.injective (Subtype.ext ((hed _).trans (by rw [e.apply_symm_apply]; exact hdc)))⟩
  rw [hy0, map_zero, eq_comm, gradeHomology_mk_eq_zero_iff] at hq
  obtain ⟨w, hw, hdw⟩ := hq
  exact ⟨w, ⟨(h𝒮 _ _).1 hw, w.2⟩, (hdSd w).symm.trans (congrArg Subtype.val hdw)⟩

end Odd

/-- For a variable `x` of even degree,
$\partial(x^{(k)}c)=x^{(k-1)}\,\sigma(c)\,\partial x+x^{(k)}\,\partial c$, where
$\sigma(c)=(-1)^{|c|}c$ and the first term is `0` for $k=0$. -/
theorem d_variablePower_mul_of_even {j : G.Variable} (heven : Even (G.varDegree j)) (k : ℕ)
    (c : A) :
    d (G.variablePower j k * c) = (if k = 0 then 0 else
      G.variablePower j (k - 1) * (signRingHom 𝒜 1 c * d (G.generator j))) +
        G.variablePower j k * d c := by
  have hz : d (G.generator j) ∈ 𝒜 j.1 := IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜)
    (G.generator_mem j)
  have hcomm (k : ℕ) (y : A) : G.variablePower j k * y = y * G.variablePower j k := by
    rw [mul_eq_signRingHom_mul (G.variablePower_mem_grade j k fun ho ↦
      absurd heven (Nat.not_even_iff_odd.2 ho)), signRingHom_eq_self_of_even (heven.mul_left k)]
  have hσ : signRingHom 𝒜 j.1 c = signRingHom 𝒜 1 c := by
    obtain ⟨q, hq⟩ : ∃ q, j.1 = 1 + 2 * q := by
      have h : Even (j.1 + 1) := heven
      obtain ⟨q, hq⟩ := h
      exact ⟨q - 1, by lia⟩
    rw [hq, signRingHom_add_of_even 1 (even_two_mul q)]
  rw [differential_mul_signRingHom 𝒜 d, signRingHom_eq_self_of_mem_even 1 (heven.mul_left k)
    (G.variablePower_mem_grade j k fun ho ↦ absurd heven (Nat.not_even_iff_odd.2 ho))]
  congr 1
  cases k with
  | zero =>
    rw [variablePower_zero, IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := 𝒜)
      SetLike.GradedOne.one_mem]
    simp
  | succ k =>
    rw [ite_eq_right k.succ_ne_zero, Nat.succ_sub_one, G.variablePower_of_even heven (k + 1),
      IsCompatibleWithDifferential.d_dpow k.succ_ne_zero (G.generator_mem_positiveEvenPart heven),
      Nat.succ_sub_one, ← G.variablePower_of_even heven, ← hcomm, mul_assoc,
      mul_eq_signRingHom_mul hz, hσ]

private theorem coe_evenVariableAlgebra_monomial {V T : Finset G.Variable} {j : G.Variable}
    (heven : Even (G.varDegree j)) [Fact (Even (j.1 + 1))] [Algebra R (G.stage V)]
    {𝒮 : ℕ → Submodule R (G.stage V)} [GradedAlgebra 𝒮] [IsStrictlyGradedComm 𝒮]
    (δS : DividedPowerStructure 𝒮) (e : EvenVariableAlgebra (G.stage V) ≃+* G.stage T)
    (he_coeff : ∀ b : G.stage V, (e (EvenVariableAlgebra.coeffEmbedding b) : A) = b)
    (he_gen : (e (EvenVariableAlgebra.monomial 1 1) : A) = G.generator j)
    (he_dpow : ∀ (k : ℕ) (x : EvenVariableAlgebra (G.stage V)),
      x ∈ positiveEvenPart (EvenVariableAlgebra.grade 𝒮 (j.1 + 1)) → γ.dpow k (e x : A) =
        (e ((evenVariableDividedPowerStructure (j.1 + 1) (Nat.zero_lt_succ j.1) δS).dpow k x) : A))
    (k : ℕ) (c : G.stage V) :
    (e (EvenVariableAlgebra.monomial k c) : A) = G.variablePower j k * c := by
  have hmem1 : EvenVariableAlgebra.monomial 1 (1 : G.stage V) ∈
      positiveEvenPart (EvenVariableAlgebra.grade 𝒮 (j.1 + 1)) := by
    obtain ⟨q, hq⟩ := heven
    have hq' : j.1 + 1 = 2 * q := by rw [← two_mul] at hq; exact hq
    refine mem_positiveEvenPart_of_mem_grade _ (d := q) (by lia) ?_
    rw [← hq']
    simpa using EvenVariableAlgebra.monomial_one_mem_grade 𝒮 (j.1 + 1) 1
  have h := he_dpow k _ hmem1
  rw [he_gen, dpow_monomial_one (j.1 + 1) (Nat.succ_pos _) δS k 1 Nat.one_pos,
    show dividedPowerMonomialCoefficient k 1 = 1 by
      simp [dividedPowerMonomialCoefficient, Nat.div_self k.factorial_pos],
    Nat.mul_one, one_smul] at h
  rw [G.variablePower_of_even heven k, h, ← he_coeff c, ← Subring.coe_mul, ← map_mul,
    EvenVariableAlgebra.coeffEmbedding_apply, EvenVariableAlgebra.monomial_mul_monomial]
  simp

private theorem coe_signRingHom_stage {V : Finset G.Variable} [Algebra R (G.stage V)]
    (haS : ∀ r : R, (algebraMap R (G.stage V) r : A) = algebraMap R A r)
    {𝒮 : ℕ → Submodule R (G.stage V)} [GradedAlgebra 𝒮]
    (h𝒮 : ∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) (c : G.stage V) :
    ((signRingHom 𝒮 1 c : G.stage V) : A) = signRingHom 𝒜 1 (c : A) := by
  induction c using DirectSum.Decomposition.inductionOn 𝒮 with
  | zero => simp
  | add c c' hc hc' => rw [map_add, Subring.coe_add, hc, hc', Subring.coe_add, map_add]
  | @homogeneous m c =>
    rw [signRingHom_of_mem 𝒮 1 m c.2, signRingHom_of_mem 𝒜 1 m ((h𝒮 m c).1 c.2),
      Algebra.smul_def, Subring.coe_mul, haS, ← Algebra.smul_def]

/-- For a variable $x_j$ of even degree outside `V`, the stage on `V` and $x_j$ is isomorphic, as a
differential graded algebra, to the algebra obtained from the stage on `V` by adjoining a divided
power variable with boundary $\partial x_j$, with AxiomMath's `evenPolynomialDifferential` (Stacks,
Tag 09PM). -/
theorem exists_evenVariableAlgebra_comparison {V T : Finset G.Variable}
    (hV : ∀ i ∈ V, d (G.generator i) ∈ G.stage V) {j : G.Variable} (hj : j ∉ V)
    (hT : ∀ a, a ∈ T ↔ a = j ∨ a ∈ V)
    (hjd : d (G.generator j) ∈ G.stage V) (heven : Even (G.varDegree j)) :
    ∃ (_ : Algebra R (G.stage V)) (𝒮 : ℕ → Submodule R (G.stage V)) (_ : GradedAlgebra 𝒮)
      (_ : IsStrictlyGradedComm 𝒮) (dS : G.stage V →ₗ[R] G.stage V)
      (_ : IsDifferentialGradedAlgebra 𝒮 dS)
      (e : EvenVariableAlgebra (G.stage V) ≃+* G.stage T),
      (∀ m (b : G.stage V), b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m) ∧ (∀ b, (dS b : A) = d b) ∧
      (∀ b : G.stage V, (e (EvenVariableAlgebra.coeffEmbedding b) : A) = b) ∧
      (∀ m x, x ∈ EvenVariableAlgebra.grade 𝒮 (j.1 + 1) m ↔ (e x : A) ∈ 𝒜 m) ∧
      ∀ x, (e (evenPolynomialDifferential 𝒮 dS ⟨d (G.generator j), hjd⟩ x) : A) = d (e x) := by
  obtain ⟨aS, haS, 𝒮, gS, cS, δS, hdp, -, hevenc⟩ := G.successor V j hj
  let _ : Algebra R (G.stage V) := aS
  let _ : GradedAlgebra 𝒮 := gS
  let _ : IsStrictlyGradedComm 𝒮 := cS
  let _ : DecidableEq G.Variable := Classical.decEq _
  have _ : Fact (Even (j.1 + 1)) := ⟨heven⟩
  obtain rfl : T = insert j V := Finset.ext fun a ↦ (hT a).trans Finset.mem_insert.symm
  obtain ⟨e, he_coeff, he_gen, he_grade, he_dpow⟩ := hevenc heven
  have h𝒮 (m : ℕ) (b : G.stage V) : b ∈ 𝒮 m ↔ (b : A) ∈ 𝒜 m := by
    rw [← he_coeff b, ← he_grade m (EvenVariableAlgebra.coeffEmbedding b)]
    exact (EvenVariableAlgebra.coeffEmbedding_mem_grade_iff 𝒮 (j.1 + 1) m b).symm
  obtain ⟨dS, hdS, hdSd⟩ := G.exists_stage_differential d hV haS 𝒮 h𝒮
  refine ⟨aS, 𝒮, gS, cS, dS, hdS, e, h𝒮, hdSd, he_coeff, he_grade, ?_⟩
  have hmono (k : ℕ) (c : G.stage V) :
      (e (EvenVariableAlgebra.monomial k c) : A) = G.variablePower j k * c :=
    G.coe_evenVariableAlgebra_monomial heven δS e he_coeff he_gen he_dpow k c
  intro x
  induction x using EvenVariableAlgebra.induction_on with
  | zero => simp
  | add k c y hy =>
    rw [map_add, map_add, Subring.coe_add, hy, map_add, Subring.coe_add, map_add]
    congr 1
    rw [evenPolynomialDifferential_monomial, map_add, Subring.coe_add, hmono, hmono, hdSd,
      G.d_variablePower_mul_of_even d heven k c]
    cases k with
    | zero => simp
    | succ k =>
      rw [ite_eq_right k.succ_ne_zero, hmono, Subring.coe_mul,
        G.coe_signRingHom_stage haS h𝒮, Nat.succ_sub_one, add_comm]
      simp

section Even

variable {G} {d} {V T : Finset G.Variable} (hV : ∀ i ∈ V, d (G.generator i) ∈ G.stage V)
  {j : G.Variable} (hj : j ∉ V) (hT : ∀ a, a ∈ T ↔ a = j ∨ a ∈ V)
  (hjd : d (G.generator j) ∈ G.stage V) (heven : Even (G.varDegree j))

include hV hj hT hjd heven

/-- A cycle of $P\langle V\rangle$ of degree $|z|+n$ which is a boundary in $P\langle V,x\rangle$,
`x` of even degree with $z=\partial x$, is a boundary in $P\langle V\rangle$ if the homology of
$P\langle V,x\rangle$ vanishes in degree `n` ([Avr98, Remark 6.1.6]). -/
theorem exists_d_eq_of_even {n : ℕ} {a : A} (ha : a ∈ G.stageGrade V (j.1 + n)) (hda : d a = 0)
    (h : ∃ c ∈ G.stageGrade T (j.1 + n + 1), d c = a)
    (h' : ∀ y ∈ G.stageGrade T n, d y = 0 → ∃ c ∈ G.stageGrade T (n + 1), d c = y) :
    ∃ c ∈ G.stageGrade V (j.1 + n + 1), d c = a := by
  obtain ⟨aS, 𝒮, gS, cS, dS, hdS, e, h𝒮, hdSd, he, heg, hed⟩ :=
    G.exists_evenVariableAlgebra_comparison d hV hj hT hjd heven
  obtain ⟨c, hc, hdc⟩ := h
  have hj1 : Odd j.1 := by
    have : Even (j.1 + 1) := heven
    grind
  have hz : (⟨d (G.generator j), hjd⟩ : G.stage V) ∈ 𝒮 j.1 :=
    (h𝒮 _ _).2 (IsDifferentialGradedAlgebra.d_mem (𝒜 := 𝒜) (G.generator_mem j))
  have hdz : dS ⟨d (G.generator j), hjd⟩ = 0 :=
    Subtype.ext ((hdSd _).trans (IsDifferentialGradedAlgebra.d_sq_zero (𝒜 := 𝒜) _))
  let a' : gradeCycles 𝒮 dS (j.1 + n) := gradeCycles.ofMem 𝒮 dS ⟨a, ha.2⟩ ((h𝒮 _ _).2 ha.1)
    (Subtype.ext ((hdSd _).trans hda))
  have hker : (Submodule.Quotient.mk a' : gradeHomology 𝒮 dS (j.1 + n)) ∈
      LinearMap.ker (EvenVariableAlgebra.homologyMap 𝒮 dS j.1 ⟨d (G.generator j), hjd⟩
        (j.1 + n)) := by
    rw [LinearMap.mem_ker, EvenVariableAlgebra.homologyMap, gradeHomologyMap_mk,
      gradeHomology_mk_eq_zero_iff]
    exact exists_mem_grade_eq_of_equiv e heg hed ⟨c, hc, hdc.trans (he ⟨a, ha.2⟩).symm⟩
  obtain ⟨q, hq⟩ := (EvenVariableAlgebra.range_homologyConnecting_eq_ker_homologyMap 𝒮 dS j.1 _
    hz hdz hj1 n).ge hker
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hy0 : (Submodule.Quotient.mk y : gradeHomology (EvenVariableAlgebra.grade 𝒮 (j.1 + 1))
      (evenPolynomialDifferential 𝒮 dS ⟨d (G.generator j), hjd⟩) n) = 0 := by
    rw [gradeHomology_mk_eq_zero_iff]
    exact exists_mem_grade_eq_of_equiv e heg hed
      (h' _ ⟨(heg _ _).1 (gradeCycles.coe_mem y), (e _).2⟩
        ((hed _).symm.trans (by rw [gradeCycles.differential_coe]; simp)))
  rw [hy0, map_zero, eq_comm, gradeHomology_mk_eq_zero_iff] at hq
  obtain ⟨w, hw, hdw⟩ := hq
  exact ⟨w, ⟨(h𝒮 _ _).1 hw, w.2⟩, (hdSd w).symm.trans (congrArg Subtype.val hdw)⟩

end Even

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
