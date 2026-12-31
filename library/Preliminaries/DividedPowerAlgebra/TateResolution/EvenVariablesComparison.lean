/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinEvenVariables
public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenUniversalProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomDifferential

/-!
# A step of the tower killing finitely many cycles of odd degree

A step of the tower that builds an acyclic closure ([Avr98, Construction 6.3.1]) adjoins to a
divided power differential graded algebra $A$ a family of divided power variables killing a family
of cycles of one degree; it is AxiomMath's `tateStepDatum` (Stacks, Tag 09PN), characterized by a
mapping property.  For a finite family of cycles $z_1, \dots, z_r$ of odd degree, the step is
identified with the algebra $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ obtained by
adjoining the variables one at a time.

## Main results

* `DividedPowers.TateResolution.TateDatum.exists_ringHom_adjoinEvenVariables`,
  `TateDatum.ringHom_ext_adjoinEvenVariables`: the mapping property of
  $A\langle x_1, \dots, x_r\rangle$: a ring map out of it is given by, and determined by, its
  restriction to $A$ and the images of the divided powers of the variables.
* `DividedPowers.TateResolution.exists_algHom_adjoinEvenVariables_of_isSetVariableExtension`: an
  extension of $A$ by a finite family of divided power variables of even degree with
  $\partial x_i = z_i$ is isomorphic, as a differential graded algebra over $A$, to
  $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$.
* `cycles_tateStepDatum_le_boundaries_of_adjoinEvenVariables`:
  the algebra of the step has no
  homology in a degree in which $A\langle x_1, \dots, x_r\rangle$ has none.
* `DividedPowers.TateResolution.TateStageData.tateStepHom_bijective_of_isEmpty`: a step killing
  no cycle is an isomorphism.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.1.7 and Construction 6.3.1.
* [Stacks] The Stacks Project, Tags 09PI, 09PN and 0F4I.

## Tags

Tate resolution, divided power variable, mapping property
-/

public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] TateDatum.dga TateDatum.compatible

open EvenVariableAlgebra

/-! ### The mapping property -/

section MappingProperty

variable {R : Type u} [CommRing R]

/-- Two ring maps out of $A\langle x\rangle$ that agree on $A$ and on the divided powers $x^{(n)}$
are equal. -/
theorem EvenVariableAlgebra.ringHom_ext {A D : Type*} [Ring A] [Ring D]
    {F₁ F₂ : EvenVariableAlgebra A →+* D}
    (hc : ∀ a : A, F₁ (coeffEmbedding a) = F₂ (coeffEmbedding a))
    (hm : ∀ n : ℕ, F₁ (monomial n 1) = F₂ (monomial n 1)) : F₁ = F₂ := by
  refine RingHom.ext fun x ↦ ?_
  induction x using EvenVariableAlgebra.induction_on with
  | zero => rw [map_zero, map_zero]
  | add n a x hx =>
    rw [map_add, map_add, hx, ← mul_one a, ← coeffEmbedding_mul_monomial, map_mul, map_mul, hc, hm]

/-- The mapping property of $A\langle x\rangle$, existence: a ring map $g$ out of $A$ preserving
the degrees and an element $\tau$ of degree $d + 1$ of a graded divided power algebra extend to a
ring map out of $A\langle x\rangle$ that preserves the degrees and sends $x^{(n)}$ to
$\tau^{(n)}$.  It is AxiomMath's `evenLift` (Stacks, Tag 09PI). -/
theorem TateDatum.exists_ringHom_adjoinEvenVariable (B : TateDatum.{u, v} R) (d : ℕ) (hd : Odd d)
    (z : B.cycles d) (D : GradedDPAlgebra.{u, w} R) (g : B.algebra.carrier →+* D.carrier)
    (hg : ∀ m, ∀ a ∈ B.algebra.grade m, g a ∈ D.grade m) (τ : D.carrier)
    (hτ : τ ∈ D.grade (d + 1)) :
    ∃ F : (B.adjoinEvenVariable d hd z).algebra.carrier →+* D.carrier,
      (∀ a, F ((B.adjoinEvenVariableHom d hd z).hom a) = g a) ∧
      (∀ n : ℕ, F ((B.adjoinEvenVariable d hd z).algebra.gamma.dpow n
        (B.adjoinEvenVariableGenerator d hd z)) = D.gamma.dpow n τ) ∧
      ∀ m, ∀ x ∈ (B.adjoinEvenVariable d hd z).algebra.grade m, F x ∈ D.grade m :=
  ⟨evenLift B.algebra.grade D.grade (d + 1) d.succ_pos hd.add_one g hg D.gamma τ hτ,
    evenLift_coeffEmbedding B.algebra.grade D.grade (d + 1) d.succ_pos hd.add_one g hg D.gamma τ hτ,
    fun n ↦ (congrArg _ (B.dpow_adjoinEvenVariableGenerator d hd z n)).trans
      (evenLift_monomial_one B.algebra.grade D.grade (d + 1) d.succ_pos hd.add_one g hg D.gamma τ
        hτ n),
    evenLift_mem_grade B.algebra.grade D.grade (d + 1) d.succ_pos hd.add_one g hg D.gamma τ hτ⟩

/-- The mapping property of $A\langle x\rangle$, uniqueness: two ring maps out of
$A\langle x\rangle$ that agree on $A$ and on the divided powers of $x$ are equal. -/
theorem TateDatum.ringHom_ext_adjoinEvenVariable (B : TateDatum.{u, v} R) (d : ℕ) (hd : Odd d)
    (z : B.cycles d) {D : Type w} [Ring D]
    {F₁ F₂ : (B.adjoinEvenVariable d hd z).algebra.carrier →+* D}
    (hB : ∀ a, F₁ ((B.adjoinEvenVariableHom d hd z).hom a) =
      F₂ ((B.adjoinEvenVariableHom d hd z).hom a))
    (hgen : ∀ n : ℕ, F₁ ((B.adjoinEvenVariable d hd z).algebra.gamma.dpow n
        (B.adjoinEvenVariableGenerator d hd z)) =
      F₂ ((B.adjoinEvenVariable d hd z).algebra.gamma.dpow n
        (B.adjoinEvenVariableGenerator d hd z))) : F₁ = F₂ :=
  EvenVariableAlgebra.ringHom_ext hB fun n ↦
    ((congrArg F₁ (B.dpow_adjoinEvenVariableGenerator d hd z n)).symm.trans (hgen n)).trans
      (congrArg F₂ (B.dpow_adjoinEvenVariableGenerator d hd z n))

/-- The mapping property of $A\langle x_1, \dots, x_r\rangle$, existence: a ring map $g$ out of $A$
preserving the degrees and elements $\tau_1, \dots, \tau_r$ of degree $d + 1$ of a graded divided
power algebra extend to a ring map out of $A\langle x_1, \dots, x_r\rangle$ that preserves the
degrees and sends $x_i^{(n)}$ to $\tau_i^{(n)}$. -/
theorem TateDatum.exists_ringHom_adjoinEvenVariables (d : ℕ) (hd : Odd d) (r : ℕ)
    (B : TateDatum.{u, v} R) (z : Fin r → B.cycles d) (D : GradedDPAlgebra.{u, w} R)
    (g : B.algebra.carrier →+* D.carrier) (hg : ∀ m, ∀ a ∈ B.algebra.grade m, g a ∈ D.grade m)
    (τ : Fin r → D.carrier) (hτ : ∀ i, τ i ∈ D.grade (d + 1)) :
    ∃ F : (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier →+* D.carrier,
      (∀ a, F ((TateDatum.adjoinEvenVariablesHom d hd r B z).hom a) = g a) ∧
      (∀ (i : Fin r) (n : ℕ), F ((TateDatum.adjoinEvenVariables d hd r B z).algebra.gamma.dpow n
        (TateDatum.adjoinEvenVariablesGenerator d hd r B z i)) = D.gamma.dpow n (τ i)) ∧
      ∀ m, ∀ x ∈ (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade m, F x ∈ D.grade m := by
  induction r generalizing B with
  | zero => exact ⟨g, fun _ ↦ rfl, fun i ↦ i.elim0, hg⟩
  | succ r ih =>
    obtain ⟨g', hg'1, hg'2, hg'3⟩ :=
      B.exists_ringHom_adjoinEvenVariable d hd (z 0) D g hg (τ 0) (hτ 0)
    obtain ⟨F, hF1, hF2, hF3⟩ := ih (B.adjoinEvenVariable d hd (z 0)) _ g' hg'3
      (fun i ↦ τ i.succ) fun i ↦ hτ i.succ
    refine ⟨F, fun a ↦ (hF1 _).trans (hg'1 a), Fin.cases (fun n ↦ ?_) hF2, hF3⟩
    exact (congrArg F (B.dpow_adjoinEvenVariablesGenerator_zero d hd r z n)).trans
      ((hF1 _).trans (hg'2 n))

/-- The mapping property of $A\langle x_1, \dots, x_r\rangle$, uniqueness: two ring maps out of
$A\langle x_1, \dots, x_r\rangle$ that agree on $A$ and on the divided powers of the variables are
equal. -/
theorem TateDatum.ringHom_ext_adjoinEvenVariables (d : ℕ) (hd : Odd d) (r : ℕ)
    (B : TateDatum.{u, v} R) (z : Fin r → B.cycles d) {D : Type w} [Ring D]
    {F₁ F₂ : (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier →+* D}
    (hB : ∀ a, F₁ ((TateDatum.adjoinEvenVariablesHom d hd r B z).hom a) =
      F₂ ((TateDatum.adjoinEvenVariablesHom d hd r B z).hom a))
    (hgen : ∀ (i : Fin r) (n : ℕ),
      F₁ ((TateDatum.adjoinEvenVariables d hd r B z).algebra.gamma.dpow n
        (TateDatum.adjoinEvenVariablesGenerator d hd r B z i)) =
      F₂ ((TateDatum.adjoinEvenVariables d hd r B z).algebra.gamma.dpow n
        (TateDatum.adjoinEvenVariablesGenerator d hd r B z i))) : F₁ = F₂ := by
  induction r generalizing B with
  | zero => exact RingHom.ext hB
  | succ r ih =>
    refine ih (B.adjoinEvenVariable d hd (z 0)) _ (fun a' ↦ ?_) fun i n ↦ hgen i.succ n
    exact DFunLike.congr_fun (B.ringHom_ext_adjoinEvenVariable d hd (z 0)
      (F₁ := F₁.comp (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        _).hom.toRingHom)
      (F₂ := F₂.comp (TateDatum.adjoinEvenVariablesHom d hd r (B.adjoinEvenVariable d hd (z 0))
        _).hom.toRingHom) hB fun n ↦
      ((congrArg F₁ (B.dpow_adjoinEvenVariablesGenerator_zero d hd r z n)).symm.trans
        (hgen 0 n)).trans (congrArg F₂ (B.dpow_adjoinEvenVariablesGenerator_zero d hd r z n))) a'

end MappingProperty

/-! ### Comparison of a step of the tower with $A\langle x_1, \dots, x_r\rangle$ -/

section Comparison

/-- Two ring maps out of an extension of $A$ by a family of divided power variables of one degree
that agree on $A$, on the variables and on the divided powers of the variables are equal
(Stacks, Tag 0F4I). -/
theorem IsSetVariableExtension.ringHom_ext {R A C J D : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring C] [Algebra R C] [Ring D]
    {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    {γ : DividedPowerStructure Aᵢ} {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ]
    [IsStrictlyGradedComm Cᵢ] {δ : DividedPowerStructure Cᵢ} {ι : A →ₐ[R] C} {T : J → C} {d : ℕ}
    {hd : 0 < d} (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd) {φ ψ : C →+* D}
    (hcoeff : ∀ a, φ (ι a) = ψ (ι a)) (hgen : ∀ j, φ (T j) = ψ (T j))
    (hdpow : ∀ j n, φ (δ.dpow n (T j)) = ψ (δ.dpow n (T j))) : φ = ψ := by
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨S, hS⟩ := hC.finite_support x
  exact finiteVariableStage_map_mem_subring δ ι T S (AlgHom.id R C) (φ.eqLocus ψ) hcoeff
    (fun j _ ↦ hgen j) (fun j _ n ↦ hdpow j n) hS

variable {R : Type u} [CommRing R]

/-- An extension $C$ of $A$ by a finite family $(T_j)$ of divided power variables of even degree
$d + 1$ is isomorphic to $A\langle x_1, \dots, x_r\rangle$: there is a bijective ring map
$C \to A\langle x_1, \dots, x_r\rangle$ that restricts to the inclusion on $A$, sends the variables
to the variables and is compatible with the degrees and the divided powers.  Rests on AxiomMath's
`IsSetVariableExtension.existsUnique_ringHom` (Stacks, Tag 0F4I). -/
theorem exists_ringHom_adjoinEvenVariables_of_isSetVariableExtension (B C : TateDatum.{u, v} R)
    (ι : GradedDPHom B.algebra C.algebra) {J : Type w} (T : J → C.algebra.carrier) (d : ℕ)
    (hd : Odd d) {r : ℕ} (z : Fin r → B.cycles d) (ε : Fin r ≃ J)
    (hC : IsSetVariableExtension B.algebra.grade B.algebra.gamma C.algebra.grade C.algebra.gamma
      ι.hom T (d + 1) d.succ_pos) :
    ∃ G : C.algebra.carrier →+* (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier,
      Function.Bijective G ∧
      (∀ a, G (ι.hom a) = (TateDatum.adjoinEvenVariablesHom d hd r B z).hom a) ∧
      (∀ i, G (T (ε i)) = TateDatum.adjoinEvenVariablesGenerator d hd r B z i) ∧
      (∀ (m : ℕ) (x : C.algebra.carrier),
        G x ∈ (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade m ↔
          x ∈ C.algebra.grade m) ∧
      ∀ (n : ℕ), ∀ x ∈ positiveEvenPart C.algebra.grade,
        (TateDatum.adjoinEvenVariables d hd r B z).algebra.gamma.dpow n (G x) =
          G (C.algebra.gamma.dpow n x) := by
  obtain ⟨G, ⟨hG1, hG2, hG3, hG4⟩, -⟩ := hC.existsUnique_ringHom
    (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade
    (TateDatum.adjoinEvenVariables d hd r B z).algebra.gamma
    (TateDatum.adjoinEvenVariablesHom d hd r B z).hom.toRingHom
    (fun j ↦ TateDatum.adjoinEvenVariablesGenerator d hd r B z (ε.symm j))
    (TateDatum.adjoinEvenVariablesHom d hd r B z).map_grade
    (TateDatum.adjoinEvenVariablesHom d hd r B z).map_dpow
    fun j ↦ TateDatum.adjoinEvenVariablesGenerator_mem_grade d hd r B z _
  obtain ⟨F, hF1, hF2, hF3⟩ := TateDatum.exists_ringHom_adjoinEvenVariables d hd r B z C.algebra
    ι.hom.toRingHom ι.map_grade (fun i ↦ T (ε i)) fun i ↦ hC.generator_mem _
  have hT (j : J) : T j ∈ positiveEvenPart C.algebra.grade :=
    mem_positiveEvenPart_of_even _ (d + 1) d.succ_pos hd.add_one (hC.generator_mem j)
  have hG2' (i : Fin r) : G (T (ε i)) = TateDatum.adjoinEvenVariablesGenerator d hd r B z i :=
    (hG2 (ε i)).trans (congrArg _ (ε.symm_apply_apply i))
  have hdpow (j : J) (n : ℕ) : F (G (C.algebra.gamma.dpow n (T j))) =
      C.algebra.gamma.dpow n (T j) := by
    rw [← hG4 n _ (hT j), hG2, hF2, ε.apply_symm_apply]
  have hFG : F.comp G = RingHom.id _ := hC.ringHom_ext
    (fun a ↦ (congrArg F (hG1 a)).trans (hF1 a))
    (fun j ↦ by simpa [C.algebra.gamma.dpow_one (hT j)] using hdpow j 1) hdpow
  have hGF : G.comp F = RingHom.id _ := TateDatum.ringHom_ext_adjoinEvenVariables d hd r B z
    (fun a ↦ (congrArg G (hF1 a)).trans (hG1 a)) fun i n ↦ by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [hF2, ← hG4 n _ (hT _), hG2']
  have hFG' (x : C.algebra.carrier) : F (G x) = x := DFunLike.congr_fun hFG x
  refine ⟨G, ⟨fun x y h ↦ ?_, fun y ↦ ⟨F y, DFunLike.congr_fun hGF y⟩⟩, hG1, hG2', fun m x ↦
    ⟨fun h ↦ ?_, hG3 m x⟩, hG4⟩
  · rw [← hFG' x, h, hFG' y]
  · rw [← hFG' x]
    exact hF3 m _ h

/-- Let $C$ be a divided power differential graded algebra that is an extension of $A$ by a
finite family $(T_j)$ of divided power variables of even degree $d + 1$, with a differential
extending that of $A$ and $\partial T_j = z_j$ for cycles $z_j$ of $A$.  Then $C$ is isomorphic to
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ of [Avr98, Construction 6.1.1]: there is a
bijective map of $R$-algebras $C \to A\langle x_1, \dots, x_r\rangle$ that is compatible with the
degrees, commutes with the differentials and restricts to the inclusion on $A$.  Rests on
AxiomMath's `IsSetVariableExtension.algHom_comm_differential` (Stacks, Tag 0F4I). -/
theorem exists_algHom_adjoinEvenVariables_of_isSetVariableExtension (B C : TateDatum.{u, v} R)
    (ι : GradedDPHom B.algebra C.algebra) {J : Type w} (T : J → C.algebra.carrier) (d : ℕ)
    (hd : Odd d) {r : ℕ} (z : Fin r → B.cycles d) (ε : Fin r ≃ J)
    (hC : IsSetVariableExtension B.algebra.grade B.algebra.gamma C.algebra.grade C.algebra.gamma
      ι.hom T (d + 1) d.succ_pos)
    (hι : ∀ a, C.differential (ι.hom a) = ι.hom (B.differential a))
    (hT : ∀ i, C.differential (T (ε i)) = ι.hom (z i)) :
    ∃ G : C.algebra.carrier →ₐ[R] (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier,
      Function.Bijective G ∧
      (∀ (m : ℕ) (x : C.algebra.carrier),
        G x ∈ (TateDatum.adjoinEvenVariables d hd r B z).algebra.grade m ↔
          x ∈ C.algebra.grade m) ∧
      (∀ x, G (C.differential x) = (TateDatum.adjoinEvenVariables d hd r B z).differential (G x)) ∧
      ∀ a, G (ι.hom a) = (TateDatum.adjoinEvenVariablesHom d hd r B z).hom a := by
  obtain ⟨G₀, hbij, hG1, hG2, hG3, hG4⟩ :=
    exists_ringHom_adjoinEvenVariables_of_isSetVariableExtension B C ι T d hd z ε hC
  let G : C.algebra.carrier →ₐ[R] (TateDatum.adjoinEvenVariables d hd r B z).algebra.carrier :=
    { G₀ with
      commutes' := fun c ↦ by
        rw [← ι.hom.commutes c]
        exact (hG1 _).trans ((TateDatum.adjoinEvenVariablesHom d hd r B z).hom.commutes c) }
  refine ⟨G, hbij, hG3, fun x ↦ ?_, hG1⟩
  refine hC.algHom_comm_differential C.dga (TateDatum.adjoinEvenVariables d hd r B z).dga
    C.compatible (TateDatum.adjoinEvenVariables d hd r B z).compatible G
    (fun m x ↦ (hG3 m x).2) hG4 (fun a ↦ ?_) (fun j ↦ ?_) x
  · exact (congrArg G₀ (hι a)).trans ((hG1 _).trans
      ((TateDatum.differential_adjoinEvenVariablesHom d hd r B z a).symm.trans
        (congrArg _ (hG1 a).symm)))
  · obtain ⟨i, rfl⟩ := ε.surjective j
    exact (congrArg G₀ (hT i)).trans ((hG1 _).trans
      ((TateDatum.differential_adjoinEvenVariablesGenerator d hd r B z i).symm.trans
        (congrArg _ (hG2 i).symm)))

/-- Let a step of the tower adjoin to $A$ variables killing finitely many cycles
$z_1, \dots, z_r$ of odd degree `n`.  If every cycle of degree `m` of
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ is a boundary, then every cycle of degree
`m` of the algebra of the step is a boundary, because the two algebras are isomorphic. -/
theorem TateStageData.cycles_tateStepDatum_le_boundaries_of_adjoinEvenVariables {n : ℕ}
    (B : TateStageData.{u, v} R n) (hn : Odd n) {r : ℕ} (ε : Fin r ≃ B.kill)
    {z : Fin r → B.datum.cycles n} (hz : ∀ i, (z i : B.datum.algebra.carrier) = B.value (ε i))
    {m : ℕ} (h : (StrictCommDGAlgebra.adjoinEvenVariables n hn r
        B.datum.toStrictCommDGAlgebra z).cycles m ≤
      (StrictCommDGAlgebra.adjoinEvenVariables n hn r B.datum.toStrictCommDGAlgebra
        z).boundaries m) : (tateStepDatum B).cycles m ≤ (tateStepDatum B).boundaries m := by
  obtain ⟨G, hbij, hG1, hG2, -⟩ := exists_algHom_adjoinEvenVariables_of_isSetVariableExtension
    B.datum (tateStepDatum B) (tateStepHom B) (tateStepGenerator B) n hn z ε
    (tateStepHom_isSetVariableExtension B) (tateStepHom_differential B)
    fun i ↦ (tateStepGenerator_differential B (ε i)).trans (congrArg _ (hz i).symm)
  obtain ⟨H, hH1, hH2, -⟩ := TateDatum.exists_linearEquiv_adjoinEvenVariables n hn r B.datum z
  intro y hy
  have hGy := TateDatum.mem_cycles_iff.2 ⟨(hG1 m y).2 (TateDatum.mem_cycles_iff.1 hy).1,
    by rw [← hG2, (TateDatum.mem_cycles_iff.1 hy).2, map_zero]⟩
  obtain ⟨w, hw, hdw⟩ := TateDatum.mem_boundaries_iff.1 ((hH2 m (G y)).1 (h ((hH1 m (G y)).2 hGy)))
  obtain ⟨w', rfl⟩ := hbij.2 w
  exact TateDatum.mem_boundaries_iff.2 ⟨w', (hG1 _ w').1 hw, hbij.1 ((hG2 w').trans hdw)⟩

/-- A step of the tower that kills no cycle is an isomorphism: the algebra of the step is
generated by the image of $A$ (AxiomMath's `finiteVariableStage_empty`, Stacks, Tag 0F4I). -/
theorem TateStageData.tateStepHom_bijective_of_isEmpty {n : ℕ} (B : TateStageData.{u, v} R n)
    [IsEmpty B.kill] : Function.Bijective (tateStepHom B).hom := by
  have hC := tateStepHom_isSetVariableExtension B
  refine ⟨hC.coefficient_injective, fun x ↦ ?_⟩
  obtain ⟨S, hS⟩ := hC.finite_support x
  rw [Finset.eq_empty_of_isEmpty S, finiteVariableStage_empty] at hS
  have hle : Subring.closure (Set.range (tateStepHom B).hom) ≤
      (tateStepHom B).hom.toRingHom.range :=
    Subring.closure_le.2 (Set.range_subset_iff.2 fun a ↦ RingHom.mem_range_self _ a)
  exact RingHom.mem_range.1 (hle hS)

/-- For a step of the tower that kills no cycle: if every cycle of degree `m` of $A$ is a
boundary, so is every cycle of degree `m` of the algebra of the step. -/
theorem TateStageData.cycles_tateStepDatum_le_boundaries_of_isEmpty {n : ℕ}
    (B : TateStageData.{u, v} R n) [IsEmpty B.kill] (m : ℕ)
    (h : B.datum.cycles m ≤ B.datum.boundaries m) :
    (tateStepDatum B).cycles m ≤ (tateStepDatum B).boundaries m := by
  have hC := tateStepHom_isSetVariableExtension B
  intro y hy
  obtain ⟨a, rfl⟩ := (B.tateStepHom_bijective_of_isEmpty).2 y
  obtain ⟨hya, hdy⟩ := TateDatum.mem_cycles_iff.1 hy
  have ha := TateDatum.mem_cycles_iff.2 ⟨mem_grade_of_map_mem_grade _ _ _
    (tateStepHom B).map_grade hC.coefficient_injective m hya, hC.coefficient_injective (by
      rw [← tateStepHom_differential, hdy, map_zero])⟩
  obtain ⟨c, hc, rfl⟩ := TateDatum.mem_boundaries_iff.1 (h ha)
  exact TateDatum.mem_boundaries_iff.2
    ⟨_, (tateStepHom B).map_grade _ _ hc, tateStepHom_differential B c⟩

end Comparison

end DividedPowers.TateResolution
