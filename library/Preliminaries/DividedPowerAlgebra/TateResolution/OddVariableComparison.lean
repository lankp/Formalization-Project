/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariablesComparison
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariableSequence
public import Preliminaries.DividedPowerAlgebra.TateResolution.UniversalProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.EvenPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionLeibniz
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.OddExtensionUnique

/-!
# Extensions by one exterior variable

Let $A$ be a divided power differential graded algebra, $z$ a cycle of even degree $d$, and $C$ an
extension of $A$ by one variable $T$ of odd degree $d + 1$ with $\partial T = z$, in the sense of
AxiomMath's `IsSetVariableExtension`, which is characterized by a mapping property.  Then $C$ is
isomorphic, as a differential graded algebra over $A$, to AxiomMath's `OddVariableExtension`: the
algebra $A\langle x \mid \partial x = z\rangle = A \oplus A x$ with $x^2 = 0$.  A step of the
construction of a Tate resolution that kills one cycle (AxiomMath's `tateStepDatum`) is such an
extension by `tateStepHom_isSetVariableExtension`.  Statements about the homology of
`OddVariableExtension` thereby apply to it.

## Main results

* `DividedPowers.TateResolution.DividedPowerStructure.dpow_eq_zero_or_one_of_mem_odd_grade`: the
  divided powers of an element of odd degree are `0` or `1`.
* `DividedPowers.TateResolution.IsSetVariableExtension.ringHom_ext_of_odd`: a ring map out of an
  extension of $A$ by variables of odd degree is determined by its values on $A$ and on the
  variables.
* `DividedPowers.TateResolution.exists_algHom_oddVariableExtension_of_isSetVariableExtension`: an
  extension of $A$ by one variable $T$ of odd degree with $\partial T = z$ is isomorphic, as a
  differential graded algebra over $A$, to $A\langle x \mid \partial x = z\rangle$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Construction 6.1.1 and Remark 6.1.5.
* [Stacks] The Stacks Project, Tags 09PH, 09PM and 0F4I.

## Tags

Tate resolution, exterior variable, mapping property
-/

public section

namespace DividedPowers.TateResolution

universe u v w

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] TateDatum.dga TateDatum.compatible

/-- The divided powers of an element of odd degree are `0` or `1`: such an element lies in the
positive even part only if it is `0`. -/
theorem DividedPowerStructure.dpow_eq_zero_or_one_of_mem_odd_grade {R C : Type*} [CommRing R]
    [Ring C] [Algebra R C] {𝒞 : ℕ → Submodule R C} [GradedAlgebra 𝒞]
    [IsStrictlyGradedComm 𝒞] (δ : DividedPowerStructure 𝒞) {k : ℕ} (hk : Odd k) {t : C}
    (ht : t ∈ 𝒞 k) (n : ℕ) : δ.dpow n t = 0 ∨ δ.dpow n t = 1 := by
  obtain ⟨e, rfl⟩ := hk
  by_cases hpos : t ∈ positiveEvenPart 𝒞
  · rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inr (δ.dpow_zero hpos)
    · rw [eq_zero_of_mem_odd_grade_of_mem_positiveEvenPart 𝒞 ht hpos]
      exact Or.inl (δ.dpow_zero_eq_zero hn)
  · exact Or.inl (δ.dpow_null hpos)

/-- Two ring maps out of an extension of $A$ by a family of variables of one odd degree that agree
on $A$ and on the variables are equal (Stacks, Tag 0F4I). -/
theorem IsSetVariableExtension.ringHom_ext_of_odd {R A C J D : Type*} [CommRing R] [Ring A]
    [Algebra R A] [Ring C] [Algebra R C] [Ring D]
    {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    {γ : DividedPowerStructure Aᵢ} {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ]
    [IsStrictlyGradedComm Cᵢ] {δ : DividedPowerStructure Cᵢ} {ι : A →ₐ[R] C} {T : J → C} {k : ℕ}
    {hk : 0 < k} (hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T k hk) (hodd : Odd k) {φ ψ : C →+* D}
    (hcoeff : ∀ a, φ (ι a) = ψ (ι a)) (hgen : ∀ j, φ (T j) = ψ (T j)) : φ = ψ :=
  hC.ringHom_ext hcoeff hgen fun j n ↦ by
    rcases δ.dpow_eq_zero_or_one_of_mem_odd_grade hodd (hC.generator_mem j) n with h | h
    · rw [h, map_zero, map_zero]
    · rw [h, map_one, map_one]

variable {R : Type u} [CommRing R]

/-- An extension $C$ of $A$ by one variable $T$ of odd degree $k$ is isomorphic to
$A\langle x\rangle = A \oplus A x$: there is a bijective ring map $C \to A\langle x\rangle$ that
restricts to the inclusion on $A$, sends $T$ to $x$ and is compatible with the degrees and the
divided powers.  Rests on AxiomMath's `IsSetVariableExtension.existsUnique_ringHom` (Stacks, Tag
0F4I) and `oddLift`. -/
theorem exists_ringHom_oddVariableExtension_of_isSetVariableExtension
    (B C : GradedDPAlgebra.{u, v} R) (ι : GradedDPHom B C) {J : Type w} [Unique J]
    (T : J → C.carrier) (k : ℕ) (hk : 0 < k) (hodd : Odd k)
    (hC : IsSetVariableExtension B.grade B.gamma C.grade C.gamma ι.hom T k hk) :
    ∃ G : C.carrier →+* OddVariableExtension B.grade k, Function.Bijective G ∧
      (∀ a, G (ι.hom a) = OddVariableExtension.inclusion B.grade k a) ∧
      G (T default) = OddVariableExtension.generator B.grade k ∧
      (∀ (m : ℕ) (x : C.carrier),
        G x ∈ OddVariableExtension.grade B.grade k m ↔ x ∈ C.grade m) ∧
      ∀ (n : ℕ), ∀ x ∈ positiveEvenPart C.grade,
        (oddVariableDividedPowerStructure B.grade B.gamma k hk hodd).dpow n (G x) =
          G (C.gamma.dpow n x) := by
  obtain ⟨G, ⟨hG1, hG2, hG3, hG4⟩, -⟩ := hC.existsUnique_ringHom
    (OddVariableExtension.grade B.grade k)
    (oddVariableDividedPowerStructure B.grade B.gamma k hk hodd)
    (OddVariableExtension.inclusion B.grade k)
    (fun _ ↦ OddVariableExtension.generator B.grade k)
    (fun m _ ↦ OddVariableExtension.inclusion_mem_grade B.grade k m)
    (oddVariableDividedPowerStructure_isExtension B.grade B.gamma k hk hodd)
    fun _ ↦ OddVariableExtension.generator_mem_grade B.grade k
  let F := oddLift B.grade C.grade k hodd ι.hom.toRingHom ι.map_grade (T default)
    (hC.generator_mem _)
  have hF1 (a : B.carrier) : F (OddVariableExtension.inclusion B.grade k a) = ι.hom a :=
    oddLift_inclusion B.grade C.grade k hodd _ _ _ _ a
  have hF2 : F (OddVariableExtension.generator B.grade k) = T default :=
    oddLift_generator B.grade C.grade k hodd _ _ _ _
  have hFG : F.comp G = RingHom.id _ := hC.ringHom_ext_of_odd hodd
    (fun a ↦ (congrArg F (hG1 a)).trans (hF1 a)) fun j ↦ by
      rw [Subsingleton.elim j default]
      exact (congrArg F (hG2 _)).trans hF2
  have hFG' (x : C.carrier) : F (G x) = x := DFunLike.congr_fun hFG x
  have hGF (y : OddVariableExtension B.grade k) : G (F y) = y := by
    rw [OddVariableExtension.eq_inclusion_add_inclusion_mul_generator B.grade k y]
    simp only [map_add, map_mul, hF1, hF2, hG1, hG2]
  refine ⟨G, ⟨fun x y h ↦ ?_, fun y ↦ ⟨F y, hGF y⟩⟩, hG1, hG2 _, fun m x ↦ ⟨fun h ↦ ?_, hG3 m x⟩,
    hG4⟩
  · rw [← hFG' x, h, hFG' y]
  · rw [← hFG' x]
    exact oddLift_mem_grade B.grade C.grade k hodd _ ι.map_grade _ (hC.generator_mem _) m _ h

/-- Let $C$ be a divided power differential graded algebra that is an extension of $A$ by one
variable $T$ of odd degree $d + 1$, with a differential extending that of $A$ and $\partial T = z$
for a cycle $z$ of $A$.  Then $C$ is isomorphic to $A\langle x \mid \partial x = z\rangle$ of
[Avr98, Construction 6.1.1]: there is a bijective map of $R$-algebras
$C \to A\langle x\rangle$ that is compatible with the degrees, commutes with the differentials,
restricts to the inclusion on $A$ and sends $T$ to $x$.  Rests on AxiomMath's
`IsSetVariableExtension.algHom_comm_differential` (Stacks, Tag 0F4I). -/
theorem exists_algHom_oddVariableExtension_of_isSetVariableExtension (B C : TateDatum.{u, v} R)
    (ι : GradedDPHom B.algebra C.algebra) {J : Type w} [Unique J] (T : J → C.algebra.carrier)
    (d : ℕ) (hd : Even d) (z : B.cycles d)
    (hC : IsSetVariableExtension B.algebra.grade B.algebra.gamma C.algebra.grade C.algebra.gamma
      ι.hom T (d + 1) d.succ_pos)
    (hι : ∀ a, C.differential (ι.hom a) = ι.hom (B.differential a))
    (hT : C.differential (T default) = ι.hom z) :
    ∃ G : C.algebra.carrier →ₐ[R] OddVariableExtension B.algebra.grade (d + 1),
      Function.Bijective G ∧
      (∀ (m : ℕ) (x : C.algebra.carrier),
        G x ∈ OddVariableExtension.grade B.algebra.grade (d + 1) m ↔ x ∈ C.algebra.grade m) ∧
      (∀ x, G (C.differential x) =
        oddExtensionDifferential B.algebra.grade B.differential (d + 1) z (G x)) ∧
      (∀ a, G (ι.hom a) = OddVariableExtension.inclusion B.algebra.grade (d + 1) a) ∧
      G (T default) = OddVariableExtension.generator B.algebra.grade (d + 1) := by
  obtain ⟨G₀, hbij, hG1, hG2, hG3, hG4⟩ :=
    exists_ringHom_oddVariableExtension_of_isSetVariableExtension B.algebra C.algebra ι T (d + 1)
      d.succ_pos hd.add_one hC
  have hz := TateDatum.mem_cycles_iff.1 z.2
  let G : C.algebra.carrier →ₐ[R] OddVariableExtension B.algebra.grade (d + 1) :=
    { G₀ with
      commutes' := fun c ↦ by
        rw [← ι.hom.commutes c]
        exact (hG1 _).trans
          ((OddVariableExtension.inclusionAlgHom B.algebra.grade (d + 1)).commutes c) }
  refine ⟨G, hbij, hG3, fun x ↦ ?_, hG1, hG2⟩
  refine hC.algHom_comm_differential C.dga
    (oddExtensionDifferential_isDGA B.algebra.grade B.differential (d + 1) d.succ_pos hd.add_one z
      hz.1 hz.2) C.compatible
    (oddExtensionDifferential_compatible B.algebra.grade B.algebra.gamma B.differential (d + 1)
      d.succ_pos hd.add_one z hz.1) G (fun m x ↦ (hG3 m x).2) hG4 (fun a ↦ ?_) (fun j ↦ ?_) x
  · refine (congrArg G₀ (hι a)).trans ((hG1 _).trans (.trans ?_ (congrArg _ (hG1 a).symm)))
    exact (oddExtensionDifferential_inclusion B.algebra.grade B.differential (d + 1) _ a).symm
  · rw [Subsingleton.elim j default]
    refine (congrArg G₀ hT).trans ((hG1 _).trans (.trans ?_ (congrArg _ hG2.symm)))
    exact (oddExtensionDifferential_generator B.algebra.grade B.differential (d + 1) _).symm

end DividedPowers.TateResolution
