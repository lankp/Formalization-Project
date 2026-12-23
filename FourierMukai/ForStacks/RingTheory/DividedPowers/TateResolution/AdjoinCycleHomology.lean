/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.AdjoinCycles
import FourierMukai.ForStacks.RingTheory.DividedPowers.TateResolution.OddVariableComparison

/-!
# Homology after adjoining one variable

Let $B$ be a divided power differential graded algebra, $z$ a cycle of degree $d$ of $B$ with class
$w$, and $B\langle x \mid \partial x = z\rangle$ the algebra obtained by adjoining a variable $x$
of degree $d + 1$: an exterior variable if $d$ is even, a divided power variable if $d$ is odd.
The class $w$ is regular on $H(B)$ if its annihilator is $0$ for $d$ even and $w H(B)$ for $d$ odd
([Avr98, Example 6.1.2]).  In this case $H(B) \to H(B\langle x\rangle)$ is surjective with kernel
$w H(B)$.  Avramov's definition also asks that $w$ is not invertible; this is not needed for these
statements and is not part of `TateDatum.IsRegularClass`.

## Main definitions

* `DividedPowers.TateResolution.TateDatum.IsRegularClass`: the class of a cycle is regular on
  $H(B)$.

## Main results

In the namespace `DividedPowers.TateResolution.TateDatum`:

* `exists_sub_adjoinCycle_mem_range`: if $w$ is regular on $H(B)$, then
  $H(B) \to H(B\langle x\rangle)$ is surjective.
* `adjoinCycle_mem_range_iff`: if $w$ is regular on $H(B)$, then the kernel of
  $H(B) \to H(B\langle x\rangle)$ is $w H(B)$.

## Implementation notes

Homology classes are written as cycles modulo boundaries, and neither cycles nor boundaries are
assumed homogeneous: the cycles are the kernel and the boundaries the range of the differential,
and the elements representing $w H(B)$ are those of
$\operatorname{Im} \partial + z \operatorname{Ker} \partial$.  The homogeneous cases are the
statements about AxiomMath's `OddVariableExtension` for $d$ even ([Avr98, Remark 6.1.5]) and about
`TateDatum.adjoinEvenVariables` for $d$ odd ([Avr98, Remark 6.1.6]).

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2, Remarks 6.1.5 and 6.1.6, and
  Proposition 6.1.7.

## Tags

Tate resolution, regular element, homology, divided power variable, exterior variable
-/

namespace DividedPowers.TateResolution

universe u v

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

attribute [local instance] TateDatum.dga TateDatum.compatible

variable {R : Type u} [CommRing R]

namespace TateDatum

variable (B : TateDatum.{u, v} R) {d : ℕ} (z : B.cycles d)

/-- The product of $z$ and a cycle of $B$ is a boundary of
$B\langle x \mid \partial x = z\rangle$: it is $\partial(x a)$ for the cycle $a$. -/
theorem adjoinCycle_hom_mul_mem_range {a : B.algebra.carrier}
    (ha : a ∈ LinearMap.ker B.differential) :
    (B.adjoinCycle z).hom.hom (z * a) ∈ LinearMap.range (B.adjoinCycle z).datum.differential := by
  refine ⟨B.adjoinCycleVariable z * (B.adjoinCycle z).hom.hom a, ?_⟩
  rw [differential_mul_sign (B.adjoinCycle z).datum.algebra.grade, differential_adjoinCycleVariable,
    LinearMap.mem_ker.1 ((B.adjoinCycle z).hom_mem_ker ha), mul_zero, add_zero, map_mul]

/-! ### Regular classes -/

/-- The class $w$ of a cycle $z$ of $B$ of degree $d$ is regular on $H(B)$ in the sense of
[Avr98, Example 6.1.2]: its annihilator in $H(B)$ is $0$ if $d$ is even and $w H(B)$ if $d$ is odd.
Classes are written as cycles modulo boundaries. -/
def IsRegularClass : Prop :=
  ∀ a ∈ LinearMap.ker B.differential,
    (z : B.algebra.carrier) * a ∈ LinearMap.range B.differential →
      a ∈ if Even d then LinearMap.range B.differential else
        LinearMap.range B.differential ⊔ (LinearMap.ker B.differential).map
          (LinearMap.mulLeft R (z : B.algebra.carrier))

/-- The class of a cycle of even degree is regular on $H(B)$ if and only if its annihilator is
$0$. -/
theorem isRegularClass_iff_of_even (hd : Even d) :
    B.IsRegularClass z ↔ ∀ a ∈ LinearMap.ker B.differential,
      (z : B.algebra.carrier) * a ∈ LinearMap.range B.differential →
        a ∈ LinearMap.range B.differential := by
  rw [IsRegularClass, ite_eq_left hd]

/-- The class $w$ of a cycle of odd degree is regular on $H(B)$ if and only if its annihilator is
$w H(B)$. -/
theorem isRegularClass_iff_of_odd (hd : Odd d) :
    B.IsRegularClass z ↔ ∀ a ∈ LinearMap.ker B.differential,
      (z : B.algebra.carrier) * a ∈ LinearMap.range B.differential →
        a ∈ LinearMap.range B.differential ⊔ (LinearMap.ker B.differential).map
          (LinearMap.mulLeft R (z : B.algebra.carrier)) := by
  rw [IsRegularClass, ite_eq_right (Nat.not_even_iff_odd.2 hd)]

/-! ### An exterior variable -/

/-- For a cycle $z$ of even degree, $B\langle x \mid \partial x = z\rangle$ is isomorphic, as a
differential graded algebra over $B$, to $B \oplus B x$ with $\partial x = z$ (AxiomMath's
`OddVariableExtension` with the differential `oddExtensionDifferential`). -/
theorem exists_algHom_adjoinCycle_of_even (hd : Even d) :
    ∃ G : (B.adjoinCycle z).datum.algebra.carrier →ₐ[R]
        OddVariableExtension B.algebra.grade (d + 1),
      Function.Bijective G ∧
      (∀ (m : ℕ) (x : (B.adjoinCycle z).datum.algebra.carrier),
        G x ∈ OddVariableExtension.grade B.algebra.grade (d + 1) m ↔
          x ∈ (B.adjoinCycle z).datum.algebra.grade m) ∧
      (∀ x, G ((B.adjoinCycle z).datum.differential x) =
        oddExtensionDifferential B.algebra.grade B.differential (d + 1) z (G x)) ∧
      (∀ a, G ((B.adjoinCycle z).hom.hom a) =
        OddVariableExtension.inclusion B.algebra.grade (d + 1) a) ∧
      G (B.adjoinCycleVariable z) = OddVariableExtension.generator B.algebra.grade (d + 1) :=
  exists_algHom_oddVariableExtension_of_isSetVariableExtension B (B.adjoinCycle z).datum
    (B.adjoinCycle z).hom (fun _ : PUnit.{max u v + 1} ↦ B.adjoinCycleVariable z) d hd z
    (B.isSetVariableExtension_adjoinCycle z) (B.adjoinCycle z).comm
    (B.differential_adjoinCycleVariable z)

/-- Let $z$ have even degree and let its class be regular on $H(B)$.  Then every homogeneous cycle
of $B\langle x \mid \partial x = z\rangle$ is a cycle of $B$ plus a boundary (used for
[Avr98, Proposition 6.1.7]). -/
theorem exists_sub_adjoinCycle_mem_range_of_even (hd : Even d) (h : B.IsRegularClass z) (n : ℕ)
    {y : (B.adjoinCycle z).datum.algebra.carrier} (hy : y ∈ (B.adjoinCycle z).datum.cycles n) :
    ∃ a ∈ LinearMap.ker B.differential, y - (B.adjoinCycle z).hom.hom a ∈
      LinearMap.range (B.adjoinCycle z).datum.differential := by
  obtain ⟨G, hbij, hG1, hG2, hG3, -⟩ := B.exists_algHom_adjoinCycle_of_even z hd
  have hz := mem_cycles_iff.1 z.2
  have := oddExtensionDifferential_isDGA B.algebra.grade B.differential (d + 1) d.succ_pos
    hd.add_one z hz.1 hz.2
  have hy' := mem_cycles_iff.1 hy
  obtain ⟨q, hq⟩ :=
    OddVariableExtension.homologyMap_surjective_of_gradeHomologyMulLeft_injective B.algebra.grade
      B.differential d (oddExtensionDifferential B.algebra.grade B.differential (d + 1) z)
      (oddExtensionDifferential_inclusion B.algebra.grade B.differential (d + 1) _) z hz.1 hz.2
      (oddExtensionDifferential_generator B.algebra.grade B.differential (d + 1) _)
      (gradeHomologyMulLeft_injective_of_forall_mem_range B.algebra.grade B.differential _ hz.1 hz.2
        ((B.isRegularClass_iff_of_even z hd).1 h)) n
      (Submodule.Quotient.mk (gradeCycles.ofMem _ _ (G y) ((hG1 n y).2 hy'.1)
        (by rw [← hG2, hy'.2, map_zero])))
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨w, -, hdw⟩ :=
      (OddVariableExtension.homologyMap_mk_eq_mk_iff _ _ _ _ _ _ _ _).1 hq
    obtain ⟨w', rfl⟩ := hbij.2 w
    refine ⟨_, gradeCycles.differential_coe x, -w', hbij.1 ?_⟩
    rw [map_neg, map_neg, hG2, hdw, gradeCycles.coe_ofMem, map_sub, hG3, neg_sub]

/-- Let $z$ have even degree.  A homogeneous cycle of $B$ that is a boundary of
$B\langle x \mid \partial x = z\rangle$ is a boundary of $B$ plus $z$ times a cycle of $B$ (used for
[Avr98, Proposition 6.1.7]). -/
theorem mem_range_sup_of_adjoinCycle_mem_range_of_even (hd : Even d) (m : ℕ)
    {a : B.algebra.carrier} (ha : a ∈ B.cycles m)
    (h : (B.adjoinCycle z).hom.hom a ∈ LinearMap.range (B.adjoinCycle z).datum.differential) :
    a ∈ LinearMap.range B.differential ⊔ (LinearMap.ker B.differential).map
      (LinearMap.mulLeft R (z : B.algebra.carrier)) := by
  obtain ⟨G, -, hG1, hG2, hG3, -⟩ := B.exists_algHom_adjoinCycle_of_even z hd
  have hz := mem_cycles_iff.1 z.2
  have ha' := mem_cycles_iff.1 ha
  have := oddExtensionDifferential_isDGA B.algebra.grade B.differential (d + 1) d.succ_pos
    hd.add_one z hz.1 hz.2
  obtain ⟨w, hw, hdw⟩ := mem_boundaries_iff.1 (mem_homogeneousBoundaries_of_mem_range
    ((B.adjoinCycle z).hom.map_grade m _ ha'.1) h)
  exact OddVariableExtension.mem_range_sup_of_differential_eq_inclusion B.algebra.grade
    B.differential d (oddExtensionDifferential B.algebra.grade B.differential (d + 1) z)
    (oddExtensionDifferential_inclusion B.algebra.grade B.differential (d + 1) _) z
    (oddExtensionDifferential_generator B.algebra.grade B.differential (d + 1) _) hz.1 hz.2 ha'.1
    ha'.2 ((hG1 _ w).2 hw) (by rw [← hG2, hdw, hG3])

/-! ### A divided power variable -/

/-- For a cycle $z$ of odd degree, $B\langle x \mid \partial x = z\rangle$ is isomorphic, as a
differential graded algebra over $B$, to the algebra `TateDatum.adjoinEvenVariables` for the one
cycle $z$. -/
theorem exists_algHom_adjoinCycle_of_odd (hd : Odd d) :
    ∃ G : (B.adjoinCycle z).datum.algebra.carrier →ₐ[R]
        (adjoinEvenVariables d hd 1 B fun _ ↦ z).algebra.carrier,
      Function.Bijective G ∧
      (∀ (m : ℕ) (x : (B.adjoinCycle z).datum.algebra.carrier),
        G x ∈ (adjoinEvenVariables d hd 1 B fun _ ↦ z).algebra.grade m ↔
          x ∈ (B.adjoinCycle z).datum.algebra.grade m) ∧
      (∀ x, G ((B.adjoinCycle z).datum.differential x) =
        (adjoinEvenVariables d hd 1 B fun _ ↦ z).differential (G x)) ∧
      ∀ a, G ((B.adjoinCycle z).hom.hom a) =
        (adjoinEvenVariablesHom d hd 1 B fun _ ↦ z).hom a :=
  exists_algHom_adjoinEvenVariables_of_isSetVariableExtension B (B.adjoinCycle z).datum
    (B.adjoinCycle z).hom (fun _ : PUnit.{max u v + 1} ↦ B.adjoinCycleVariable z) d hd
    (fun _ ↦ z) (Equiv.ofUnique _ _) (B.isSetVariableExtension_adjoinCycle z)
    (B.adjoinCycle z).comm fun _ ↦ B.differential_adjoinCycleVariable z

/-- Let $z$ have odd degree and let its class be regular on $H(B)$.  Then every homogeneous cycle of
$B\langle x \mid \partial x = z\rangle$ is a cycle of $B$ plus a boundary (used for
[Avr98, Proposition 6.1.7]). -/
theorem exists_sub_adjoinCycle_mem_range_of_odd (hd : Odd d) (h : B.IsRegularClass z) (n : ℕ)
    {y : (B.adjoinCycle z).datum.algebra.carrier} (hy : y ∈ (B.adjoinCycle z).datum.cycles n) :
    ∃ a ∈ LinearMap.ker B.differential, y - (B.adjoinCycle z).hom.hom a ∈
      LinearMap.range (B.adjoinCycle z).datum.differential := by
  obtain ⟨G, hbij, hG1, hG2, hG3⟩ := B.exists_algHom_adjoinCycle_of_odd z hd
  have hy' := mem_cycles_iff.1 hy
  obtain ⟨a, ha, w, -, hdw⟩ := B.exists_sub_adjoinEvenVariablesHom_mem_boundaries d hd 1
    (fun _ ↦ z) (isRegularCycleSequence_of_forall_mem_range_sup B.algebra.grade B.differential
      (mem_cycles_iff.1 z.2).1 ((B.isRegularClass_iff_of_odd z hd).1 h)) n (G y)
    (mem_cycles_iff.2 ⟨(hG1 n y).2 hy'.1, by rw [← hG2, hy'.2, map_zero]⟩)
  obtain ⟨w', rfl⟩ := hbij.2 w
  exact ⟨a, (mem_cycles_iff.1 ha).2, w', hbij.1 (by rw [hG2, hdw, map_sub, hG3])⟩

/-- Let $z$ have odd degree and let its class be regular on $H(B)$.  Then a homogeneous cycle of $B$
that is a boundary of $B\langle x \mid \partial x = z\rangle$ is a boundary of $B$ plus $z$ times a
cycle of $B$ (used for [Avr98, Proposition 6.1.7]). -/
theorem mem_range_sup_of_adjoinCycle_mem_range_of_odd (hd : Odd d) (h : B.IsRegularClass z) (m : ℕ)
    {a : B.algebra.carrier} (ha : a ∈ B.cycles m)
    (hb : (B.adjoinCycle z).hom.hom a ∈ LinearMap.range (B.adjoinCycle z).datum.differential) :
    a ∈ LinearMap.range B.differential ⊔ (LinearMap.ker B.differential).map
      (LinearMap.mulLeft R (z : B.algebra.carrier)) := by
  obtain ⟨G, -, hG1, hG2, hG3⟩ := B.exists_algHom_adjoinCycle_of_odd z hd
  have hreg := isRegularCycleSequence_of_forall_mem_range_sup B.algebra.grade B.differential
    (mem_cycles_iff.1 z.2).1 ((B.isRegularClass_iff_of_odd z hd).1 h)
  obtain ⟨w, hw, hdw⟩ := mem_boundaries_iff.1 (mem_homogeneousBoundaries_of_mem_range
    ((B.adjoinCycle z).hom.map_grade m _ (mem_cycles_iff.1 ha).1) hb)
  have hb' : (adjoinEvenVariablesHom d hd 1 B fun _ ↦ z).hom a ∈
      (adjoinEvenVariables d hd 1 B fun _ ↦ z).boundaries m :=
    mem_boundaries_iff.2 ⟨G w, (hG1 _ w).2 hw, by rw [← hG2, hdw, hG3]⟩
  by_cases hm : m < d
  · obtain ⟨c, -, hdc⟩ := B.mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries_of_lt d hd 1
      (fun _ ↦ z) hreg m hm a ha hb'
    exact Submodule.mem_sup_left ⟨c, hdc⟩
  · obtain ⟨n, rfl⟩ : ∃ n, m = d + n := ⟨m - d, by lia⟩
    obtain ⟨a', ha', c, -, hdc⟩ :=
      B.exists_sub_sum_mul_mem_boundaries_of_adjoinEvenVariablesHom_mem_boundaries d hd 1
        (fun _ ↦ z) hreg n a ha hb'
    refine Submodule.mem_sup.2 ⟨_, ⟨c, rfl⟩, _, ⟨a' 0, (mem_cycles_iff.1 (ha' 0)).2, rfl⟩, ?_⟩
    rw [hdc, Fin.sum_univ_one, LinearMap.mulLeft_apply, sub_add_cancel]

/-! ### Cycles that need not be homogeneous -/

/-- If the class of $z$ is regular on $H(B)$, then
$H(B) \to H(B\langle x \mid \partial x = z\rangle)$ is surjective: every cycle of
$B\langle x\rangle$ is a cycle of $B$ plus a boundary (used for [Avr98, Proposition 6.1.7]). -/
theorem exists_sub_adjoinCycle_mem_range (h : B.IsRegularClass z)
    {y : (B.adjoinCycle z).datum.algebra.carrier}
    (hy : y ∈ LinearMap.ker (B.adjoinCycle z).datum.differential) :
    ∃ a ∈ LinearMap.ker B.differential, y - (B.adjoinCycle z).hom.hom a ∈
      LinearMap.range (B.adjoinCycle z).datum.differential := by
  have key (m : ℕ) : ∃ a ∈ LinearMap.ker B.differential,
      gradedPart (B.adjoinCycle z).datum.algebra.grade y m - (B.adjoinCycle z).hom.hom a ∈
        LinearMap.range (B.adjoinCycle z).datum.differential := by
    have hym := gradedPart_mem_homogeneousCycles (𝒜 := (B.adjoinCycle z).datum.algebra.grade) hy m
    by_cases hd : Even d
    · exact B.exists_sub_adjoinCycle_mem_range_of_even z hd h m hym
    · exact B.exists_sub_adjoinCycle_mem_range_of_odd z (Nat.not_even_iff_odd.1 hd) h m hym
  choose a ha hya using key
  obtain ⟨s, hs⟩ := exists_gradedPart_decomposition (B.adjoinCycle z).datum.algebra.grade y
  refine ⟨∑ m ∈ s, a m, sum_mem fun m _ ↦ ha m, ?_⟩
  rw [map_sum]
  nth_rw 1 [hs]
  rw [← Finset.sum_sub_distrib]
  exact sum_mem fun m _ ↦ hya m

/-- If the class $w$ of $z$ is regular on $H(B)$, then the kernel of
$H(B) \to H(B\langle x \mid \partial x = z\rangle)$ is $w H(B)$: a cycle of $B$ is a boundary of
$B\langle x\rangle$ if and only if it lies in
$\operatorname{Im} \partial + z \operatorname{Ker} \partial$ (used for
[Avr98, Proposition 6.1.7]). -/
theorem adjoinCycle_mem_range_iff (h : B.IsRegularClass z)
    {a : B.algebra.carrier} (ha : a ∈ LinearMap.ker B.differential) :
    (B.adjoinCycle z).hom.hom a ∈ LinearMap.range (B.adjoinCycle z).datum.differential ↔
      a ∈ LinearMap.range B.differential ⊔ (LinearMap.ker B.differential).map
        (LinearMap.mulLeft R (z : B.algebra.carrier)) := by
  refine ⟨fun hb ↦ mem_of_forall_gradedPart_mem (𝒜 := B.algebra.grade) fun m ↦ ?_, fun hb ↦ ?_⟩
  · have ham := gradedPart_mem_homogeneousCycles (𝒜 := B.algebra.grade) ha m
    have hbm := gradedPart_mem_homogeneousBoundaries
      (𝒜 := (B.adjoinCycle z).datum.algebra.grade) hb m
    rw [gradedPart_algHom _ _ _ (B.adjoinCycle z).hom.map_grade] at hbm
    obtain ⟨c, -, hdc⟩ := mem_boundaries_iff.1 hbm
    by_cases hd : Even d
    · exact B.mem_range_sup_of_adjoinCycle_mem_range_of_even z hd m ham ⟨c, hdc⟩
    · exact B.mem_range_sup_of_adjoinCycle_mem_range_of_odd z (Nat.not_even_iff_odd.1 hd) h m ham
        ⟨c, hdc⟩
  · obtain ⟨b, hb', _, ⟨c, hc, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
    rw [map_add]
    exact add_mem ((B.adjoinCycle z).hom_mem_range hb') (B.adjoinCycle_hom_mul_mem_range z hc)

end TateDatum

end DividedPowers.TateResolution
