/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycleSequence
public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycleSwap
public import Preliminaries.DividedPowerAlgebra.TateResolution.HomogeneousComponent
public import Preliminaries.DividedPowerAlgebra.TateResolution.StrictCommDGAlgebraGradeZero
public import Preliminaries.Tags.Attribute

/-!
# Regular sequences of homology classes and extensions by variables

Let $A$ be a strictly graded-commutative differential graded algebra, `w` a sequence of classes in
$H(A)$, `z` a sequence of cycles which represent them, and $A\langle X \mid \partial(X) = z\rangle$
the extension by variables which kill the cycles.  Consider three conditions: (i) `w` is regular on
$H(A)$; (ii) $H(A)/(w)H(A) \cong H(A\langle X\rangle)$; (iii) $H(A) \to H(A\langle X\rangle)$ is
surjective.  Then (i) ⟹ (ii) ⟹ (iii) ([Avr98, Proposition 6.1.7]).  The three conditions are
equivalent, and the order of the classes does not matter, if all the classes have positive degree,
or if the modules $H_n(A)$ are Noetherian over $H_0(A)$ and the classes of degree zero lie in the
Jacobson radical of $H_0(A)$.

## Main definitions

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `quotientHomologyMap`, `quotientSequenceHomologyMap`: the maps
  $H_n(A)/(w)H(A)_n \to H_n(A\langle X\rangle)$ for finite and infinite sequences.
* `IsRegularInfiniteSequence`: regular infinite sequences of classes.
* `HomogeneousCycle.IsInJacobsonRadical`: the condition on the classes of degree zero.
* `IsNakayamaCycle`: the property of these classes which Nakayama's lemma gives.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `IsRegularSequence.quotientHomologyMap_bijective`,
  `IsRegularInfiniteSequence.quotientSequenceHomologyMap_bijective`: (i) ⟹ (ii).
* `isRegularSequence_singleton_tfae`, `isRegularSequence_tfae_of_pos`,
  `isRegularInfiniteSequence_tfae_of_pos`, `isRegularSequence_tfae_of_isNoetherian`,
  `isRegularInfiniteSequence_tfae_of_isNoetherian`: the equivalences.
* `IsRegularSequence.perm_of_pos`, `IsRegularSequence.perm_of_isNoetherian`,
  `IsRegularInfiniteSequence.comp_injective_of_pos`,
  `IsRegularInfiniteSequence.comp_injective_of_isNoetherian`: the permutations.
* `classIdeal_zero_ne_top`: the ideal $(w)H(A)$ is proper in these cases, if $H_0(A)\ne0$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 6.1.7.

## Tags

Tate resolution, regular sequence, divided power variable, exterior variable
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v u' v'

namespace StrictCommDGAlgebra

variable {R : Type u} [CommRing R] {A : StrictCommDGAlgebra.{u, v} R}

/-! ### Surjectivity on elements -/

namespace Under

/-- The structure homomorphism of a differential graded algebra under `A` commutes with taking the
homogeneous component of degree `n`. -/
theorem gradedPart_hom (C : A.Under) (a : A.carrier) (n : ℕ) :
    gradedPart C.algebra.grade (C.hom a) n = C.hom (gradedPart A.grade a n) :=
  gradedPart_ringHom A.grade C.algebra.grade (C.hom : A.carrier →+* C.algebra.carrier)
    (fun _ _ ha ↦ C.map_grade ha) a n

/-- The map $H_n(A) \to H_n(C)$ is surjective if and only if every cycle of degree `n` of `C` is the
sum of the image of a cycle of `A` and of a boundary. -/
theorem homologyMap_surjective_iff (C : A.Under) (n : ℕ) :
    Function.Surjective (C.homologyMap n) ↔ ∀ y ∈ C.algebra.grade n, C.algebra.differential y = 0 →
      ∃ a, A.differential a = 0 ∧ ∃ c, y = C.hom a + C.algebra.differential c := by
  constructor
  · intro h y hy hdy
    obtain ⟨x, hx⟩ := h (Submodule.Quotient.mk (gradeCycles.ofMem _ _ y hy hdy))
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨c, -, hc⟩ := (gradeHomology_mk_eq_mk_iff _ _ _ _).1 hx
    refine ⟨_, gradeCycles.differential_coe a, -c, ?_⟩
    rw [map_neg, hc, neg_sub]
    exact (add_sub_cancel _ _).symm
  · intro h y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha, c, hc⟩ := h _ (gradeCycles.coe_mem y) (gradeCycles.differential_coe y)
    have ha' := mem_homogeneousCycles_iff.1 (gradedPart_mem_homogeneousCycles (𝒜 := A.grade) ha n)
    refine ⟨Submodule.Quotient.mk (gradeCycles.ofMem _ _ _ ha'.1 ha'.2),
      (gradeHomology_mk_eq_mk_iff _ _ _ _).2 ⟨-gradedPart C.algebra.grade c (n + 1),
        neg_mem (gradedPart_mem _ _ _), ?_⟩⟩
    have hyn := gradedPart_of_mem_same C.algebra.grade (gradeCycles.coe_mem y)
    rw [hc, gradedPart_add, C.gradedPart_hom, gradedPart_differential] at hyn
    rw [map_neg, hc, ← hyn]
    exact (sub_add_cancel_left _ _).symm

private theorem exists_eq_hom_add_hom_mul_add_of_sup_eq_top (C : A.Under) (z : A.HomogeneousCycle)
    {n : ℕ}
    (h : LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤)
    {y : C.algebra.carrier} (hy : y ∈ C.algebra.grade n) (hdy : C.algebra.differential y = 0) :
    ∃ a, A.differential a = 0 ∧ ∃ b, C.algebra.differential b = 0 ∧
      ∃ c, y = C.hom a + C.hom z.val * b + C.algebra.differential c := by
  obtain ⟨_, ⟨x, rfl⟩, q, hq, hxq⟩ := Submodule.mem_sup.1
    (h.ge (Submodule.mem_top (x := Submodule.Quotient.mk (gradeCycles.ofMem _ _ y hy hdy))))
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨b, hb, -, c, -, hbc⟩ := (mk_mem_mulClassRange_iff q).1 hq
  have hsum : C.homologyMap n (Submodule.Quotient.mk a) = Submodule.Quotient.mk
      (gradeCycles.ofMem C.algebra.grade C.algebra.differential y hy hdy - q) := by
    rw [Submodule.Quotient.mk_sub, ← hxq, add_sub_cancel_right]
  obtain ⟨c', -, hc'⟩ := (gradeHomology_mk_eq_mk_iff _ _ _ _).1 hsum
  refine ⟨_, gradeCycles.differential_coe a, b, hb, c - c', ?_⟩
  replace hc' : C.algebra.differential c' = C.hom ((a : A.grade n) : A.carrier) -
    (y - ((q : C.algebra.grade n) : C.algebra.carrier)) := hc'
  replace hbc : C.hom z.val * b + C.algebra.differential c =
    ((q : C.algebra.grade n) : C.algebra.carrier) := hbc
  rw [map_sub, hc', ← hbc]
  abel

/-- The sum of the image of $H_n(A)$ and of $wH_n(C)$ in $H_n(C)$, for the class `w` of a cycle `z`
of `A`, is $H_n(C)$ if and only if every cycle of degree `n` of `C` is the sum of the image of a
cycle of `A`, of a product of `z` and a cycle, and of a boundary. -/
theorem range_homologyMap_sup_classRange_eq_top_iff (C : A.Under) (z : A.HomogeneousCycle) (n : ℕ) :
    LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤ ↔
      ∀ y ∈ C.algebra.grade n, C.algebra.differential y = 0 → ∃ a, A.differential a = 0 ∧
        ∃ b, C.algebra.differential b = 0 ∧
          ∃ c, y = C.hom a + C.hom z.val * b + C.algebra.differential c := by
  constructor
  · exact fun h _ hy hdy ↦ C.exists_eq_hom_add_hom_mul_add_of_sup_eq_top z h hy hdy
  · intro h
    refine eq_top_iff.2 fun y _ ↦ ?_
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha, b, hb, c, hc⟩ := h _ (gradeCycles.coe_mem y) (gradeCycles.differential_coe y)
    have ha' := mem_homogeneousCycles_iff.1 (gradedPart_mem_homogeneousCycles (𝒜 := A.grade) ha n)
    let a' := gradeCycles.ofMem _ _ _ ha'.1 ha'.2
    refine Submodule.mem_sup.2 ⟨_, ⟨Submodule.Quotient.mk a', rfl⟩,
      Submodule.Quotient.mk y - C.homologyMap n (Submodule.Quotient.mk a'), ?_, add_sub_cancel _ _⟩
    have hzb : ∃ b', C.algebra.differential b' = 0 ∧
        gradedPart C.algebra.grade (C.hom z.val * b) n = C.hom z.val * b' := by
      have hz := C.map_grade z.mem_grade
      rcases lt_or_ge n z.degree with hn | hn
      · exact ⟨0, map_zero _, by rw [gradedPart_mul_of_left_mem_of_lt hz b hn, mul_zero]⟩
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        exact ⟨_, (mem_homogeneousCycles_iff.1 (gradedPart_mem_homogeneousCycles
          (𝒜 := C.algebra.grade) hb k)).2, gradedPart_mul_of_left_mem hz b k⟩
    obtain ⟨b', hb', hzb⟩ := hzb
    refine (mk_mem_mulClassRange_iff (y - gradeCyclesMapOfLinearMap _ _ _ _ _ _ _ _ _ a')).2
      ⟨b', hb', ?_, gradedPart C.algebra.grade c (n + 1), gradedPart_mem _ _ _, ?_⟩
    · exact hzb ▸ gradedPart_mem C.algebra.grade _ n
    · have hyn := gradedPart_of_mem_same C.algebra.grade (gradeCycles.coe_mem y)
      rw [hc, gradedPart_add, gradedPart_add, C.gradedPart_hom, gradedPart_differential, hzb] at hyn
      rw [mapCycle_val]
      change _ = ((y : C.algebra.grade n) : C.algebra.carrier) - C.hom (gradedPart A.grade a n)
      rw [hc, ← hyn, add_assoc, add_sub_cancel_left]

/-! ### Transfer along an isomorphism -/

namespace ChainEquiv

variable {R' : Type u'} [CommRing R'] {A' : StrictCommDGAlgebra.{u', v'} R'}
  {φ : A.carrier → A'.carrier} {C : A.Under} {C' : A'.Under} (e : ChainEquiv φ C C')

include e

/-- Let an algebra under `A` and one under `A'` be isomorphic along a map $\varphi \colon A \to A'$
which sends cycles to cycles. If the map from $H_n(A)$ to the homology of the first is surjective,
then so is the map from $H_n(A')$ to the homology of the second. -/
theorem homologyMap_surjective (hφ : ∀ a, A.differential a = 0 → A'.differential (φ a) = 0) {n : ℕ}
    (h : Function.Surjective (C.homologyMap n)) : Function.Surjective (C'.homologyMap n) := by
  refine (C'.homologyMap_surjective_iff n).2 fun y hy hdy ↦ ?_
  obtain ⟨y, rfl⟩ := e.toAddEquiv.surjective y
  rw [← e.map_differential, EmbeddingLike.map_eq_zero_iff] at hdy
  obtain ⟨a, ha, c, rfl⟩ := (C.homologyMap_surjective_iff n).1 h y ((e.mem_grade_iff n y).1 hy) hdy
  exact ⟨φ a, hφ a ha, e.toAddEquiv c, by rw [map_add, e.map_hom, e.map_differential]⟩

/-- Let an algebra `C` under `A` and an algebra `C'` under `A'` be isomorphic along a map
$\varphi \colon A \to A'$ which sends cycles to cycles, and let `w` and `w'` be the classes of a
cycle `z` of `A` and of a cycle `z'` of `A'` with $z' = \varphi(z)$. If $H_n(C)$ is the sum of the
image of $H_n(A)$ and of its part $w H(C)$, then $H_n(C')$ is the sum of the image of $H_n(A')$ and
of its part $w' H(C')$. -/
theorem range_homologyMap_sup_classRange_eq_top
    (hφ : ∀ a, A.differential a = 0 → A'.differential (φ a) = 0) {z : A.HomogeneousCycle}
    {z' : A'.HomogeneousCycle} (hz : z'.val = φ z.val) {n : ℕ}
    (h : LinearMap.range (C.homologyMap n) ⊔ C.algebra.classRange (C.mapCycle z) n = ⊤) :
    LinearMap.range (C'.homologyMap n) ⊔ C'.algebra.classRange (C'.mapCycle z') n = ⊤ := by
  refine (C'.range_homologyMap_sup_classRange_eq_top_iff z' n).2 fun y hy hdy ↦ ?_
  obtain ⟨y, rfl⟩ := e.toAddEquiv.surjective y
  rw [← e.map_differential, EmbeddingLike.map_eq_zero_iff] at hdy
  obtain ⟨a, ha, b, hb, c, rfl⟩ := (C.range_homologyMap_sup_classRange_eq_top_iff z n).1 h y
    ((e.mem_grade_iff n y).1 hy) hdy
  exact ⟨φ a, hφ a ha, e.toAddEquiv b, by rw [← e.map_differential, hb, map_zero],
    e.toAddEquiv c, by rw [map_add, map_add, e.map_hom, e.map_hom_mul, e.map_differential, hz]⟩

/-- The converse of `homologyMap_surjective`, if the cycles of `A'` come from cycles of `A`. -/
theorem homologyMap_surjective_of_exists_cycle (hφ : ∀ a', A'.differential a' = 0 →
      ∃ a, A.differential a = 0 ∧ φ a = a') {n : ℕ}
    (h : Function.Surjective (C'.homologyMap n)) : Function.Surjective (C.homologyMap n) := by
  refine (C.homologyMap_surjective_iff n).2 fun y hy hdy ↦ ?_
  obtain ⟨a', ha', c, hc⟩ := (C'.homologyMap_surjective_iff n).1 h (e.toAddEquiv y)
    ((e.mem_grade_iff n y).2 hy) (by rw [← e.map_differential, hdy, map_zero])
  obtain ⟨a, ha, rfl⟩ := hφ a' ha'
  obtain ⟨c, rfl⟩ := e.toAddEquiv.surjective c
  exact ⟨a, ha, c, e.toAddEquiv.injective (by rw [hc, map_add, e.map_hom, e.map_differential])⟩

/-- If the image of `φ a` in `C'` is a boundary, so is the image of `a` in `C`. -/
theorem hom_mem_range_differential_of_hom_mem_range {a : A.carrier}
    (h : C'.hom (φ a) ∈ LinearMap.range C'.algebra.differential) :
    C.hom a ∈ LinearMap.range C.algebra.differential := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c, rfl⟩ := e.toAddEquiv.surjective c
  exact ⟨c, e.toAddEquiv.injective (by rw [e.map_differential, hc, e.map_hom])⟩

end ChainEquiv

end Under

/-! ### Cycles of degree zero -/

/-- The property of a cycle `z` that Nakayama's lemma gives if `z` has degree zero: for a finite
sequence of cycles, with extension $A\langle X\rangle$, if
$H_n(A\langle X\rangle)=\alpha(H_n(A))+wH_n(A\langle X\rangle)$ for the class `w` of `z`, then the
map $\alpha$ from $H_n(A)$ to $H_n(A\langle X\rangle)$ is surjective. -/
def IsNakayamaCycle (z : A.HomogeneousCycle) : Prop :=
  z.degree = 0 → ∀ (l : List A.HomogeneousCycle) (n : ℕ),
    LinearMap.range ((A.adjoinCycles l).homologyMap n) ⊔
      (A.adjoinCycles l).algebra.classRange ((A.adjoinCycles l).mapCycle z) n = ⊤ →
    Function.Surjective ((A.adjoinCycles l).homologyMap n)

/-- A cycle of positive degree has the property `IsNakayamaCycle`, which is a condition on cycles of
degree zero only. -/
theorem isNakayamaCycle_of_pos {z : A.HomogeneousCycle} (hz : 0 < z.degree) :
    A.IsNakayamaCycle z :=
  fun h ↦ (hz.ne' h).elim

namespace HomogeneousCycle

/-- A cycle of `A`, as a cycle of `A` over its component of degree zero. -/
@[simps]
def overGradeZero (z : A.HomogeneousCycle) : A.overGradeZero.HomogeneousCycle where
  degree := z.degree
  val := z.val
  mem_grade := z.mem_grade
  differential_eq_zero := z.differential_eq_zero

/-- The class of the cycle `z` lies in the Jacobson radical of $H_0(A)$, if `z` has degree zero: the
element `z` of $A_0$ lies in the Jacobson radical of the ideal $\partial(A_1)$, that is, in every
maximal ideal of $A_0$ which contains $\partial(A_1)$. -/
def IsInJacobsonRadical (z : A.HomogeneousCycle) : Prop :=
  ∀ a : A.GradeZero, z.degree = 0 → A.gradeZeroHom a = z.val →
    a ∈ A.overGradeZero.boundaryIdeal.jacobson

end HomogeneousCycle

variable (A) in
/-- The identity of `A`, to `A` as an algebra over its component of degree zero. -/
def toOverGradeZero (a : A.carrier) : A.overGradeZero.carrier :=
  a

variable (A) in
/-- The isomorphism of `A` over itself and of `A` over its component of degree zero. -/
def chainEquivOverGradeZero : Under.ChainEquiv A.toOverGradeZero
    (Under.refl A) (Under.refl A.overGradeZero) where
  toAddEquiv := AddEquiv.refl A.carrier
  mem_grade_iff _ _ := Iff.rfl
  map_differential _ := rfl
  map_hom_mul _ _ := rfl
  map_hom _ := rfl

/-- The extension of `A` by variables that kill a finite sequence of cycles is isomorphic to the
same extension of `A` regarded as an algebra over its component $A_0$ of degree zero. -/
theorem nonempty_chainEquiv_overGradeZero (l : List A.HomogeneousCycle) :
    Nonempty (Under.ChainEquiv A.toOverGradeZero (A.adjoinCycles l)
      (A.overGradeZero.adjoinCycles (l.map HomogeneousCycle.overGradeZero))) := by
  rw [adjoinCycles_eq_adjoinList, adjoinCycles_eq_adjoinList]
  exact A.chainEquivOverGradeZero.nonempty_adjoinList HomogeneousCycle.overGradeZero (fun _ ↦ rfl)
    (fun _ ↦ rfl) l

/-- **Nakayama's lemma**: if the modules $H_n(A)$ are Noetherian over $H_0(A)$ and the class of `z`
lies in the Jacobson radical of $H_0(A)$ if `z` has degree zero, then `z` satisfies
`IsNakayamaCycle`. -/
theorem isNakayamaCycle_of_isNoetherian
    (hA : ∀ n, IsNoetherian A.GradeZero (A.overGradeZero.homology n)) {z : A.HomogeneousCycle}
    (hz : z.IsInJacobsonRadical) : A.IsNakayamaCycle z := by
  intro h0 l n h
  obtain ⟨e⟩ := nonempty_chainEquiv_overGradeZero l
  let a := GradeZero.mk z.val (h0 ▸ z.mem_grade)
  have := isNoetherian_homology_adjoinCycles hA (l.map HomogeneousCycle.overGradeZero) n
  refine e.homologyMap_surjective_of_exists_cycle (fun a ha ↦ ⟨a, ha, rfl⟩)
    (LinearMap.range_eq_top.1 ?_)
  exact Under.range_homologyMap_eq_top _ (z := z.overGradeZero) h0 (r := a) (hz a h0 rfl) rfl
    (e.range_homologyMap_sup_classRange_eq_top (fun _ ha ↦ ha) rfl h)

/-- If $H_0(A)$ is a Noetherian ring, the classes of degree zero of large index of a sequence of
cycles vanish in the stages. -/
theorem exists_forall_hom_mem_range_of_isNoetherian
    [IsNoetherian A.GradeZero (A.overGradeZero.homology 0)] (z : ℕ → A.HomogeneousCycle) :
    ∃ K, ∀ k ≥ K, (z k).degree = 0 → (adjoinStage z k).hom (z k).val ∈
      LinearMap.range (adjoinStage z k).algebra.differential := by
  obtain ⟨K, hK⟩ := exists_forall_hom_mem_range (A := A.overGradeZero) fun k ↦ (z k).overGradeZero
  refine ⟨K, fun k hk h0 ↦ ?_⟩
  have h := hK k hk h0
  rw [adjoinStage_eq] at h ⊢
  obtain ⟨e⟩ := nonempty_chainEquiv_overGradeZero ((List.range k).map z)
  rw [List.map_map] at e
  exact e.hom_mem_range_differential_of_hom_mem_range h

/-! ### The canonical map -/

/-- The map $H_n(A)/(w)H(A)_n \to H_n(A\langle X\rangle)$, for a finite sequence of cycles. -/
noncomputable def quotientHomologyMap (l : List A.HomogeneousCycle) (n : ℕ) :
    A.homology n ⧸ classIdeal {y | y ∈ l} n →ₗ[R] (A.adjoinCycles l).algebra.homology n :=
  (classIdeal {y | y ∈ l} n).liftQ ((A.adjoinCycles l).homologyMap n) (classIdeal_le_ker l n)

/-- The map $H_n(A)/(w)H(A)_n \to H_n(A\langle X\rangle)$ for a finite sequence of cycles sends the
class of `x` to the image of `x` under $H_n(A) \to H_n(A\langle X\rangle)$. -/
theorem quotientHomologyMap_mk (l : List A.HomogeneousCycle) {n : ℕ} (x : A.homology n) :
    quotientHomologyMap l n (Submodule.Quotient.mk x) = (A.adjoinCycles l).homologyMap n x :=
  rfl

/-! ### Finite sequences -/

/-- **Proposition 6.1.7** ([Avr98]), (i) ⟹ (ii), for a finite sequence.

Source statement: "Let $A$ be a DG algebra, let $w = w_1, \dots, w_j, \dots$ be a sequence of
classes in $H(A)$, let $z$ be a sequence of cycles such that $\operatorname{cls}(z_j) = w_j$ for
each $i$, and let $\iota : A \hookrightarrow A\langle X \mid \partial(X) = z\rangle$ be a semi-free
$\Gamma$-extension.  Implications (i) ⟹ (ii) ⟹ (iii) then hold among the conditions: (i) The
sequence $w$ is regular in $H(A)$. (ii) The canonical map $\bar\iota : \frac{H(A)}{(w)H(A)} \to
H(A\langle X\rangle)$ is an isomorphism. (iii) The canonical map $H(\iota) : H(A) \to H(A\langle
X\rangle)$ is surjective."

The sequence is a list. Condition (i) is `IsRegularSequence`, the condition on annihilators; that
$(w)H(A)\ne H(A)$ is not needed. The infinite sequences are in
`IsRegularInfiniteSequence.quotientSequenceHomologyMap_bijective`. -/
@[paper Avr98 "6.1.7" "((i) ⟹ (ii), finite sequence)"]
theorem IsRegularSequence.quotientHomologyMap_bijective {l : List A.HomogeneousCycle}
    (h : IsRegularSequence l) (n : ℕ) : Function.Bijective (quotientHomologyMap l n) := by
  obtain ⟨h1, h2⟩ := h.homologyMap_surjective_and_ker n
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ h2.le), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := h1 y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- **Proposition 6.1.7** ([Avr98]), (ii) ⟹ (iii), for a finite sequence.

Source statement: "Let $A$ be a DG algebra, let $w = w_1, \dots, w_j, \dots$ be a sequence of
classes in $H(A)$, let $z$ be a sequence of cycles such that $\operatorname{cls}(z_j) = w_j$ for
each $i$, and let $\iota : A \hookrightarrow A\langle X \mid \partial(X) = z\rangle$ be a semi-free
$\Gamma$-extension.  Implications (i) ⟹ (ii) ⟹ (iii) then hold among the conditions: (i) The
sequence $w$ is regular in $H(A)$. (ii) The canonical map $\bar\iota : \frac{H(A)}{(w)H(A)} \to
H(A\langle X\rangle)$ is an isomorphism. (iii) The canonical map $H(\iota) : H(A) \to H(A\langle
X\rangle)$ is surjective."

The infinite sequences are in `homologyMap_adjoinSequence_surjective_of_bijective`. -/
@[paper Avr98 "6.1.7" "((ii) ⟹ (iii), finite sequence)"]
theorem homologyMap_adjoinCycles_surjective_of_bijective {l : List A.HomogeneousCycle} {n : ℕ}
    (h : Function.Bijective (quotientHomologyMap l n)) :
    Function.Surjective ((A.adjoinCycles l).homologyMap n) := fun y ↦ by
  obtain ⟨x, rfl⟩ := h.2 y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨x, rfl⟩

/-- [Avr98, Proposition 6.1.7] for a finite sequence, in terms of the property that Nakayama's lemma
gives for its classes of degree zero. -/
theorem isRegularSequence_tfae_of_forall {l : List A.HomogeneousCycle}
    (hl : ∀ l₁ z l₂, l = l₁ ++ z :: l₂ → z.degree = 0 → ∀ n,
      LinearMap.range ((A.adjoinCycles l₁).homologyMap n) ⊔
        (A.adjoinCycles l₁).algebra.classRange ((A.adjoinCycles l₁).mapCycle z) n = ⊤ →
      LinearMap.range ((A.adjoinCycles l₁).homologyMap n) = ⊤) :
    [IsRegularSequence l, ∀ n, Function.Bijective (quotientHomologyMap l n),
      ∀ n, Function.Surjective ((A.adjoinCycles l).homologyMap n)].TFAE := by
  tfae_have 1 → 2 := fun h n ↦ h.quotientHomologyMap_bijective n
  tfae_have 2 → 3 := fun h n ↦ homologyMap_adjoinCycles_surjective_of_bijective (h n)
  tfae_have 3 → 1 := isRegularSequence_of_surjective hl
  tfae_finish

/-- [Avr98, Proposition 6.1.7] for a finite sequence of cycles which satisfy `IsNakayamaCycle`. -/
theorem isRegularSequence_tfae {l : List A.HomogeneousCycle} (hl : ∀ z ∈ l, A.IsNakayamaCycle z) :
    [IsRegularSequence l, ∀ n, Function.Bijective (quotientHomologyMap l n),
      ∀ n, Function.Surjective ((A.adjoinCycles l).homologyMap n)].TFAE :=
  isRegularSequence_tfae_of_forall fun l₁ z l₂ h h0 n hn ↦
    LinearMap.range_eq_top.2 (hl z (by simp [h]) h0 l₁ n hn)

/-- A permutation of a regular sequence of classes of cycles which satisfy `IsNakayamaCycle` is
regular. -/
theorem IsRegularSequence.perm {l l' : List A.HomogeneousCycle}
    (hl : ∀ z ∈ l, A.IsNakayamaCycle z) (h : IsRegularSequence l) (hll' : l.Perm l') :
    IsRegularSequence l' := by
  obtain ⟨e⟩ := Under.nonempty_chainEquiv_adjoinList_of_perm hll' (Under.refl A)
  rw [← adjoinCycles_eq_adjoinList, ← adjoinCycles_eq_adjoinList] at e
  refine ((isRegularSequence_tfae fun z hz ↦ hl z (hll'.mem_iff.2 hz)).out 1 3).2 fun n ↦ ?_
  exact e.homologyMap_surjective (fun _ ha ↦ ha) (h.homologyMap_surjective_and_ker n).1

/-- **Proposition 6.1.7** ([Avr98]), the equivalence for one class.

Source statement: "The conditions are equivalent if $w = w_1$, or $|w_j| > 0$ for all $j$, or each
$H_i(A)$ is noetherian over $S = H_0(A)$ and all $w_j$ of degree zero are in the Jacobson radical of
$S$."

This is the case $w = w_1$.  The conditions are (i), the condition on annihilators
`IsRegularSequence`, (ii) and (iii), in this order. -/
@[paper Avr98 "6.1.7" "(equivalence, one class)"]
theorem isRegularSequence_singleton_tfae (z : A.HomogeneousCycle) :
    [IsRegularSequence [z], ∀ n, Function.Bijective (quotientHomologyMap [z] n),
      ∀ n, Function.Surjective ((A.adjoinCycles [z]).homologyMap n)].TFAE :=
  isRegularSequence_tfae_of_forall fun l₁ z' l₂ h _ n _ ↦ by
    obtain rfl : l₁ = [] := by
      rcases l₁ with _ | ⟨y, l₁⟩
      · rfl
      · simp at h
    exact LinearMap.range_eq_top.2 (Under.homologyMap_refl_surjective n)

/-! ### Infinite sequences -/

variable (z : ℕ → A.HomogeneousCycle)

/-- The classes $w_0, w_1, \dots$ of a sequence of cycles satisfy the condition on annihilators in
the definition of a regular sequence on $H(A)$: all initial segments do. -/
def IsRegularInfiniteSequence : Prop :=
  ∀ k, IsRegularSequence ((List.range k).map z)

/-- The members of the list $z_0, \dots, z_{k-1}$ are the values of `z` at the indices smaller than
`k`. -/
theorem setOf_mem_map_range (k : ℕ) : {y | y ∈ (List.range k).map z} = z '' Set.Iio k := by
  ext
  simp

/-- The image of $(w)H(A)$ in the homology of $A\langle X\rangle$ is zero. -/
theorem classIdeal_range_le_ker (n : ℕ) :
    classIdeal (Set.range z) n ≤ LinearMap.ker ((adjoinSequence z).homologyMap n) := by
  refine iSup₂_le ?_
  rintro _ ⟨k, rfl⟩ x hx
  refine LinearMap.mem_ker.2 ((homologyMap_adjoinSequence_eq_zero_iff z x).2 ⟨k + 1, ?_⟩)
  rw [adjoinStage_eq]
  refine LinearMap.mem_ker.1 (classIdeal_le_ker _ n (Submodule.mem_iSup_of_mem (z k)
    (Submodule.mem_iSup_of_mem ?_ hx)))
  simp only [setOf_mem_map_range]
  exact ⟨k, Set.mem_Iio.2 k.lt_succ_self, rfl⟩

/-- The map $H_n(A)/(w)H(A)_n \to H_n(A\langle X\rangle)$, for a sequence of cycles. -/
noncomputable def quotientSequenceHomologyMap (n : ℕ) :
    A.homology n ⧸ classIdeal (Set.range z) n →ₗ[R] (adjoinSequence z).algebra.homology n :=
  (classIdeal (Set.range z) n).liftQ ((adjoinSequence z).homologyMap n)
    (classIdeal_range_le_ker z n)

variable {z}

/-- For a regular sequence, $H(A) \to H(A\langle X\rangle)$ is surjective with kernel
$(w)H(A)$. -/
theorem IsRegularInfiniteSequence.homologyMap_surjective_and_ker
    (h : IsRegularInfiniteSequence z) (n : ℕ) :
    Function.Surjective ((adjoinSequence z).homologyMap n) ∧
      LinearMap.ker ((adjoinSequence z).homologyMap n) = classIdeal (Set.range z) n := by
  refine ⟨homologyMap_adjoinSequence_surjective z fun k ↦ ?_,
    le_antisymm (fun x hx ↦ ?_) (classIdeal_range_le_ker z n)⟩
  · rw [adjoinStage_eq]
    exact ((h k).homologyMap_surjective_and_ker n).1
  · obtain ⟨k, hk⟩ := (homologyMap_adjoinSequence_eq_zero_iff z x).1 (LinearMap.mem_ker.1 hx)
    rw [adjoinStage_eq] at hk
    have := ((h k).homologyMap_surjective_and_ker n).2.le (LinearMap.mem_ker.2 hk)
    rw [setOf_mem_map_range] at this
    exact classIdeal_mono (Set.image_subset_range _ _) n this

/-- **Proposition 6.1.7** ([Avr98]), (i) ⟹ (ii), for an infinite sequence.

Source statement: "Let $A$ be a DG algebra, let $w = w_1, \dots, w_j, \dots$ be a sequence of
classes in $H(A)$, let $z$ be a sequence of cycles such that $\operatorname{cls}(z_j) = w_j$ for
each $i$, and let $\iota : A \hookrightarrow A\langle X \mid \partial(X) = z\rangle$ be a semi-free
$\Gamma$-extension.  Implications (i) ⟹ (ii) ⟹ (iii) then hold among the conditions: (i) The
sequence $w$ is regular in $H(A)$. (ii) The canonical map $\bar\iota : \frac{H(A)}{(w)H(A)} \to
H(A\langle X\rangle)$ is an isomorphism. (iii) The canonical map $H(\iota) : H(A) \to H(A\langle
X\rangle)$ is surjective."

Condition (i) is `IsRegularInfiniteSequence`, the condition on annihilators; that
$(w)H(A)\ne H(A)$ is not needed. The finite sequences are in
`IsRegularSequence.quotientHomologyMap_bijective`. -/
@[paper Avr98 "6.1.7" "((i) ⟹ (ii), infinite sequence)"]
theorem IsRegularInfiniteSequence.quotientSequenceHomologyMap_bijective
    (h : IsRegularInfiniteSequence z) (n : ℕ) :
    Function.Bijective (quotientSequenceHomologyMap z n) := by
  obtain ⟨h1, h2⟩ := h.homologyMap_surjective_and_ker n
  refine ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ h2.le), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := h1 y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- **Proposition 6.1.7** ([Avr98]), (ii) ⟹ (iii), for an infinite sequence.

Source statement: "Let $A$ be a DG algebra, let $w = w_1, \dots, w_j, \dots$ be a sequence of
classes in $H(A)$, let $z$ be a sequence of cycles such that $\operatorname{cls}(z_j) = w_j$ for
each $i$, and let $\iota : A \hookrightarrow A\langle X \mid \partial(X) = z\rangle$ be a semi-free
$\Gamma$-extension.  Implications (i) ⟹ (ii) ⟹ (iii) then hold among the conditions: (i) The
sequence $w$ is regular in $H(A)$. (ii) The canonical map $\bar\iota : \frac{H(A)}{(w)H(A)} \to
H(A\langle X\rangle)$ is an isomorphism. (iii) The canonical map $H(\iota) : H(A) \to H(A\langle
X\rangle)$ is surjective."

The finite sequences are in `homologyMap_adjoinCycles_surjective_of_bijective`. -/
@[paper Avr98 "6.1.7" "((ii) ⟹ (iii), infinite sequence)"]
theorem homologyMap_adjoinSequence_surjective_of_bijective {n : ℕ}
    (h : Function.Bijective (quotientSequenceHomologyMap z n)) :
    Function.Surjective ((adjoinSequence z).homologyMap n) := fun y ↦ by
  obtain ⟨x, rfl⟩ := h.2 y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨x, rfl⟩

/-- [Avr98, Proposition 6.1.7] for a sequence of cycles which satisfy `IsNakayamaCycle` and whose
classes of degree zero of large index vanish in the stages. -/
theorem isRegularInfiniteSequence_tfae (hz : ∀ k, A.IsNakayamaCycle (z k)) {K : ℕ}
    (hK : ∀ k ≥ K, (z k).degree = 0 → (adjoinStage z k).hom (z k).val ∈
      LinearMap.range (adjoinStage z k).algebra.differential) :
    [IsRegularInfiniteSequence z, ∀ n, Function.Bijective (quotientSequenceHomologyMap z n),
      ∀ n, Function.Surjective ((adjoinSequence z).homologyMap n)].TFAE := by
  tfae_have 1 → 2 := fun h n ↦ h.quotientSequenceHomologyMap_bijective n
  tfae_have 2 → 3 := fun h n ↦ homologyMap_adjoinSequence_surjective_of_bijective (h n)
  tfae_have 3 → 1 := fun h k ↦ by
    refine ((isRegularSequence_tfae fun y hy ↦ ?_).out 1 3).2 fun n ↦ ?_
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact hz j
    · rw [← adjoinStage_eq]
      refine homologyMap_adjoinStage_surjective (fun k h0 n hn ↦ ?_) hK h k n
      rw [adjoinStage_eq] at hn ⊢
      exact LinearMap.range_eq_top.2 (hz k h0 _ n hn)
  tfae_finish

/-- If the classes of a sequence of cycles which satisfy `IsNakayamaCycle` form a regular sequence,
so do those of $z_{\sigma(0)}, z_{\sigma(1)}, \dots$, for an injective map $\sigma$, for example a
permutation. -/
theorem IsRegularInfiniteSequence.comp_injective (hz : ∀ k, A.IsNakayamaCycle (z k))
    (h : IsRegularInfiniteSequence z) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    IsRegularInfiniteSequence (z ∘ σ) := by
  intro k
  obtain ⟨N, hN⟩ : ∃ N, ∀ i < k, σ i < N :=
    ⟨(Finset.range k).sup σ + 1, fun i hi ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := σ) (Finset.mem_range.2 hi))⟩
  have hsub : ((List.range k).map σ).Subperm (List.range N) :=
    List.subperm_of_subset (List.nodup_range.map hσ) fun j hj ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hj
      exact List.mem_range.2 (hN i (List.mem_range.1 hi))
  obtain ⟨l', hl', hs⟩ := hsub
  obtain ⟨l, hl⟩ := hs.exists_perm_append
  have hreg := (h N).perm (fun y hy ↦ by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
    exact hz j) ((hl.trans (hl'.append_right l)).map z)
  rw [List.map_append, List.map_map] at hreg
  exact hreg.of_append

/-! ### The ideal of the classes is proper -/

/-- The elements of $A_0$ in the Jacobson radical of the ideal $\partial(A_1)$. -/
noncomputable def radicalSubmodule (A : StrictCommDGAlgebra.{u, v} R) : Submodule R A.carrier where
  carrier := {y | ∃ a ∈ A.overGradeZero.boundaryIdeal.jacobson, A.gradeZeroHom a = y}
  zero_mem' := ⟨0, zero_mem _, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, add_mem ha hb, map_add _ _ _⟩
  smul_mem' := by
    rintro r _ ⟨a, ha, rfl⟩
    refine ⟨GradeZero.mk _ (SetLike.algebraMap_mem_graded A.grade r) * a,
      Ideal.mul_mem_left _ _ ha, ?_⟩
    rw [map_mul, gradeZeroHom_mk, Algebra.smul_def]

/-- If the classes `w` of degree zero of a set of cycles lie in the Jacobson radical of $H_0(A)$,
then the elements of $(w)H(A)$ of degree zero lie in the Jacobson radical of $H_0(A)$. -/
theorem classIdeal_zero_le {s : Set A.HomogeneousCycle} (hs : ∀ z ∈ s, z.IsInJacobsonRadical) :
    classIdeal s 0 ≤ (A.radicalSubmodule.comap ((A.grade 0).subtype ∘ₗ
      (gradeCycles A.grade A.differential 0).subtype)).map (Submodule.mkQ _) := by
  refine iSup₂_le fun z hz x hx ↦ ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rcases Nat.eq_zero_or_pos z.degree with h0 | h0
  · obtain ⟨b, hb, hzb, c, hc, hx⟩ := (mk_mem_mulClassRange_iff x).1 hx
    obtain ⟨b', -, hzb', ⟨j, hj, hbj⟩ | ⟨h, -⟩⟩ :=
      exists_homogeneous_mul_eq A.grade A.differential z.mem_grade hb hzb
    · obtain rfl : j = 0 := by lia
      let a := GradeZero.mk z.val (h0 ▸ z.mem_grade)
      refine ⟨gradeCycles.ofMem A.grade A.differential (z.val * b) hzb
        (IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := A.grade) hzb),
        ⟨a * GradeZero.mk b' hbj, Ideal.mul_mem_right _ _ (hs z hz a h0 rfl), hzb'⟩, ?_⟩
      refine (gradeHomology_mk_eq_mk_iff A.grade A.differential _ x).2 ⟨-c, neg_mem hc, ?_⟩
      rw [gradeCycles.coe_ofMem, map_neg, ← hx, sub_add_cancel_left]
    · lia
  · rw [classRange, mulClassRange_eq_bot _ _ z.mem_grade h0] at hx
    rw [(Submodule.mem_bot R).1 hx]
    exact zero_mem _

/-- If $H_0(A)\ne0$ and the classes `w` of degree zero of a set of cycles lie in the Jacobson
radical of $H_0(A)$, then $(w)H(A)\ne H(A)$. In particular this holds if all the cycles have
positive degree. -/
theorem classIdeal_zero_ne_top [Nontrivial (A.homology 0)] {s : Set A.HomogeneousCycle}
    (hs : ∀ z ∈ s, z.IsInJacobsonRadical) : classIdeal s 0 ≠ ⊤ := by
  intro htop
  have h1 : (1 : A.carrier) ∈ A.grade 0 := SetLike.GradedOne.one_mem
  obtain ⟨y, ⟨a, ha, hay⟩, hy⟩ := (htop.ge.trans (classIdeal_zero_le hs))
    (Submodule.mem_top (x := Submodule.Quotient.mk (gradeCycles.ofMem A.grade A.differential 1 h1
      (IsDifferentialGradedAlgebra.d_grade_zero (𝒜 := A.grade) h1))))
  obtain ⟨c, -, hc⟩ := (gradeHomology_mk_eq_mk_iff A.grade A.differential y _).1 hy
  replace hc : A.differential c = A.gradeZeroHom (a - 1) := by
    rw [map_sub, map_one, hay]
    exact hc
  have htop' : A.overGradeZero.boundaryIdeal = ⊤ := by
    refine Ideal.jacobson_eq_top_iff.1 ((Ideal.eq_top_iff_one _).2 ?_)
    have : a - 1 ∈ A.overGradeZero.boundaryIdeal.jacobson :=
      Ideal.le_jacobson (mem_boundaryIdeal.2 ⟨c, hc⟩)
    simpa using sub_mem ha this
  obtain ⟨e, he⟩ := mem_boundaryIdeal.1 (htop' ▸ Submodule.mem_top (x := (1 : A.GradeZero)))
  replace he : A.differential e = 1 := he.trans (map_one A.gradeZeroHom)
  obtain ⟨x, hx⟩ := exists_ne (0 : A.homology 0)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine hx ((gradeHomology_mk_eq_zero_iff A.grade A.differential x).2
    (mem_homogeneousBoundaries_iff.1 (mem_homogeneousBoundaries_of_mem_range
      (gradeCycles.coe_mem x) ?_)))
  have := IsDifferentialGradedAlgebra.mul_mem_range_of_mem_range (dA := A.differential) A.grade
    (x := 1) ⟨e, he⟩ (gradeCycles.differential_coe x)
  rwa [one_mul] at this

/-! ### The equivalences and the permutations -/

/-- **Proposition 6.1.7** ([Avr98]), the equivalence for a finite sequence of classes of positive
degree.

Source statement: "The conditions are equivalent if $w = w_1$, or $|w_j| > 0$ for all $j$, or each
$H_i(A)$ is noetherian over $S = H_0(A)$ and all $w_j$ of degree zero are in the Jacobson radical of
$S$."

This is the second case.  The conditions are (i), the condition on annihilators
`IsRegularSequence`, (ii) and (iii), in this order.  If $H_0(A)\ne0$, then $(w)H(A)\ne H(A)$ by
`classIdeal_zero_ne_top`. -/
@[paper Avr98 "6.1.7" "(equivalence, positive degrees, finite sequence)"]
theorem isRegularSequence_tfae_of_pos {l : List A.HomogeneousCycle}
    (hl : ∀ z ∈ l, 0 < z.degree) :
    [IsRegularSequence l, ∀ n, Function.Bijective (quotientHomologyMap l n),
      ∀ n, Function.Surjective ((A.adjoinCycles l).homologyMap n)].TFAE :=
  isRegularSequence_tfae fun z hz ↦ isNakayamaCycle_of_pos (hl z hz)

/-- **Proposition 6.1.7** ([Avr98]), the equivalence for an infinite sequence of classes of positive
degree.

Source statement: "The conditions are equivalent if $w = w_1$, or $|w_j| > 0$ for all $j$, or each
$H_i(A)$ is noetherian over $S = H_0(A)$ and all $w_j$ of degree zero are in the Jacobson radical of
$S$."

This is the second case.  The conditions are (i), the condition on annihilators
`IsRegularInfiniteSequence`, (ii) and (iii), in this order.  If $H_0(A)\ne0$, then
$(w)H(A)\ne H(A)$ by `classIdeal_zero_ne_top`. -/
@[paper Avr98 "6.1.7" "(equivalence, positive degrees, infinite sequence)"]
theorem isRegularInfiniteSequence_tfae_of_pos (hz : ∀ k, 0 < (z k).degree) :
    [IsRegularInfiniteSequence z, ∀ n, Function.Bijective (quotientSequenceHomologyMap z n),
      ∀ n, Function.Surjective ((adjoinSequence z).homologyMap n)].TFAE :=
  isRegularInfiniteSequence_tfae (K := 0) (fun k ↦ isNakayamaCycle_of_pos (hz k))
    fun k _ h ↦ ((hz k).ne' h).elim

/-- **Proposition 6.1.7** ([Avr98]), the equivalence for a finite sequence, in the Noetherian case.

Source statement: "The conditions are equivalent if $w = w_1$, or $|w_j| > 0$ for all $j$, or each
$H_i(A)$ is noetherian over $S = H_0(A)$ and all $w_j$ of degree zero are in the Jacobson radical of
$S$."

This is the third case.  The conditions are (i), the condition on annihilators
`IsRegularSequence`, (ii) and (iii), in this order.  The ring $A_0$ acts on
$H_i(A)$ through its quotient $S=A_0/\partial(A_1)$, so that $H_i(A)$ is Noetherian over $S$ if and
only if it is over $A_0$, `GradeZero`.  If $S\ne0$, then $(w)H(A)\ne H(A)$ by
`classIdeal_zero_ne_top`. -/
@[paper Avr98 "6.1.7" "(equivalence, Noetherian case, finite sequence)"]
theorem isRegularSequence_tfae_of_isNoetherian
    (hA : ∀ n, IsNoetherian A.GradeZero (A.overGradeZero.homology n))
    {l : List A.HomogeneousCycle} (hl : ∀ z ∈ l, z.IsInJacobsonRadical) :
    [IsRegularSequence l, ∀ n, Function.Bijective (quotientHomologyMap l n),
      ∀ n, Function.Surjective ((A.adjoinCycles l).homologyMap n)].TFAE :=
  isRegularSequence_tfae fun z hz ↦ isNakayamaCycle_of_isNoetherian hA (hl z hz)

/-- **Proposition 6.1.7** ([Avr98]), the equivalence for an infinite sequence, in the Noetherian
case.

Source statement: "The conditions are equivalent if $w = w_1$, or $|w_j| > 0$ for all $j$, or each
$H_i(A)$ is noetherian over $S = H_0(A)$ and all $w_j$ of degree zero are in the Jacobson radical of
$S$."

This is the third case.  The conditions are (i), the condition on annihilators
`IsRegularInfiniteSequence`, (ii) and (iii), in this order.  The ring $A_0$ acts on
$H_i(A)$ through its quotient $S=A_0/\partial(A_1)$, so that $H_i(A)$ is Noetherian over $S$ if and
only if it is over $A_0$, `GradeZero`.  If $S\ne0$, then $(w)H(A)\ne H(A)$ by
`classIdeal_zero_ne_top`. -/
@[paper Avr98 "6.1.7" "(equivalence, Noetherian case, infinite sequence)"]
theorem isRegularInfiniteSequence_tfae_of_isNoetherian
    (hA : ∀ n, IsNoetherian A.GradeZero (A.overGradeZero.homology n))
    (hz : ∀ k, (z k).IsInJacobsonRadical) :
    [IsRegularInfiniteSequence z, ∀ n, Function.Bijective (quotientSequenceHomologyMap z n),
      ∀ n, Function.Surjective ((adjoinSequence z).homologyMap n)].TFAE := by
  have := hA 0
  obtain ⟨K, hK⟩ := exists_forall_hom_mem_range_of_isNoetherian z
  exact isRegularInfiniteSequence_tfae (fun k ↦ isNakayamaCycle_of_isNoetherian hA (hz k)) hK

/-- **Proposition 6.1.7** ([Avr98]), the permutations of a finite sequence of classes of positive
degree.

Source statement: "In these cases, any permutation of a regular sequence is itself regular."

Regular is the condition on annihilators `IsRegularSequence`. -/
@[paper Avr98 "6.1.7" "(permutations, positive degrees, finite sequence)"]
theorem IsRegularSequence.perm_of_pos {l l' : List A.HomogeneousCycle}
    (hl : ∀ z ∈ l, 0 < z.degree) (h : IsRegularSequence l) (hll' : l.Perm l') :
    IsRegularSequence l' :=
  h.perm (fun z hz ↦ isNakayamaCycle_of_pos (hl z hz)) hll'

/-- **Proposition 6.1.7** ([Avr98]), the permutations of a finite sequence, in the Noetherian case.

Source statement: "In these cases, any permutation of a regular sequence is itself regular."

Regular is the condition on annihilators `IsRegularSequence`. -/
@[paper Avr98 "6.1.7" "(permutations, Noetherian case, finite sequence)"]
theorem IsRegularSequence.perm_of_isNoetherian
    (hA : ∀ n, IsNoetherian A.GradeZero (A.overGradeZero.homology n))
    {l l' : List A.HomogeneousCycle} (hl : ∀ z ∈ l, z.IsInJacobsonRadical)
    (h : IsRegularSequence l) (hll' : l.Perm l') : IsRegularSequence l' :=
  h.perm (fun z hz ↦ isNakayamaCycle_of_isNoetherian hA (hl z hz)) hll'

/-- **Proposition 6.1.7** ([Avr98]), the permutations of an infinite sequence of classes of positive
degree.

Source statement: "In these cases, any permutation of a regular sequence is itself regular."

Regular is the condition on annihilators `IsRegularInfiniteSequence`.  The map $\sigma$ need only be
injective. -/
@[paper Avr98 "6.1.7" "(permutations, positive degrees, infinite sequence)"]
theorem IsRegularInfiniteSequence.comp_injective_of_pos (hz : ∀ k, 0 < (z k).degree)
    (h : IsRegularInfiniteSequence z) {σ : ℕ → ℕ} (hσ : Function.Injective σ) :
    IsRegularInfiniteSequence (z ∘ σ) :=
  h.comp_injective (fun k ↦ isNakayamaCycle_of_pos (hz k)) hσ

/-- **Proposition 6.1.7** ([Avr98]), the permutations of an infinite sequence, in the Noetherian
case.

Source statement: "In these cases, any permutation of a regular sequence is itself regular."

Regular is the condition on annihilators `IsRegularInfiniteSequence`.  The map $\sigma$ need only be
injective. -/
@[paper Avr98 "6.1.7" "(permutations, Noetherian case, infinite sequence)"]
theorem IsRegularInfiniteSequence.comp_injective_of_isNoetherian
    (hA : ∀ n, IsNoetherian A.GradeZero (A.overGradeZero.homology n))
    (hz : ∀ k, (z k).IsInJacobsonRadical) (h : IsRegularInfiniteSequence z) {σ : ℕ → ℕ}
    (hσ : Function.Injective σ) : IsRegularInfiniteSequence (z ∘ σ) :=
  h.comp_injective (fun k ↦ isNakayamaCycle_of_isNoetherian hA (hz k)) hσ

end StrictCommDGAlgebra

end DividedPowers.TateResolution
