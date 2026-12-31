/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinEvenVariables
public import Preliminaries.DividedPowerAlgebra.TateResolution.KoszulExtensionTensor
public import Preliminaries.DividedPowerAlgebra.TateResolution.RegularCycleSequenceDefs
public import Preliminaries.DividedPowerAlgebra.TateResolution.RegularHomogeneousSequence

/-!
# Regular sequences of classes of one odd degree

Let $A$ be a strictly graded-commutative differential graded algebra and $z_1, \dots, z_r$ cycles of
one odd degree $d$, with classes $w_1, \dots, w_r$.  If the classes form a regular sequence on
$H(A)$, then $H(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle) = H(A)/(w_1, \dots,
w_r)H(A)$ ([Avr98, Proposition 6.1.7]).  This is proved for the algebra `adjoinCycles`, for cycles
of any degrees, and for `IsRegularSequence`, stated on homology.  Here both are compared with the
algebra `adjoinEvenVariables` and with `IsRegularCycleSequence`, which is stated on cycles.

## Main definitions

* `DividedPowers.TateResolution.StrictCommDGAlgebra.underAdjoinEvenVariables`: the algebra
  $A\langle x_1, \dots, x_r\rangle$ with its map from $A$.

## Main results

In the namespace `DividedPowers.TateResolution.StrictCommDGAlgebra`:

* `adjoinCycles_ofFn`: the two constructions of $A\langle X\rangle$ agree.
* `isRegularSequence_ofFn`: regularity on cycles gives regularity on homology.
* `exists_sub_adjoinEvenVariablesHom_mem_boundaries`: $H(A) \to H(A\langle X\rangle)$ is surjective
  for a regular sequence.
* `cycles_adjoinEvenVariables_le_boundaries`: if moreover the $w_i$ generate the homology in
  positive degrees, then $A\langle X\rangle$ is acyclic in positive degrees.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Example 6.1.2 and Proposition 6.1.7.

## Tags

regular sequence, homology, divided power variable, differential graded algebra
-/

@[expose] public section

namespace DividedPowers.TateResolution.StrictCommDGAlgebra

universe u v

variable {R : Type u} [CommRing R] (B : StrictCommDGAlgebra.{u, v} R) {d : ℕ}

/-- A cycle of degree $d$, as a homogeneous cycle. -/
@[simps]
def toHomogeneousCycle (z : B.cycles d) : B.HomogeneousCycle where
  degree := d
  val := z
  mem_grade := z.2.1
  differential_eq_zero := z.2.2

/-! ### The algebra $A\langle x_1, \dots, x_r\rangle$ -/

/-- The algebra $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ over $A$, for cycles of
one odd degree. -/
noncomputable def underAdjoinEvenVariables (hd : Odd d) {r : ℕ} (z : Fin r → B.cycles d) :
    B.Under where
  algebra := adjoinEvenVariables d hd r B z
  hom := adjoinEvenVariablesHom d hd r B z
  map_grade := adjoinEvenVariablesHom_mem_grade d hd r B z
  comm := differential_adjoinEvenVariablesHom d hd r B z

variable {B}

/-- Let `C` be an algebra over `A`, and let `z'` be the images in `C` of cycles `z` of `A`, all of
one odd degree `d`. Then adjoining to `C` the variables killing `z` one after the other gives the
algebra $C\langle x_1,\dots,x_r\mid\partial x_i=z'_i\rangle$ of `underAdjoinEvenVariables`. -/
theorem Under.adjoinList_ofFn (hd : Odd d) {r : ℕ} (C : B.Under) (z : Fin r → B.cycles d)
    (z' : Fin r → C.algebra.cycles d) (hz : ∀ i, (z' i : C.algebra.carrier) = C.hom (z i)) :
    C.adjoinList (List.ofFn fun i ↦ B.toHomogeneousCycle (z i)) =
      C.comp (C.algebra.underAdjoinEvenVariables hd z') := by
  induction r generalizing C with
  | zero => rfl
  | succ r ih =>
    rw [List.ofFn_succ, adjoinList_cons]
    have hz₀ : C.mapCycle (B.toHomogeneousCycle (z 0)) = C.algebra.toHomogeneousCycle (z' 0) := by
      simp only [mapCycle, toHomogeneousCycle, hz 0]
    have h : C.adjoin (B.toHomogeneousCycle (z 0)) =
        C.comp (C.algebra.adjoinDividedPowerVariable (C.algebra.toHomogeneousCycle (z' 0)) hd) := by
      rw [adjoin, hz₀, adjoinCycle_of_odd (show Odd (toHomogeneousCycle _ (z' 0)).degree from hd)]
    rw [h]
    exact ih (C.comp (C.algebra.adjoinDividedPowerVariable
      (C.algebra.toHomogeneousCycle (z' 0)) hd)) (fun i ↦ z i.succ)
      (fun i ↦ C.algebra.adjoinEvenVariableCycle d hd (z' 0) d (z' i.succ))
      fun i ↦ congrArg (C.algebra.adjoinEvenVariableHom d hd (z' 0)) (hz i.succ)

/-- For cycles of one odd degree, the algebra `adjoinCycles`, which adjoins to $A$ one variable for
each cycle of a list, is $A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$. -/
theorem adjoinCycles_ofFn (hd : Odd d) {r : ℕ} (z : Fin r → B.cycles d) :
    B.adjoinCycles (List.ofFn fun i ↦ B.toHomogeneousCycle (z i)) =
      B.underAdjoinEvenVariables hd z :=
  (adjoinCycles_eq_adjoinList _).trans <| Under.adjoinList_ofFn hd (Under.refl B) z z fun _ ↦ rfl

/-! ### The ideal of the classes -/

private theorem classIdeal_image_eq_iSup {r : ℕ} (z : Fin r → B.cycles d) (s : Finset (Fin r))
    (n : ℕ) : classIdeal ((fun i ↦ B.toHomogeneousCycle (z i)) '' s) (d + n) =
      ⨆ i ∈ s, LinearMap.range
        (gradeHomologyMulLeft B.grade B.differential (z i) (z i).2.1 (z i).2.2 n) := by
  rw [classIdeal, iSup_image]
  simp only [Finset.mem_coe]
  exact iSup_congr fun i ↦ iSup_congr fun _ ↦
    mulClassRange_add B.grade B.differential (z i).2.1 (z i).2.2 n

/-- The products $z_ib_i$ of cycles, as cycles of degree $d+n$. -/
private theorem exists_gradeCycles_mul {r : ℕ} (z : Fin r → B.cycles d) (s : Finset (Fin r)) {n : ℕ}
    (b : Fin r → B.carrier) (hb : ∀ i, b i ∈ B.grade n) (hdb : ∀ i, B.differential (b i) = 0) :
    ∃ w : Fin r → gradeCycles B.grade B.differential (d + n),
      (∀ i, gradeHomologyMulLeft B.grade B.differential (z i) (z i).2.1 (z i).2.2 n
        (Submodule.Quotient.mk (gradeCycles.ofMem B.grade B.differential (b i) (hb i) (hdb i))) =
          Submodule.Quotient.mk (w i)) ∧
      (((∑ i ∈ s, w i : gradeCycles B.grade B.differential (d + n)) : B.grade (d + n)) :
        B.carrier) = ∑ i ∈ s, (z i : B.carrier) * b i := by
  refine ⟨fun i ↦ gradeCycles.ofMem B.grade B.differential ((z i : B.carrier) * b i)
    (SetLike.mul_mem_graded (z i).2.1 (hb i)) (by
      rw [B.differential_mul_of_mem_grade (z i).2.1, (mem_cycles_iff.1 (z i).2).2, hdb,
        zero_mul, mul_zero, smul_zero, add_zero]),
    fun i ↦ gradeHomologyMulLeft_mk _ _ _ _ _ _ _ _ rfl, ?_⟩
  exact (congrArg Subtype.val (Submodule.coe_sum _ _ _)).trans (Submodule.coe_sum _ _ _)

/-- The elements of $(w_i)_{i \in s}H(A)$ of degree $d + n$, on cycles. -/
theorem mk_mem_classIdeal_image_iff {r : ℕ} (z : Fin r → B.cycles d) (s : Finset (Fin r)) {n : ℕ}
    (x : gradeCycles B.grade B.differential (d + n)) :
    (Submodule.Quotient.mk x : B.homology (d + n)) ∈
        classIdeal ((fun i ↦ B.toHomogeneousCycle (z i)) '' s) (d + n) ↔
      ∃ (b : Fin r → B.carrier) (c : B.carrier), (∀ i, b i ∈ B.grade n) ∧
        (∀ i, B.differential (b i) = 0) ∧ c ∈ B.grade (d + n + 1) ∧
        ((x : B.grade (d + n)) : B.carrier) = ∑ i ∈ s, (z i : B.carrier) * b i +
          B.differential c := by
  rw [classIdeal_image_eq_iSup]
  constructor
  · intro h
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 h
    choose y hy using fun i ↦ (μ i).2
    choose b hb using fun i ↦ Submodule.Quotient.mk_surjective _ (y i)
    have hb₁ (i) := gradeCycles.coe_mem (b i)
    have hb₂ (i) := gradeCycles.differential_coe (b i)
    obtain ⟨w, hw, hsum⟩ := exists_gradeCycles_mul z s _ hb₁ hb₂
    obtain ⟨c, hc, hdc⟩ := (gradeHomology_mk_eq_mk_iff B.grade B.differential x
      (∑ i ∈ s, w i)).1 (by
        rw [← hμ]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (map_sum (Submodule.mkQ _) w s).symm
        rw [← hy i, ← hb i]
        exact hw i)
    exact ⟨_, c, hb₁, hb₂, hc, by rw [hdc, ← hsum]; abel⟩
  · rintro ⟨b, c, hb, hdb, hc, hx⟩
    obtain ⟨w, hw, hsum⟩ := exists_gradeCycles_mul z s b hb hdb
    have h : (Submodule.Quotient.mk x : B.homology (d + n)) =
        Submodule.Quotient.mk (∑ i ∈ s, w i) :=
      (gradeHomology_mk_eq_mk_iff B.grade B.differential _ _).2
        ⟨c, hc, by rw [hx, hsum, add_sub_cancel_left]⟩
    rw [h, show (Submodule.Quotient.mk (∑ i ∈ s, w i) : B.homology (d + n)) =
      ∑ i ∈ s, Submodule.Quotient.mk (w i) from map_sum (Submodule.mkQ _) _ s]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨_, hw i⟩)

/-- A term of the list of the values of `ζ` is a value $\zeta(j)$, and the terms before it are the
values at the $i<j$. -/
private theorem exists_eq_and_setOf_mem_eq_image_Iio {α : Type*} {r : ℕ} {ζ : Fin r → α}
    {l₁ l₂ : List α} {z₀ : α} (hl : List.ofFn ζ = l₁ ++ z₀ :: l₂) :
    ∃ j : Fin r, ζ j = z₀ ∧ {y | y ∈ l₁} = ζ '' (Finset.Iio j : Finset (Fin r)) ∧
      insert (ζ j) {y | y ∈ l₁} = ζ '' (Finset.Iic j : Finset (Fin r)) := by
  have hlen : l₁.length < r := by
    have := congrArg List.length hl
    simp only [List.length_ofFn, List.length_append, List.length_cons] at this
    lia
  let j : Fin r := ⟨l₁.length, hlen⟩
  have hget (i : ℕ) (hi : i < r) : (l₁ ++ z₀ :: l₂)[i]? = some (ζ ⟨i, hi⟩) := by
    rw [← hl, List.getElem?_ofFn, dite_eq_left hi]
  have hj : ζ j = z₀ := by
    have := hget l₁.length hlen
    simpa using this.symm
  have hs : {y | y ∈ l₁} = ζ '' (Finset.Iio j : Finset (Fin r)) := by
    ext y
    simp only [Set.mem_ofPred_eq, List.mem_iff_getElem?, Set.mem_image, Finset.coe_Iio, Set.mem_Iio]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨hi', -⟩ := List.getElem?_eq_some_iff.1 hi
      refine ⟨⟨i, hi'.trans hlen⟩, hi', ?_⟩
      have := hget i (hi'.trans hlen)
      rw [List.getElem?_append_left hi', hi] at this
      exact (Option.some.inj this).symm
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by rw [← hget i i.2, List.getElem?_append_left hi]⟩
  refine ⟨j, hj, hs, ?_⟩
  rw [hs, ← Set.image_insert_eq]
  congr 1
  ext i
  simp [le_iff_eq_or_lt]

/-- For cycles of one odd degree, the regularity of the sequence of classes stated on cycles gives
the regularity stated on homology. -/
theorem isRegularSequence_ofFn (hd : Odd d) {r : ℕ} (z : Fin r → B.cycles d)
    (h : IsRegularCycleSequence B.grade B.differential d fun i ↦ (z i : B.carrier)) :
    IsRegularSequence (List.ofFn fun i ↦ B.toHomogeneousCycle (z i)) := by
  intro l₁ z₀ l₂ hl n x hx
  let ζ : Fin r → B.HomogeneousCycle := fun i ↦ B.toHomogeneousCycle (z i)
  obtain ⟨j, rfl, hs, hs'⟩ := exists_eq_and_setOf_mem_eq_image_Iio hl
  rw [ite_eq_right (Nat.not_even_iff_odd.2 (show Odd (ζ j).degree from hd)), hs']
  rw [hs] at hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, c, hb, hdb, hc, hxc⟩ := (mk_mem_classIdeal_image_iff z _
    (gradeCycles.ofMem B.grade B.differential ((z j : B.carrier) * ((x : B.grade n) : B.carrier))
      (SetLike.mul_mem_graded (z j).2.1 (gradeCycles.coe_mem x)) (by
        rw [B.differential_mul_of_mem_grade (z j).2.1, (mem_cycles_iff.1 (z j).2).2,
          gradeCycles.differential_coe, zero_mul, mul_zero, smul_zero, add_zero]))).1 (by
    rw [← gradeHomologyMulLeft_mk B.grade B.differential (z j) (z j).2.1 (z j).2.2 n x _ rfl]
    exact hx)
  rcases lt_or_ge n d with hn | hn
  · obtain ⟨c', hc', hdc'⟩ := h.exists_differential_eq_of_lt j n hn _ (gradeCycles.coe_mem x)
      (gradeCycles.differential_coe x) b hb hdb c hc hxc
    rw [(gradeHomology_mk_eq_zero_iff B.grade B.differential x).2 ⟨c', hc', hdc'⟩]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨a, c', ha, hda, hc', hac⟩ := h.exists_eq_sum_mul_add_differential j k _
      (gradeCycles.coe_mem x) (gradeCycles.differential_coe x) b hb hdb c hc hxc
    exact (mk_mem_classIdeal_image_iff z _ x).2 ⟨a, c', ha, hda, hc', hac⟩

/-! ### The homology of $A\langle x_1, \dots, x_r\rangle$ -/

variable (B) (hd : Odd d) (r : ℕ) (z : Fin r → B.cycles d)

/-- If the classes of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a regular sequence on
$H(A)$, then $H(A) \to H(A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle)$ is surjective, by
[Avr98, Proposition 6.1.7]: every cycle of degree $n$ is the image of a cycle of degree $n$ of $A$
plus a boundary. -/
theorem exists_sub_adjoinEvenVariablesHom_mem_boundaries
    (h : IsRegularCycleSequence B.grade B.differential d fun i ↦ (z i : B.carrier)) (n : ℕ)
    (y : (adjoinEvenVariables d hd r B z).carrier)
    (hy : y ∈ (adjoinEvenVariables d hd r B z).cycles n) :
    ∃ a ∈ B.cycles n, y - (adjoinEvenVariablesHom d hd r B z) a ∈
      (adjoinEvenVariables d hd r B z).boundaries n := by
  have hs := homologyMap_adjoinCycles_surjective_of_bijective
    ((isRegularSequence_ofFn hd z h).quotientHomologyMap_bijective n)
  rw [adjoinCycles_ofFn hd] at hs
  obtain ⟨x, hx⟩ := hs (Submodule.Quotient.mk (gradeCycles.ofMem _ _ y hy.1 hy.2))
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨w, hw, hdw⟩ := (gradeHomology_mk_eq_mk_iff _ _ _ _).1 (((B.underAdjoinEvenVariables hd
    z).homologyMap_mk x (gradeCycles.ofMem _ _ _
      (adjoinEvenVariablesHom_mem_grade d hd r B z (gradeCycles.coe_mem x))
      ((differential_adjoinEvenVariablesHom d hd r B z _).trans
        ((congrArg _ (gradeCycles.differential_coe x)).trans (map_zero _)))) rfl).symm.trans hx)
  exact ⟨_, ⟨gradeCycles.coe_mem x, gradeCycles.differential_coe x⟩, mem_boundaries_iff.2 ⟨-w,
    neg_mem hw, (map_neg _ _).trans ((congrArg _ hdw).trans (neg_sub _ _))⟩⟩

/-- If the classes $w_1, \dots, w_r$ of the cycles $z_1, \dots, z_r$ of odd degree $d$ form a
regular sequence on $H(A)$, generate $H_{d+n}(A)$ over $H_n(A)$ for every $n$, and $H_m(A) = 0$ for
$0 < m < d$, then every cycle of positive degree of
$A\langle x_1, \dots, x_r \mid \partial x_i = z_i\rangle$ is a boundary, since
$H(A\langle X\rangle) = H(A)/(w_1, \dots, w_r)H(A)$ ([Avr98, Proposition 6.1.7]). -/
theorem cycles_adjoinEvenVariables_le_boundaries
    (h : IsRegularCycleSequence B.grade B.differential d fun i ↦ (z i : B.carrier))
    (hgen : IsHomologyGeneratedFrom B.grade B.differential d fun i ↦ (z i : B.carrier))
    (hlow : ∀ m : ℕ, 0 < m → m < d → B.cycles m ≤ B.boundaries m) (m : ℕ) (hm : 0 < m) :
    (adjoinEvenVariables d hd r B z).cycles m ≤ (adjoinEvenVariables d hd r B z).boundaries m := by
  intro y hy
  have hb := (isRegularSequence_ofFn hd z h).quotientHomologyMap_bijective m
  have hs : {y | y ∈ List.ofFn fun i ↦ B.toHomogeneousCycle (z i)} =
      (fun i ↦ B.toHomogeneousCycle (z i)) '' (Finset.univ : Finset (Fin r)) := by
    ext
    simp
  have htop : classIdeal {y | y ∈ List.ofFn fun i ↦ B.toHomogeneousCycle (z i)} m = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [hs]
    rcases lt_or_ge m d with hmd | hmd
    · obtain ⟨c, hc, hdc⟩ := mem_boundaries_iff.1 (hlow m hm hmd
        ⟨gradeCycles.coe_mem x, gradeCycles.differential_coe x⟩)
      rw [(gradeHomology_mk_eq_zero_iff B.grade B.differential x).2 ⟨c, hc, hdc⟩]
      exact zero_mem _
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hmd
      obtain ⟨a, c, ha, hda, hc, hac⟩ := hgen n _ (gradeCycles.coe_mem x)
        (gradeCycles.differential_coe x)
      exact (mk_mem_classIdeal_image_iff z _ x).2 ⟨a, c, ha, hda, hc, hac⟩
  have : Subsingleton (B.homology m ⧸
      classIdeal {y | y ∈ List.ofFn fun i ↦ B.toHomogeneousCycle (z i)} m) :=
    Submodule.Quotient.subsingleton_iff.2 htop
  have hC := hb.2.subsingleton
  rw [adjoinCycles_ofFn hd] at hC
  exact mem_boundaries_iff.2 ((gradeHomology_mk_eq_zero_iff _ _
    (gradeCycles.ofMem _ _ y hy.1 hy.2)).1 (hC.elim _ _))

end DividedPowers.TateResolution.StrictCommDGAlgebra
