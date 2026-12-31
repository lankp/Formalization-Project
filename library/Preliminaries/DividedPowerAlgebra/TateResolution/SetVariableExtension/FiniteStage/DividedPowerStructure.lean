/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/FiniteStage/
DividedPowerStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DirectedColimit

/-!
# Divided powers and finitely many variables

The stage of a finite set of divided power variables is stable under divided powers. Compatible
divided powers on a directed system of strictly graded-commutative algebras extend uniquely to the
colimit.

## Main results

* `DividedPowers.TateResolution.finiteVariableStage_dpow_mem`: the stages are stable under divided
  powers.
* `DividedPowers.TateResolution.ringHom_dpow_of_finiteVariableStage`: a homomorphism that is
  compatible with the divided powers of the generators is compatible with all.
* `DividedPowers.TateResolution.existsUnique_dividedPowerStructure_of_finiteStages`: the divided
  powers of a directed colimit.
* `DividedPowers.TateResolution.positiveEven_homogeneous_eq_zero_or_grade`: a nonzero homogeneous
  element of the positive even part has positive even degree.

## Implementation notes

The colimit is given by its properties: homogeneous elements lift to a stage, and elements with
the same image agree at a later stage.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

private theorem exists_lift_iSup_grade
    {R : Type u} [CommRing R] {I : Type w} [LE I] [IsDirectedOrder I] [Nonempty I]
    (B : I → Type v) [stageRing : ∀ S, Ring (B S)]
    [stageAlgebra : ∀ S, Algebra R (B S)]
    (Bᵢ : (S : I) → ℕ → Submodule R (B S))
    {C : Type z} [Ring C] [Algebra R C]
    (Cᵢ : ℕ → Submodule R C) (e : ℕ → ℕ)
    (transition : ∀ {S T : I}, S ≤ T → B S →ₐ[R] B T)
    (ι : (S : I) → B S →ₐ[R] C)
    (hι : ∀ {S T : I} (h : S ≤ T) (x : B S),
      ι T (transition h x) = ι S x)
    (htransition_grade : ∀ {S T : I} (h : S ≤ T)
      (m : ℕ) (x : B S), x ∈ Bᵢ S m → transition h x ∈ Bᵢ T m)
    (hgrade_lift : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m →
      ∃ (S : I) (y : B S), y ∈ Bᵢ S m ∧ ι S y = x)
    {x : C} (hx : x ∈ ⨆ d, Cᵢ (e d)) :
    ∃ (S : I) (y : B S), y ∈ (⨆ d, Bᵢ S (e d)) ∧ ι S y = x := by
  refine Submodule.iSup_induction (p := fun d : ℕ ↦ Cᵢ (e d))
    (motive := fun x ↦ ∃ (S : I) (y : B S),
      y ∈ (⨆ d, Bᵢ S (e d)) ∧ ι S y = x) hx ?_ ?_ ?_
  · intro d x hx
    obtain ⟨S, y, hy, hxy⟩ := hgrade_lift (e d) x hx
    exact ⟨S, y, Submodule.mem_iSup_of_mem d hy, hxy⟩
  · obtain ⟨S₀⟩ := (inferInstance : Nonempty I)
    exact ⟨S₀, 0, Submodule.zero_mem _, map_zero _⟩
  · intro x y ihx ihy
    obtain ⟨S, xS, hxS, hix⟩ := ihx
    obtain ⟨T, yT, hyT, hiy⟩ := ihy
    obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
    refine ⟨U, transition hSU xS + transition hTU yT, Submodule.add_mem _
      (map_mem_iSup_grade (Bᵢ S) (Bᵢ U) e _ (htransition_grade hSU) hxS)
      (map_mem_iSup_grade (Bᵢ T) (Bᵢ U) e _ (htransition_grade hTU) hyT), ?_⟩
    rw [map_add, hι hSU, hι hTU, hix, hiy]

/-- In a directed colimit of graded algebras an element of the positive even part comes from the
positive even part of a stage. -/
theorem exists_lift_positiveEvenPart
    {R : Type u} [CommRing R] {I : Type w} [LE I] [IsDirectedOrder I] [Nonempty I]
    (B : I → Type v) [stageRing : ∀ S, Ring (B S)]
    [stageAlgebra : ∀ S, Algebra R (B S)]
    (Bᵢ : (S : I) → ℕ → Submodule R (B S))
    {C : Type z} [Ring C] [Algebra R C]
    (Cᵢ : ℕ → Submodule R C)
    (transition : ∀ {S T : I}, S ≤ T → B S →ₐ[R] B T)
    (ι : (S : I) → B S →ₐ[R] C)
    (hι : ∀ {S T : I} (h : S ≤ T) (x : B S),
      ι T (transition h x) = ι S x)
    (htransition_grade : ∀ {S T : I} (h : S ≤ T)
      (m : ℕ) (x : B S), x ∈ Bᵢ S m → transition h x ∈ Bᵢ T m)
    (hgrade_lift : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m →
      ∃ (S : I) (y : B S), y ∈ Bᵢ S m ∧ ι S y = x)
    {x : C} (hx : x ∈ positiveEvenPart Cᵢ) :
    ∃ (S : I) (y : B S),
      y ∈ positiveEvenPart (Bᵢ S) ∧ ι S y = x :=
  exists_lift_iSup_grade B Bᵢ Cᵢ (fun d ↦ 2 * (d + 1)) transition ι hι htransition_grade
    hgrade_lift hx

/-- A homogeneous element of the positive even part is zero or has positive even degree. -/
theorem positiveEven_homogeneous_eq_zero_or_grade
    {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    {x : A} {d : ℕ} (hx : x ∈ Aᵢ d) (hpos : x ∈ positiveEvenPart Aᵢ) :
    x = 0 ∨ ∃ k : ℕ, d = 2 * (k + 1) := by
  by_cases hd : ∃ k : ℕ, d = 2 * (k + 1)
  · exact Or.inr hd
  · exact Or.inl ((gradedPart_of_mem_same Aᵢ hx).symm.trans
      (gradedPart_eq_zero_of_mem_positiveEvenPart Aᵢ hpos hd))

section Stages

variable {R : Type u} [CommRing R] {I : Type w} [LE I] [IsDirectedOrder I] [Nonempty I]
  {B : I → Type v} [∀ S, Ring (B S)] [∀ S, Algebra R (B S)]
  {Bᵢ : (S : I) → ℕ → Submodule R (B S)} [∀ S, GradedAlgebra (Bᵢ S)]
  [∀ S, IsStrictlyGradedComm (Bᵢ S)] {γ : (S : I) → DividedPowerStructure (Bᵢ S)}
  {C : Type z} [Ring C] [Algebra R C]
  {Cᵢ : ℕ → Submodule R C}
  {transition : ∀ {S T : I}, S ≤ T → B S →ₐ[R] B T} {ι : (S : I) → B S →ₐ[R] C}
  (hι : ∀ {S T : I} (h : S ≤ T) (x : B S), ι T (transition h x) = ι S x)
  (hgrade : ∀ (S : I) (m : ℕ) (x : B S), x ∈ Bᵢ S m → ι S x ∈ Cᵢ m)
  (hgrade_lift : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m → ∃ (S : I) (y : B S), y ∈ Bᵢ S m ∧ ι S y = x)
  (heq : ∀ (S T : I) (x : B S) (y : B T), ι S x = ι T y →
    ∃ U : I, ∃ (hS : S ≤ U) (hT : T ≤ U), transition hS x = transition hT y)
  (htransition_grade : ∀ {S T : I} (h : S ≤ T) (m : ℕ) (x : B S),
    x ∈ Bᵢ S m → transition h x ∈ Bᵢ T m)
  (htransition_dpow : ∀ {S T : I} (h : S ≤ T) (n : ℕ) (x : B S), x ∈ positiveEvenPart (Bᵢ S) →
    transition h ((γ S).dpow n x) = (γ T).dpow n (transition h x))
  {dp : ℕ → C → C}
  (hdp : ∀ (n : ℕ) (S : I) (y : B S), y ∈ positiveEvenPart (Bᵢ S) →
    dp n (ι S y) = ι S ((γ S).dpow n y))

omit [∀ S, GradedAlgebra (Bᵢ S)] [∀ S, IsStrictlyGradedComm (Bᵢ S)] in
include hι hgrade_lift htransition_grade in
private theorem exists_lift₂ (e f : ℕ → ℕ) {x y : C} (hx : x ∈ ⨆ d, Cᵢ (e d))
    (hy : y ∈ ⨆ d, Cᵢ (f d)) :
    ∃ (S : I) (x' y' : B S), x' ∈ ⨆ d, Bᵢ S (e d) ∧ y' ∈ ⨆ d, Bᵢ S (f d) ∧
      ι S x' = x ∧ ι S y' = y := by
  obtain ⟨S, x', hx', rfl⟩ := exists_lift_iSup_grade B Bᵢ Cᵢ e transition ι hι
    htransition_grade hgrade_lift hx
  obtain ⟨T, y', hy', rfl⟩ := exists_lift_iSup_grade B Bᵢ Cᵢ f transition ι hι
    htransition_grade hgrade_lift hy
  obtain ⟨U, hSU, hTU⟩ := exists_ge_ge S T
  exact ⟨U, transition hSU x', transition hTU y',
    map_mem_iSup_grade (Bᵢ S) (Bᵢ U) e _ (htransition_grade hSU) hx',
    map_mem_iSup_grade (Bᵢ T) (Bᵢ U) f _ (htransition_grade hTU) hy', hι hSU x', hι hTU y'⟩

omit [IsDirectedOrder I] [Nonempty I] in
include hι heq htransition_dpow in
private theorem map_dpow_eq (n : ℕ) {S T : I} {x : B S} {y : B T}
    (hx : x ∈ positiveEvenPart (Bᵢ S)) (hy : y ∈ positiveEvenPart (Bᵢ T))
    (hxy : ι S x = ι T y) : ι S ((γ S).dpow n x) = ι T ((γ T).dpow n y) := by
  obtain ⟨U, hSU, hTU, he⟩ := heq S T x y hxy
  rw [← hι hSU, ← hι hTU, htransition_dpow hSU n x hx, htransition_dpow hTU n y hy, he]

include hι hgrade_lift htransition_grade hdp in
private theorem dp_mul_even {n : ℕ} {x y : C} (hn : n ≠ 0) (hx : x ∈ evenPart Cᵢ)
    (hy : y ∈ positiveEvenPart Cᵢ) : dp n (x * y) = x ^ n * dp n y := by
  obtain ⟨S, x, y, hx', hy', rfl, rfl⟩ := exists_lift₂ hι hgrade_lift htransition_grade
    (fun d ↦ 2 * d) (fun d ↦ 2 * (d + 1)) hx hy
  rw [← map_mul, hdp n S _ (evenPart_mul_positiveEvenPart _ hx' hy'), hdp n S y hy',
    (γ S).dpow_mul_even hn hx' hy', map_mul, map_pow]

include hι hgrade_lift htransition_grade hdp in
private theorem dp_mul_odd {n d e : ℕ} {x y : C} (hn : 1 < n) (hx : x ∈ Cᵢ (2 * d + 1))
    (hy : y ∈ Cᵢ (2 * e + 1)) : dp n (x * y) = 0 := by
  obtain ⟨S, x, y, hx', hy', rfl, rfl⟩ := exists_lift₂ hι hgrade_lift htransition_grade
    (fun _ ↦ 2 * d + 1) (fun _ ↦ 2 * e + 1) (Submodule.mem_iSup_of_mem 0 hx)
    (Submodule.mem_iSup_of_mem 0 hy)
  rw [iSup_const] at hx' hy'
  rw [← map_mul, hdp n S _ (oddPart_mul_oddPart_mem _ (Submodule.mem_iSup_of_mem d hx')
    (Submodule.mem_iSup_of_mem e hy')), (γ S).dpow_mul_odd hn hx' hy', map_zero]

include hι hgrade_lift htransition_grade hdp in
private theorem dp_add {n : ℕ} {x y : C} (hx : x ∈ positiveEvenPart Cᵢ)
    (hy : y ∈ positiveEvenPart Cᵢ) :
    dp n (x + y) = ∑ ij ∈ Finset.antidiagonal n, dp ij.1 x * dp ij.2 y := by
  obtain ⟨S, x, y, hx', hy', rfl, rfl⟩ := exists_lift₂ hι hgrade_lift htransition_grade
    (fun d ↦ 2 * (d + 1)) (fun d ↦ 2 * (d + 1)) hx hy
  simp only [← map_add, hdp n S _ (Submodule.add_mem _ hx' hy'), (γ S).dpow_add hx' hy', map_sum,
    map_mul, hdp _ S x hx', hdp _ S y hy']

variable [GradedAlgebra Cᵢ]

omit [LE I] [IsDirectedOrder I] in
include hgrade hgrade_lift hdp in
private theorem dp_mem_grade {n d : ℕ} {x : C} (hn : n ≠ 0) (hx : x ∈ positiveEvenPart Cᵢ)
    (hxd : x ∈ Cᵢ (2 * d)) : dp n x ∈ Cᵢ (2 * n * d) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨S⟩ := ‹Nonempty I›
    have h := hdp n S 0 (Submodule.zero_mem _)
    rw [dpow_zero_eq_zero (γ S) hn, map_zero] at h
    rw [positiveEvenPart_inter_grade_zero_eq_zero Cᵢ x hx hxd, h]
    exact Submodule.zero_mem _
  · obtain ⟨S, y, hy, rfl⟩ := hgrade_lift (2 * d) x hxd
    have hy' := mem_positiveEvenPart_of_mem_grade (Bᵢ S) hd hy
    rw [hdp n S y hy']
    exact hgrade S _ _ ((γ S).dpow_mem_grade hn hy' hy)

variable [IsStrictlyGradedComm Cᵢ]

private def dividedPowerStructureOfStages
    (hdp_null : ∀ (n : ℕ) (x : C), x ∉ positiveEvenPart Cᵢ → dp n x = 0) :
    DividedPowerStructure Cᵢ :=
  have hlift {x : C} (hx : x ∈ positiveEvenPart Cᵢ) := exists_lift_positiveEvenPart B Bᵢ Cᵢ
    transition ι hι htransition_grade hgrade_lift hx
  { dpow := dp
    dpow_null := fun {n x} hx ↦ hdp_null n x hx
    dpow_zero := fun hx ↦ by
      obtain ⟨S, y, hy, rfl⟩ := hlift hx
      rw [hdp 0 S y hy, (γ S).dpow_zero hy, map_one]
    dpow_one := fun hx ↦ by
      obtain ⟨S, y, hy, rfl⟩ := hlift hx
      rw [hdp 1 S y hy, (γ S).dpow_one hy]
    dpow_mem := fun {n _} hn hx ↦ by
      obtain ⟨S, y, hy, rfl⟩ := hlift hx
      rw [hdp n S y hy]
      exact ringHom_mem_positiveEvenPart (Bᵢ S) Cᵢ (ι S) (hgrade S) ((γ S).dpow_mem hn hy)
    dpow_mem_grade := dp_mem_grade hgrade hgrade_lift hdp
    dpow_mul := fun hx ↦ by
      obtain ⟨S, y, hy, rfl⟩ := hlift hx
      rw [hdp _ S y hy, hdp _ S y hy, hdp _ S y hy, ← map_mul, (γ S).dpow_mul hy, map_mul,
        map_natCast]
    dpow_mul_even := dp_mul_even hι hgrade_lift htransition_grade hdp
    dpow_mul_odd := dp_mul_odd hι hgrade_lift htransition_grade hdp
    dpow_add := dp_add hι hgrade_lift htransition_grade hdp
    dpow_dpow := fun hm hn hx ↦ by
      obtain ⟨S, y, hy, rfl⟩ := hlift hx
      rw [hdp _ S y hy, hdp _ S _ ((γ S).dpow_mem hm hy), hdp _ S y hy,
        (γ S).dpow_dpow hm hn hy, map_mul, map_natCast] }

end Stages

/-- Let $C$ be the directed colimit of strictly graded-commutative algebras with compatible
divided powers. Then $C$ has unique divided powers that all maps from the stages preserve.
[Stacks, Tag 0F4I] has the finite subsets of a set as the index order. -/
@[stacks 0F4I "finite-stage extension"]
theorem existsUnique_dividedPowerStructure_of_finiteStages
    {R : Type u} [CommRing R] {I : Type w} [LE I] [IsDirectedOrder I] [Nonempty I]
    (B : I → Type v)
    [stageRing : ∀ S, Ring (B S)]
    [stageAlgebra : ∀ S, Algebra R (B S)]
    (Bᵢ : (S : I) → ℕ → Submodule R (B S))
    [stageGraded : ∀ S, GradedAlgebra (Bᵢ S)]
    [stageComm : ∀ S, IsStrictlyGradedComm (Bᵢ S)]
    (γ : (S : I) → DividedPowerStructure (Bᵢ S))
    {C : Type z} [Ring C] [Algebra R C]
    (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
    (transition : ∀ {S T : I}, S ≤ T → B S →ₐ[R] B T)
    (ι : (S : I) → B S →ₐ[R] C)
    (hι : ∀ {S T : I} (h : S ≤ T) (x : B S),
      ι T (transition h x) = ι S x)
    (hgrade : ∀ (S : I) (m : ℕ) (x : B S),
      x ∈ Bᵢ S m → ι S x ∈ Cᵢ m)
    (hgrade_lift : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m →
      ∃ (S : I) (y : B S), y ∈ Bᵢ S m ∧ ι S y = x)
    (heq : ∀ (S T : I) (x : B S) (y : B T),
      ι S x = ι T y →
      ∃ U : I, ∃ (hS : S ≤ U) (hT : T ≤ U),
        transition hS x = transition hT y)
    (htransition_grade : ∀ {S T : I} (h : S ≤ T)
      (m : ℕ) (x : B S), x ∈ Bᵢ S m → transition h x ∈ Bᵢ T m)
    (htransition_dpow : ∀ {S T : I} (h : S ≤ T)
      (n : ℕ) (x : B S), x ∈ positiveEvenPart (Bᵢ S) →
        transition h ((γ S).dpow n x) = (γ T).dpow n (transition h x)) :
    ∃! δ : DividedPowerStructure Cᵢ,
      ∀ (S : I) (n : ℕ) (x : B S),
        x ∈ positiveEvenPart (Bᵢ S) →
          δ.dpow n (ι S x) = ι S ((γ S).dpow n x) := by
  have hlift {x : C} (hx : x ∈ positiveEvenPart Cᵢ) := exists_lift_positiveEvenPart B Bᵢ Cᵢ
    transition ι hι htransition_grade hgrade_lift hx
  have hex (n : ℕ) (x : C) : ∃ z : C, (x ∉ positiveEvenPart Cᵢ → z = 0) ∧
      ∀ (S : I) (y : B S), y ∈ positiveEvenPart (Bᵢ S) → ι S y = x →
        z = ι S ((γ S).dpow n y) := by
    by_cases hx : x ∈ positiveEvenPart Cᵢ
    · obtain ⟨S, y, hy, hyx⟩ := hlift hx
      exact ⟨ι S ((γ S).dpow n y), fun h ↦ absurd hx h, fun T z hz hzx ↦
        map_dpow_eq hι heq htransition_dpow n hy hz (hyx.trans hzx.symm)⟩
    · exact ⟨0, fun _ ↦ rfl, fun S y hy hyx ↦ absurd
        (hyx ▸ ringHom_mem_positiveEvenPart (Bᵢ S) Cᵢ (ι S) (hgrade S) hy) hx⟩
  choose dp hdp_null hdp using hex
  refine ⟨dividedPowerStructureOfStages hι hgrade hgrade_lift htransition_grade
    (fun n S y hy ↦ hdp n _ S y hy rfl) hdp_null, fun S n x hx ↦ hdp n _ S x hx rfl,
    fun ε hε ↦ DividedPowerStructure.ext (funext₂ fun n x ↦ ?_)⟩
  by_cases hx : x ∈ positiveEvenPart Cᵢ
  · obtain ⟨S, y, hy, rfl⟩ := hlift hx
    exact (hε S n y hy).trans (hdp n _ S y hy rfl).symm
  · exact (ε.dpow_null hx).trans (hdp_null n x hx).symm

section DpowClosed

variable {R : Type u} {A : Type v} {D : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring D] [Algebra R D] {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ]

private theorem gradedPart_neg (x : A) (m : ℕ) : gradedPart Aᵢ (-x) m = -gradedPart Aᵢ x m := by
  rw [gradedPart, DirectSum.decompose_neg]
  exact Submodule.coe_neg (Aᵢ m) _

private theorem gradedPart_mul (x y : A) (m : ℕ) :
    gradedPart Aᵢ (x * y) m =
      ∑ ij ∈ Finset.antidiagonal m, gradedPart Aᵢ x ij.1 * gradedPart Aᵢ y ij.2 := by
  classical
  simp only [gradedPart]
  rw [DirectSum.decompose_mul, DirectSum.coe_mul_apply_eq_sum_antidiagonal]

private theorem gradedPart_map {C : Type z} [Ring C] [Algebra R C]
    {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] (ι : A →ₐ[R] C)
    (hgrade : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → ι a ∈ Cᵢ m) (a : A) (m : ℕ) :
    gradedPart Cᵢ (ι a) m = ι (gradedPart Aᵢ a m) :=
  let φ : Aᵢ →+*ᵍ Cᵢ := { ι.toRingHom with map_mem := fun hx ↦ hgrade _ _ hx }
  (GradedRingHom.map_directSumDecompose (𝒜 := Aᵢ) (ℬ := Cᵢ) φ).symm

private theorem gradedPart_mem_positiveEvenPart {x : A} (hx : x ∈ positiveEvenPart Aᵢ) (m : ℕ) :
    gradedPart Aᵢ x m ∈ positiveEvenPart Aᵢ := by
  by_cases h : ∃ k : ℕ, m = 2 * (k + 1)
  · obtain ⟨k, rfl⟩ := h
    exact Submodule.mem_iSup_of_mem k (gradedPart_mem Aᵢ x _)
  · rw [gradedPart_eq_zero_of_mem_positiveEvenPart Aᵢ hx h]
    exact Submodule.zero_mem _

omit [GradedAlgebra Aᵢ] in
private theorem homogeneous_mul_cases {i j k : ℕ} {x y : A} (hx : x ∈ Aᵢ i) (hy : y ∈ Aᵢ j)
    (hij : i + j = 2 * (k + 1)) :
    (∃ d e : ℕ, x ∈ Aᵢ (2 * d + 1) ∧ y ∈ Aᵢ (2 * e + 1)) ∨
      (x ∈ evenPart Aᵢ ∧ y ∈ positiveEvenPart Aᵢ) ∨
      (y ∈ evenPart Aᵢ ∧ x ∈ positiveEvenPart Aᵢ) := by
  rcases Nat.even_or_odd' i with ⟨a, rfl | rfl⟩
  · obtain ⟨b, rfl⟩ : ∃ b, j = 2 * b := ⟨k + 1 - a, by lia⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Or.inr (Or.inr ⟨Submodule.mem_iSup_of_mem 0 hy,
        mem_positiveEvenPart_of_mem_grade Aᵢ (by lia) hx⟩)
    · exact Or.inr (Or.inl ⟨Submodule.mem_iSup_of_mem a hx,
        mem_positiveEvenPart_of_mem_grade Aᵢ hb hy⟩)
  · obtain ⟨b, rfl⟩ : ∃ b, j = 2 * b + 1 := ⟨k - a, by lia⟩
    exact Or.inl ⟨a, b, hx, hy⟩

variable [IsStrictlyGradedComm Aᵢ] {Dᵢ : ℕ → Submodule R D} [GradedAlgebra Dᵢ]
  [IsStrictlyGradedComm Dᵢ] (δ : DividedPowerStructure Aᵢ) (ε : DividedPowerStructure Dᵢ)
  (f : A →+* D) (Q : Subring (A × D))

/- For $D = A$ and $Q = S \times A$ the condition says that $S$ contains the divided powers of $x$;
for the graph $Q$ of $f$ it says that $f$ commutes with the divided powers of $x$. -/
private def IsDpowClosed (x : A) : Prop :=
  (x, f x) ∈ Q ∧ (x ∈ positiveEvenPart Aᵢ → ∀ n, (δ.dpow n x, ε.dpow n (f x)) ∈ Q)

private theorem dpow_zero_mem_subring (n : ℕ) : (δ.dpow n 0, ε.dpow n (f 0)) ∈ Q := by
  rw [map_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [δ.dpow_zero (Submodule.zero_mem _), ε.dpow_zero (Submodule.zero_mem _)]
    exact Q.one_mem
  · rw [dpow_zero_eq_zero δ hn, dpow_zero_eq_zero ε hn]
    exact Q.zero_mem

variable {δ ε f Q}

private theorem isDpowClosed_zero : IsDpowClosed δ ε f Q 0 :=
  ⟨by rw [map_zero]; exact Q.zero_mem, fun _ ↦ dpow_zero_mem_subring δ ε f Q⟩

private theorem isDpowClosed_of_mem_grade_zero {x : A} (hx : x ∈ Aᵢ 0) (hxQ : (x, f x) ∈ Q) :
    IsDpowClosed δ ε f Q x :=
  ⟨hxQ, fun hpos n ↦ by
    rw [positiveEvenPart_inter_grade_zero_eq_zero Aᵢ x hpos hx]
    exact dpow_zero_mem_subring δ ε f Q n⟩

private theorem isDpowClosed_one : IsDpowClosed δ ε f Q 1 :=
  isDpowClosed_of_mem_grade_zero (SetLike.one_mem_graded Aᵢ) (by rw [map_one]; exact Q.one_mem)

private theorem isDpowClosed_dpow {x : A} {k : ℕ}
    (hx : x ∈ positiveEvenPart Aᵢ → ∀ n, (δ.dpow n x, ε.dpow n (f x)) ∈ Q)
    (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m)
    (hfx : x ∈ positiveEvenPart Aᵢ → ∀ n, ε.dpow n (f x) = f (δ.dpow n x)) :
    IsDpowClosed δ ε f Q (δ.dpow k x) := by
  by_cases hpos : x ∈ positiveEvenPart Aᵢ
  · rcases eq_or_ne k 0 with rfl | hk
    · rw [δ.dpow_zero hpos]
      exact isDpowClosed_one
    · refine ⟨by rw [← hfx hpos]; exact hx hpos k, fun _ n ↦ ?_⟩
      rw [← hfx hpos, δ.dpow_dpow_eq_uniformBell_mul hk hpos, ε.dpow_dpow_eq_uniformBell_mul hk
        (ringHom_mem_positiveEvenPart Aᵢ Dᵢ f hf hpos)]
      exact Q.mul_mem (natCast_mem Q _) (hx hpos _)
  · rw [δ.dpow_null hpos]
    exact isDpowClosed_zero

private theorem isDpowClosed_mul (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) {i j : ℕ}
    {x y : A} (hx : x ∈ Aᵢ i) (hy : y ∈ Aᵢ j) (hx' : IsDpowClosed δ ε f Q x)
    (hy' : IsDpowClosed δ ε f Q y) : IsDpowClosed δ ε f Q (x * y) := by
  have heven {x : A} (hx : x ∈ evenPart Aᵢ) : f x ∈ evenPart Dᵢ :=
    map_mem_iSup_grade Aᵢ Dᵢ (fun d ↦ 2 * d) f hf hx
  have hpos {x : A} (hx : x ∈ positiveEvenPart Aᵢ) := ringHom_mem_positiveEvenPart Aᵢ Dᵢ f hf hx
  refine ⟨by rw [map_mul]; exact Q.mul_mem hx'.1 hy'.1, fun hxy n ↦ ?_⟩
  rcases positiveEven_homogeneous_eq_zero_or_grade Aᵢ (SetLike.mul_mem_graded hx hy) hxy with
    hz | ⟨k, hk⟩
  · rw [hz]
    exact dpow_zero_mem_subring δ ε f Q n
  rcases eq_or_ne n 0 with rfl | hn
  · rw [δ.dpow_zero hxy, ε.dpow_zero (hpos hxy)]
    exact Q.one_mem
  rcases homogeneous_mul_cases hx hy hk with ⟨d, e, hxd, hye⟩ | ⟨hxe, hyp⟩ | ⟨hye, hxp⟩
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [δ.dpow_one hxy, ε.dpow_one (hpos hxy), map_mul]
      exact Q.mul_mem hx'.1 hy'.1
    · rw [δ.dpow_mul_odd (by lia) hxd hye, map_mul,
        ε.dpow_mul_odd (by lia) (hf _ _ hxd) (hf _ _ hye)]
      exact Q.zero_mem
  · rw [δ.dpow_mul_even hn hxe hyp, map_mul, ε.dpow_mul_even hn (heven hxe) (hpos hyp)]
    exact Q.mul_mem (Q.pow_mem hx'.1 n) (hy'.2 hyp n)
  · rw [← evenPart_mul_comm Aᵢ hye, δ.dpow_mul_even hn hye hxp, map_mul,
      ε.dpow_mul_even hn (heven hye) (hpos hxp)]
    exact Q.mul_mem (Q.pow_mem hy'.1 n) (hx'.2 hxp n)

private theorem dpow_add_mem (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) {x y : A}
    (hx : x ∈ positiveEvenPart Aᵢ) (hy : y ∈ positiveEvenPart Aᵢ)
    (hx' : ∀ n, (δ.dpow n x, ε.dpow n (f x)) ∈ Q) (hy' : ∀ n, (δ.dpow n y, ε.dpow n (f y)) ∈ Q)
    (n : ℕ) : (δ.dpow n (x + y), ε.dpow n (f (x + y))) ∈ Q := by
  rw [δ.dpow_add hx hy, map_add, ε.dpow_add (ringHom_mem_positiveEvenPart Aᵢ Dᵢ f hf hx)
    (ringHom_mem_positiveEvenPart Aᵢ Dᵢ f hf hy)]
  convert Q.sum_mem (t := Finset.antidiagonal n) fun ij _ ↦ Q.mul_mem (hx' ij.1) (hy' ij.2)
    using 1
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

private theorem isDpowClosed_add (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) {i : ℕ}
    {x y : A} (hx : x ∈ Aᵢ i) (hy : y ∈ Aᵢ i) (hx' : IsDpowClosed δ ε f Q x)
    (hy' : IsDpowClosed δ ε f Q y) : IsDpowClosed δ ε f Q (x + y) := by
  refine ⟨by rw [map_add]; exact Q.add_mem hx'.1 hy'.1, fun hpos n ↦ ?_⟩
  rcases positiveEven_homogeneous_eq_zero_or_grade Aᵢ (Submodule.add_mem _ hx hy) hpos with
    hz | ⟨k, rfl⟩
  · rw [hz]
    exact dpow_zero_mem_subring δ ε f Q n
  · exact dpow_add_mem hf (Submodule.mem_iSup_of_mem k hx) (Submodule.mem_iSup_of_mem k hy)
      (hx'.2 (Submodule.mem_iSup_of_mem k hx)) (hy'.2 (Submodule.mem_iSup_of_mem k hy)) n

private theorem isDpowClosed_sum (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m)
    {J : Type*} {i : ℕ} (s : Finset J) (g : J → A) (hg : ∀ j ∈ s, g j ∈ Aᵢ i)
    (hg' : ∀ j ∈ s, IsDpowClosed δ ε f Q (g j)) : IsDpowClosed δ ε f Q (∑ j ∈ s, g j) :=
  (Finset.sum_induction g (fun x ↦ x ∈ Aᵢ i ∧ IsDpowClosed δ ε f Q x)
    (fun _ _ hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, isDpowClosed_add hf hx.1 hy.1 hx.2 hy.2⟩)
    ⟨Submodule.zero_mem _, isDpowClosed_zero⟩ fun j hj ↦ ⟨hg j hj, hg' j hj⟩).2

private theorem isDpowClosed_gradedPart {d : ℕ} {x : A} (hx : x ∈ Aᵢ d)
    (hx' : IsDpowClosed δ ε f Q x) (m : ℕ) : IsDpowClosed δ ε f Q (gradedPart Aᵢ x m) := by
  rcases eq_or_ne d m with rfl | h
  · rwa [gradedPart_of_mem_same Aᵢ hx]
  · rw [gradedPart_of_mem_ne Aᵢ hx h]
    exact isDpowClosed_zero

variable (δ ε f Q) in
private def dpowClosedSubring (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) : Subring A where
  carrier := {x | ∀ m, IsDpowClosed δ ε f Q (gradedPart Aᵢ x m)}
  zero_mem' m := by simpa using isDpowClosed_zero
  one_mem' := isDpowClosed_gradedPart (SetLike.one_mem_graded Aᵢ) isDpowClosed_one
  add_mem' {x y} hx hy m := by
    rw [gradedPart_add]
    exact isDpowClosed_add hf (gradedPart_mem Aᵢ x m) (gradedPart_mem Aᵢ y m) (hx m) (hy m)
  neg_mem' {x} hx m := by
    have hneg : (-1 : A) ∈ Aᵢ 0 := (Aᵢ 0).neg_mem (SetLike.one_mem_graded Aᵢ)
    have h : IsDpowClosed δ ε f Q (-1) := isDpowClosed_of_mem_grade_zero hneg (by
      rw [map_neg, map_one]
      exact Q.neg_mem Q.one_mem)
    simpa [gradedPart_neg] using isDpowClosed_mul hf hneg (gradedPart_mem Aᵢ x m) h (hx m)
  mul_mem' {x y} hx hy m := by
    rw [gradedPart_mul]
    refine isDpowClosed_sum hf (i := m) _ _ (fun ij hij ↦ ?_) fun ij _ ↦
      isDpowClosed_mul hf (gradedPart_mem Aᵢ x _) (gradedPart_mem Aᵢ y _) (hx _) (hy _)
    exact Finset.mem_antidiagonal.mp hij ▸
      SetLike.mul_mem_graded (gradedPart_mem Aᵢ x _) (gradedPart_mem Aᵢ y _)

private theorem dpow_mem_of_mem_dpowClosedSubring
    (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m) {x : A}
    (hx : x ∈ dpowClosedSubring δ ε f Q hf) (hpos : x ∈ positiveEvenPart Aᵢ) (n : ℕ) :
    (δ.dpow n x, ε.dpow n (f x)) ∈ Q := by
  classical
  rw [← DirectSum.sum_support_decompose Aᵢ x]
  exact (Finset.sum_induction (gradedPart Aᵢ x)
    (fun x ↦ x ∈ positiveEvenPart Aᵢ ∧ ∀ n, (δ.dpow n x, ε.dpow n (f x)) ∈ Q)
    (fun _ _ hx hy ↦ ⟨Submodule.add_mem _ hx.1 hy.1, dpow_add_mem hf hx.1 hy.1 hx.2 hy.2⟩)
    ⟨Submodule.zero_mem _, dpow_zero_mem_subring δ ε f Q⟩
    fun m _ ↦ ⟨gradedPart_mem_positiveEvenPart hpos m,
      (hx m).2 (gradedPart_mem_positiveEvenPart hpos m)⟩).2 n

private theorem exists_grade_dpow {x : A} {d : ℕ} (hx : x ∈ Aᵢ d) (k : ℕ) :
    ∃ e : ℕ, δ.dpow k x ∈ Aᵢ e := by
  by_cases hpos : x ∈ positiveEvenPart Aᵢ
  · rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨0, (δ.dpow_zero hpos).symm ▸ SetLike.one_mem_graded Aᵢ⟩
    · rcases positiveEven_homogeneous_eq_zero_or_grade Aᵢ hx hpos with rfl | ⟨r, rfl⟩
      · exact ⟨0, (dpow_zero_eq_zero δ hk).symm ▸ Submodule.zero_mem _⟩
      · exact ⟨_, δ.dpow_mem_grade hk hpos hx⟩
  · exact ⟨0, (δ.dpow_null hpos).symm ▸ Submodule.zero_mem _⟩

private theorem dpow_mem_of_mem_finiteVariableStage {P : Type*} [Ring P] [Algebra R P]
    (Pᵢ : ℕ → Submodule R P) [GradedAlgebra Pᵢ] (ι : P →ₐ[R] A) {J : Type w} (T : J → A)
    (S : Finset J) (deg : J → ℕ) (hgrade : ∀ (m : ℕ) (a : P), a ∈ Pᵢ m → ι a ∈ Aᵢ m)
    (hT : ∀ j : J, T j ∈ Aᵢ (deg j)) (hf : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → f a ∈ Dᵢ m)
    (hι : ∀ a, IsDpowClosed δ ε f Q (ι a)) (hT' : ∀ j ∈ S, IsDpowClosed δ ε f Q (T j))
    (hfT : ∀ j, T j ∈ positiveEvenPart Aᵢ → ∀ n, ε.dpow n (f (T j)) = f (δ.dpow n (T j)))
    {x : A} (hx : x ∈ finiteVariableStage δ ι T S) (hpos : x ∈ positiveEvenPart Aᵢ) (n : ℕ) :
    (δ.dpow n x, ε.dpow n (f x)) ∈ Q := by
  refine dpow_mem_of_mem_dpowClosedSubring hf (Subring.closure_le.mpr ?_ hx) hpos n
  rintro _ (⟨a, rfl⟩ | ⟨j, hj, rfl | ⟨k, rfl⟩⟩)
  · intro m
    rw [gradedPart_map ι hgrade]
    exact hι _
  · exact isDpowClosed_gradedPart (hT j) (hT' j hj)
  · obtain ⟨e, he⟩ := exists_grade_dpow (δ := δ) (hT j) k
    exact isDpowClosed_gradedPart he (isDpowClosed_dpow (hT' j hj).2 hf (hfT j))

end DpowClosed

/-- If the coefficients are stable under divided powers and the $T_j$ are homogeneous, then the
stage of $S$ is stable under divided powers. -/
@[stacks 0F4I "finite stages preserve divided powers"]
theorem finiteVariableStage_dpow_mem
    {R : Type u} {A : Type v} {C : Type z} {J : Type w}
    [CommRing R] [Ring A] [Ring C] [Algebra R A] [Algebra R C]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ]
    [IsStrictlyGradedComm Cᵢ] (δ : DividedPowerStructure Cᵢ)
    (ι : A →ₐ[R] C) (T : J → C) (S : Finset J) (deg : J → ℕ)
    (hgrade : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → ι a ∈ Cᵢ m)
    (hT : ∀ j : J, T j ∈ Cᵢ (deg j))
    (hcoeff : ∀ (n : ℕ) (a : A), ι a ∈ positiveEvenPart Cᵢ →
      δ.dpow n (ι a) ∈ Set.range ι)
    (n : ℕ) (x : C)
    (hx : x ∈ finiteVariableStage δ ι T S)
    (hpositive : x ∈ positiveEvenPart Cᵢ) :
    δ.dpow n x ∈ finiteVariableStage δ ι T S := by
  have hvar (j : J) (hj : j ∈ S) (k : ℕ) : δ.dpow k (T j) ∈ finiteVariableStage δ ι T S :=
    Subring.subset_closure (Or.inr ⟨j, hj, Or.inr ⟨k, rfl⟩⟩)
  exact dpow_mem_of_mem_finiteVariableStage (ε := δ) (f := RingHom.id C)
    (Q := (finiteVariableStage δ ι T S).comap (RingHom.fst C C)) Aᵢ ι T S deg hgrade hT
    (fun _ _ ha ↦ ha)
    (fun a ↦ ⟨Subring.subset_closure (Or.inl ⟨a, rfl⟩), fun hpos k ↦
      Subring.subset_closure (Or.inl (hcoeff k _ hpos))⟩)
    (fun j hj ↦ ⟨Subring.subset_closure (Or.inr ⟨j, hj, Or.inl rfl⟩), fun _ ↦ hvar j hj⟩)
    (fun _ _ _ ↦ rfl) hx hpositive n

/-- A degree-preserving homomorphism that is compatible with the divided powers of the coefficients
and of the variables is compatible with the divided powers of the stage. -/
@[stacks 0F4I "divided powers on a finite stage"]
theorem ringHom_dpow_of_finiteVariableStage
    {R : Type u} {P : Type v} {C : Type z} {D : Type*} {J : Type w}
    [CommRing R] [Ring P] [Ring C] [Ring D] [Algebra R P] [Algebra R C] [Algebra R D]
    (Pᵢ : ℕ → Submodule R P) [GradedAlgebra Pᵢ]
    (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
    (Dᵢ : ℕ → Submodule R D) [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
    (δ : DividedPowerStructure Cᵢ) (ε : DividedPowerStructure Dᵢ)
    (ι : P →ₐ[R] C) (T : J → C) (S : Finset J) (deg : J → ℕ)
    (hgrade : ∀ (m : ℕ) (a : P), a ∈ Pᵢ m → ι a ∈ Cᵢ m) (hT : ∀ j : J, T j ∈ Cᵢ (deg j))
    (f : C →+* D) (hf : ∀ (m : ℕ) (x : C), x ∈ Cᵢ m → f x ∈ Dᵢ m)
    (hcoeff : ∀ (n : ℕ) (a : P), ι a ∈ positiveEvenPart Cᵢ →
      ε.dpow n (f (ι a)) = f (δ.dpow n (ι a)))
    (hgen : ∀ (n : ℕ) (j : J), T j ∈ positiveEvenPart Cᵢ →
      ε.dpow n (f (T j)) = f (δ.dpow n (T j)))
    {x : C} (hx : x ∈ finiteVariableStage δ ι T S)
    (hp : x ∈ positiveEvenPart Cᵢ) (n : ℕ) :
    ε.dpow n (f x) = f (δ.dpow n x) :=
  (dpow_mem_of_mem_finiteVariableStage
    (Q := (f.comp (RingHom.fst C D)).eqLocus (RingHom.snd C D)) Pᵢ ι T S deg hgrade hT hf
    (fun a ↦ ⟨rfl, fun hpos k ↦ (hcoeff k a hpos).symm⟩)
    (fun j _ ↦ ⟨rfl, fun hpos k ↦ (hgen k j hpos).symm⟩) (fun j hpos k ↦ hgen k j hpos)
    hx hp n).symm

end DividedPowers.TateResolution
