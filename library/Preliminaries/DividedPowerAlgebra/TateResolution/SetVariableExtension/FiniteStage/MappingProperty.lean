/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedPolynomialMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the mapping property for graded
coefficients; the proof does each step once.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.HomogeneousComponent
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableLift

/-!
# The mapping property of algebras with a set of divided power variables

Let $A$ be a graded algebra with divided powers that is generated over $P$ by variables $T_j$ of
positive degrees, such that each finite set of variables gives an iterated extension by one
variable. A homomorphism from $A$ to a graded algebra with divided powers is given by its
restriction to $P$ and the images of the variables, which can be chosen freely.

## Main definitions

* `DividedPowers.TateResolution.stageAlgebra`: the $R$-algebra structure of a finite stage.
* `DividedPowers.TateResolution.IsOneVariableStage`: a stage with one more variable is the
  extension of the stage by this variable.

## Main results

* `DividedPowers.TateResolution.existsUnique_ringHom_of_isOneVariableStage`: the mapping property.
* `DividedPowers.TateResolution.finiteVariableStage_ringHom_ext`: a ring homomorphism on a finite
  stage is determined by the coefficients, the variables and their divided powers.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public noncomputable section

namespace DividedPowers.TateResolution

universe u v w z

open EvenVariableAlgebra OddVariableExtension

section Stage

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P]
  [Ring A] [Algebra R A] {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ]
  [IsStrictlyGradedComm Aᵢ] {J : Type*}

/-- The coefficients lie in every finite stage. -/
theorem mem_finiteVariableStage_coefficient (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) (S : Finset J) (p : P) :
    ι p ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inl ⟨p, rfl⟩)

/-- The stage of the empty set consists of the coefficients. -/
theorem mem_finiteVariableStage_empty_iff (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A)
    (T : J → A) {x : A} : x ∈ finiteVariableStage γ ι T ∅ ↔ ∃ p : P, ι p = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨p, hp⟩ ↦ hp ▸ mem_finiteVariableStage_coefficient γ ι T ∅ p⟩
  refine (Subring.closure_le.2 ?_ : finiteVariableStage γ ι T ∅ ≤ ι.toRingHom.range) hx
  rintro _ (⟨p, rfl⟩ | ⟨j, hj, -⟩)
  · exact ⟨p, rfl⟩
  · exact absurd hj (Finset.notMem_empty j)

/-- The variables of $S$ lie in the stage of $S$. -/
theorem mem_finiteVariableStage_generator (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) {S : Finset J} {j : J} (hj : j ∈ S) :
    T j ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inr ⟨j, hj, Or.inl rfl⟩)

/-- The divided powers of the variables of $S$ lie in the stage of $S$. -/
theorem mem_finiteVariableStage_dpow_generator (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) {S : Finset J} {j : J} (hj : j ∈ S) (n : ℕ) :
    γ.dpow n (T j) ∈ finiteVariableStage γ ι T S :=
  Subring.subset_closure (Or.inr ⟨j, hj, Or.inr ⟨n, rfl⟩⟩)

/-- The image of $R$ lies in every finite stage. -/
theorem algebraMap_mem_finiteVariableStage (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) (T : J → A) (S : Finset J) (r : R) :
    algebraMap R A r ∈ finiteVariableStage γ ι T S := by
  rw [← ι.commutes r]
  exact mem_finiteVariableStage_coefficient γ ι T S _

/-- The $R$-algebra structure of a finite stage. -/
@[instance_reducible]
def stageAlgebra (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A)
    (S : Finset J) : Algebra R (finiteVariableStage γ ι T S) :=
  RingHom.toAlgebra' ((algebraMap R A).codRestrict (finiteVariableStage γ ι T S)
      (algebraMap_mem_finiteVariableStage γ ι T S))
    fun r x ↦ Subtype.ext (Algebra.commutes r (x : A))

/-- Two ring homomorphisms on a finite stage are equal if they agree on the coefficients, the
variables and their divided powers. -/
theorem finiteVariableStage_ringHom_ext {D : Type z} [Ring D]
    (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A) (S : Finset J)
    (g₁ g₂ : finiteVariableStage γ ι T S →+* D)
    (hcoeff : ∀ p : P,
      g₁ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩ =
        g₂ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩)
    (hgen : ∀ (j : J) (hj : j ∈ S),
      g₁ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩ =
        g₂ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩)
    (hdpow : ∀ (j : J) (hj : j ∈ S) (n : ℕ),
      g₁ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩ =
        g₂ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩) :
    g₁ = g₂ := by
  ext ⟨x, hx⟩
  induction hx using Subring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨p, rfl⟩ | ⟨j, hj, rfl | ⟨n, rfl⟩⟩
    · exact hcoeff p
    · exact hgen j hj
    · exact hdpow j hj n
  | zero => exact (map_zero g₁).trans (map_zero g₂).symm
  | one => exact (map_one g₁).trans (map_one g₂).symm
  | add a b ha hb iha ihb =>
    exact (map_add g₁ ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ _ iha ihb).trans (map_add g₂ ⟨a, ha⟩ ⟨b, hb⟩).symm)
  | neg a ha iha =>
    exact (map_neg g₁ ⟨a, ha⟩).trans ((congrArg _ iha).trans (map_neg g₂ ⟨a, ha⟩).symm)
  | mul a b ha hb iha ihb =>
    exact (map_mul g₁ ⟨a, ha⟩ ⟨b, hb⟩).trans
      ((congrArg₂ _ iha ihb).trans (map_mul g₂ ⟨a, ha⟩ ⟨b, hb⟩).symm)

/-- Ring homomorphisms on the stages of $S \subseteq U$ agree on the stage of $S$ if they agree on
the coefficients, the variables of $S$ and their divided powers. -/
theorem finiteVariableStage_ringHom_eq_of_subset {D : Type z} [Ring D]
    (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A)
    {S U : Finset J} (hSU : S ⊆ U)
    (g₁ : finiteVariableStage γ ι T S →+* D) (g₂ : finiteVariableStage γ ι T U →+* D)
    (hcoeff : ∀ p : P,
      g₁ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩ =
        g₂ ⟨ι p, mem_finiteVariableStage_coefficient γ ι T U p⟩)
    (hgen : ∀ (j : J) (hj : j ∈ S),
      g₁ ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩ =
        g₂ ⟨T j, mem_finiteVariableStage_generator γ ι T (hSU hj)⟩)
    (hdpow : ∀ (j : J) (hj : j ∈ S) (n : ℕ),
      g₁ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩ =
        g₂ ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T (hSU hj) n⟩)
    (x : A) (hx : x ∈ finiteVariableStage γ ι T S)
    (hx' : x ∈ finiteVariableStage γ ι T U) :
    g₁ ⟨x, hx⟩ = g₂ ⟨x, hx'⟩ :=
  DFunLike.congr_fun (finiteVariableStage_ringHom_ext γ ι T S g₁
    (g₂.comp (Subring.inclusion (finiteVariableStage_le_of_subset γ ι T hSU))) hcoeff hgen hdpow)
    ⟨x, hx⟩

/-- The stage of $S \cup \{j\}$ is the extension of the stage of $S$ by the odd or even variable
$T_j$ of degree $d$, with its grading and divided powers. -/
def IsOneVariableStage (γ : DividedPowerStructure Aᵢ) (ι : P →ₐ[R] A) (T : J → A)
    (S : Finset J) (j : J) (d : ℕ) (hd : 0 < d) : Prop :=
  letI : DecidableEq J := Classical.decEq J
  ∃ (aS : Algebra R (finiteVariableStage γ ι T S)),
    letI : Algebra R (finiteVariableStage γ ι T S) := aS
    ∃ (Sᵢ : ℕ → Submodule R (finiteVariableStage γ ι T S)) (gS : GradedAlgebra Sᵢ),
      letI : GradedAlgebra Sᵢ := gS
      ∃ (cS : IsStrictlyGradedComm Sᵢ),
        letI : IsStrictlyGradedComm Sᵢ := cS
        ∃ γS : DividedPowerStructure Sᵢ,
          (∀ (n : ℕ) (b : finiteVariableStage γ ι T S), b ∈ positiveEvenPart Sᵢ →
            (γS.dpow n b : A) = γ.dpow n (b : A)) ∧
          (∀ hodd : Odd d,
            ∃ e : OddVariableExtension Sᵢ d ≃+* finiteVariableStage γ ι T (insert j S),
              (∀ b : finiteVariableStage γ ι T S, (e (inclusion Sᵢ d b) : A) = b) ∧
              (e (generator Sᵢ d) : A) = T j ∧
              (∀ (m : ℕ) (x : OddVariableExtension Sᵢ d),
                x ∈ OddVariableExtension.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m) ∧
              (∀ (n : ℕ) (x : OddVariableExtension Sᵢ d),
                x ∈ positiveEvenPart (OddVariableExtension.grade Sᵢ d) → γ.dpow n (e x : A) =
                  (e ((oddVariableDividedPowerStructure Sᵢ γS d hd hodd).dpow n x) : A))) ∧
          (∀ heven : Even d,
            letI : Fact (Even d) := ⟨heven⟩
            ∃ e : EvenVariableAlgebra (finiteVariableStage γ ι T S) ≃+*
                finiteVariableStage γ ι T (insert j S),
              (∀ b : finiteVariableStage γ ι T S, (e (coeffEmbedding b) : A) = b) ∧
              (e (monomial 1 1) : A) = T j ∧
              (∀ (m : ℕ) (x : EvenVariableAlgebra (finiteVariableStage γ ι T S)),
                x ∈ EvenVariableAlgebra.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m) ∧
              (∀ (n : ℕ) (x : EvenVariableAlgebra (finiteVariableStage γ ι T S)),
                x ∈ positiveEvenPart (EvenVariableAlgebra.grade Sᵢ d) → γ.dpow n (e x : A) =
                  (e ((evenVariableDividedPowerStructure d hd γS).dpow n x) : A)))

end Stage

section Lift

private theorem dpow_map_zero {R : Type u} {A : Type v} {D : Type w} [CommRing R] [Ring A]
    [Algebra R A] [Ring D] [Algebra R D] {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ]
    [IsStrictlyGradedComm Aᵢ] {Dᵢ : ℕ → Submodule R D} [GradedAlgebra Dᵢ]
    [IsStrictlyGradedComm Dᵢ] (γ : DividedPowerStructure Aᵢ) (δ : DividedPowerStructure Dᵢ)
    (g : A →+* D) {x : A} (hx : x = 0) (n : ℕ) : δ.dpow n (g x) = g (γ.dpow n x) := by
  rw [hx, map_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [γ.dpow_zero (Submodule.zero_mem _), δ.dpow_zero (Submodule.zero_mem _), map_one]
  · rw [dpow_zero_eq_zero γ hn, dpow_zero_eq_zero δ hn, map_zero]

variable {R : Type u} {P : Type v} {A : Type w} {D : Type z} {J : Type*}
  [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A] [Ring D] [Algebra R D]
  {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
  {γ : DividedPowerStructure Aᵢ} {ι : P →ₐ[R] A} {T : J → A}
  {Dᵢ : ℕ → Submodule R D} [GradedAlgebra Dᵢ] [IsStrictlyGradedComm Dᵢ]
  (δ : DividedPowerStructure Dᵢ) (deg : J → ℕ) (f : P →+* D) (t : J → D)

private def IsStageLift (S : Finset J) (g : finiteVariableStage γ ι T S →+* D) : Prop :=
  (∀ p : P, g ⟨ι p, mem_finiteVariableStage_coefficient γ ι T S p⟩ = f p) ∧
  (∀ (j : J) (hj : j ∈ S), g ⟨T j, mem_finiteVariableStage_generator γ ι T hj⟩ = t j) ∧
  (∀ (j : J) (hj : j ∈ S) (n : ℕ), Even (deg j) →
    g ⟨γ.dpow n (T j), mem_finiteVariableStage_dpow_generator γ ι T hj n⟩ = δ.dpow n (t j)) ∧
  (∀ (m : ℕ) (x : finiteVariableStage γ ι T S), (x : A) ∈ Aᵢ m → g x ∈ Dᵢ m)

private theorem dpow_odd_generator_eq_zero_or_one {j : J}
    (hT : T j ∈ Aᵢ (deg j)) (hodd : Odd (deg j)) (n : ℕ) :
    γ.dpow n (T j) = 0 ∨ γ.dpow n (T j) = 1 := by
  by_cases hmem : T j ∈ positiveEvenPart Aᵢ
  · have hz := (positiveEven_homogeneous_eq_zero_or_grade Aᵢ hT
      hmem).resolve_right fun ⟨c, hc⟩ ↦ Nat.not_even_iff_odd.2 hodd (hc ▸ even_two_mul _)
    rw [hz]
    rcases eq_or_ne n 0 with rfl | hn
    · exact Or.inr (γ.dpow_zero (Submodule.zero_mem _))
    · exact Or.inl (dpow_zero_eq_zero γ hn)
  · exact Or.inl (γ.dpow_null hmem)

private theorem isStageLift_agree (hT : ∀ j, T j ∈ Aᵢ (deg j)) {S U : Finset J} (hSU : S ⊆ U)
    {g₁ : finiteVariableStage γ ι T S →+* D}
    {g₂ : finiteVariableStage γ ι T U →+* D}
    (h₁ : IsStageLift δ deg f t S g₁) (h₂ : IsStageLift δ deg f t U g₂)
    (x : A) (hx : x ∈ finiteVariableStage γ ι T S)
    (hx' : x ∈ finiteVariableStage γ ι T U) :
    g₁ ⟨x, hx⟩ = g₂ ⟨x, hx'⟩ := by
  refine finiteVariableStage_ringHom_eq_of_subset γ ι T hSU g₁ g₂
    (fun p ↦ (h₁.1 p).trans (h₂.1 p).symm)
    (fun j hj ↦ (h₁.2.1 j hj).trans (h₂.2.1 j (hSU hj)).symm) (fun j hj n ↦ ?_) x hx hx'
  rcases Nat.even_or_odd (deg j) with heven | hodd
  · exact (h₁.2.2.1 j hj n heven).trans (h₂.2.2.1 j (hSU hj) n heven).symm
  · rcases dpow_odd_generator_eq_zero_or_one (γ := γ) deg (hT j) hodd n
      with h | h <;> simp only [h]
    · exact (map_zero g₁).trans (map_zero g₂).symm
    · exact (map_one g₁).trans (map_one g₂).symm

private theorem exists_isStageLift_empty (hinj : Function.Injective ι)
    (hf : ∀ (m : ℕ) (p : P), ι p ∈ Aᵢ m → f p ∈ Dᵢ m) :
    ∃ g : finiteVariableStage γ ι T ∅ →+* D, IsStageLift δ deg f t ∅ g := by
  let e : P ≃+* finiteVariableStage γ ι T ∅ :=
    RingEquiv.ofBijective (ι.toRingHom.codRestrict _ (mem_finiteVariableStage_coefficient γ ι T ∅))
      ⟨fun p q h ↦ hinj (congrArg Subtype.val h), fun x ↦
        ((mem_finiteVariableStage_empty_iff γ ι T).1 x.2).imp fun p hp ↦ Subtype.ext hp⟩
  refine ⟨f.comp e.symm.toRingHom, fun p ↦ congrArg f (e.symm_apply_apply p),
    fun j hj ↦ absurd hj (Finset.notMem_empty j), fun j hj ↦ absurd hj (Finset.notMem_empty j),
    fun m x hx ↦ ?_⟩
  obtain ⟨p, rfl⟩ := e.surjective x
  change f (e.symm (e p)) ∈ Dᵢ m
  exact (e.symm_apply_apply p).symm ▸ hf m p hx

/- The step from the stage of `S` to that of `insert j S`, given an isomorphism `e` from an
algebra `E` with coefficients `c`, the variable `x` and its divided powers `y`. -/
private theorem isStageLift_insert [DecidableEq J]
    {S : Finset J} {j : J}
    {g : finiteVariableStage γ ι T S →+* D} (hg : IsStageLift δ deg f t S g)
    {E : Type*} [Ring E] [Algebra R E] {ℰ : ℕ → Submodule R E}
    (e : E ≃+* finiteVariableStage γ ι T (insert j S)) (k : E →+* D)
    (c : finiteVariableStage γ ι T S → E) (hc : ∀ b, (e (c b) : A) = b)
    (hkc : ∀ b, k (c b) = g b) (x : E) (hx : (e x : A) = T j) (hkx : k x = t j)
    (y : ℕ → E) (hy : Even (deg j) → ∀ n, (e (y n) : A) = γ.dpow n (T j))
    (hky : Even (deg j) → ∀ n, k (y n) = δ.dpow n (t j))
    (hgr : ∀ m x, x ∈ ℰ m ↔ (e x : A) ∈ Aᵢ m) (hkgr : ∀ m x, x ∈ ℰ m → k x ∈ Dᵢ m) :
    IsStageLift δ deg f t (insert j S) (k.comp e.symm.toRingHom) := by
  have hval {z : E} {a : A} (hz : (e z : A) = a)
      (ha : a ∈ finiteVariableStage γ ι T (insert j S)) :
      k (e.symm ⟨a, ha⟩) = k z :=
    congrArg k (e.symm_apply_eq.2 (Subtype.ext hz.symm))
  have hS (b : finiteVariableStage γ ι T S) (hb) : k (e.symm ⟨(b : A), hb⟩) = g b :=
    (hval (hc b) hb).trans (hkc b)
  refine ⟨fun p ↦ (hS ⟨_, _⟩ _).trans (hg.1 p), fun i hi ↦ ?_, fun i hi n heven ↦ ?_,
    fun m x hx ↦ hkgr m _ ((hgr m _).2 ?_)⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hval hx _).trans hkx
    · exact (hS ⟨_, _⟩ _).trans (hg.2.1 i hi)
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hval (hy heven n) _).trans (hky heven n)
    · exact (hS ⟨_, _⟩ _).trans (hg.2.2.1 i hi n heven)
  · rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.apply_symm_apply]
    exact hx

private theorem exists_isStageLift_insert [inst : DecidableEq J]
    {S : Finset J} {j : J} (hdeg : 0 < deg j)
    (hs : IsOneVariableStage γ ι T S j (deg j) hdeg) (ht : t j ∈ Dᵢ (deg j))
    {g : finiteVariableStage γ ι T S →+* D}
    (hg : IsStageLift δ deg f t S g) :
    ∃ g : finiteVariableStage γ ι T (insert j S) →+* D, IsStageLift δ deg f t (insert j S) g := by
  obtain rfl : inst = Classical.decEq _ := Subsingleton.elim _ _
  let := Classical.decEq J
  obtain ⟨_, Sᵢ, _, _, δS, -, hoddbr, hevenbr⟩ := hs
  rcases Nat.even_or_odd (deg j) with heven | hodd
  · have : Fact (Even (deg j)) := ⟨heven⟩
    obtain ⟨e, he, hgen, hgr, hdp⟩ := hevenbr heven
    have hgS (m) (b) (hb : b ∈ Sᵢ m) : g b ∈ Dᵢ m := hg.2.2.2 m b
      (he b ▸ (hgr m _).1 ((coeffEmbedding_mem_grade_iff ..).2 hb))
    obtain ⟨k, ⟨hkc, hkm, hkgr⟩, -⟩ :=
      existsUnique_evenVariableAlgebra_ringHom Sᵢ Dᵢ δ g hgS _ hdeg heven (t j) ht
    have hm : monomial 1 (1 : finiteVariableStage γ ι T S) ∈
        positiveEvenPart (EvenVariableAlgebra.grade Sᵢ (deg j)) :=
      mem_positiveEvenPart_of_even _ _ hdeg heven
        (by simpa only [one_mul] using monomial_one_mem_grade Sᵢ (deg j) 1)
    refine ⟨_, isStageLift_insert δ deg f t hg e k _ he hkc _ hgen ?_ (fun n ↦ monomial n 1)
      (fun _ n ↦ ?_) (fun _ ↦ hkm) hgr hkgr⟩
    · rw [hkm, δ.dpow_one (mem_positiveEvenPart_of_even _ _ hdeg heven ht)]
    · rw [← hgen, hdp n _ hm, evenVariableDividedPowerStructure_dpow_monomial_one]
  · obtain ⟨e, he, hgen, hgr, -⟩ := hoddbr hodd
    have hgS (m) (b) (hb : b ∈ Sᵢ m) : g b ∈ Dᵢ m := hg.2.2.2 m b
      (he b ▸ (hgr m _).1 (inclusion_mem_grade Sᵢ (deg j) m hb))
    obtain ⟨k, ⟨hkc, hkt, hkgr⟩, -⟩ :=
      existsUnique_oddVariableExtension_ringHom Sᵢ Dᵢ g hgS _ hodd (t j) ht
    have h (h : Even (deg j)) : False := Nat.not_even_iff_odd.2 hodd h
    exact ⟨_, isStageLift_insert δ deg f t hg e k _ he hkc _ hgen hkt 0
      (fun he ↦ (h he).elim) (fun he ↦ (h he).elim) hgr hkgr⟩

private theorem exists_ringHom_eq_stageLift (hinj : Function.Injective ι)
    (hT : ∀ j, T j ∈ Aᵢ (deg j)) (hdeg : ∀ j, 0 < deg j)
    (hsupp : ∀ x : A, ∃ S : Finset J, x ∈ finiteVariableStage γ ι T S)
    (hsucc : ∀ (S : Finset J) (j : J), j ∉ S → IsOneVariableStage γ ι T S j (deg j) (hdeg j))
    (hf : ∀ (m : ℕ) (p : P), ι p ∈ Aᵢ m → f p ∈ Dᵢ m) (ht : ∀ j, t j ∈ Dᵢ (deg j)) :
    ∃ G : A →+* D, ∀ S, IsStageLift δ deg f t S
      (G.comp (finiteVariableStage γ ι T S).subtype) := by
  classical
  have hex (S : Finset J) : ∃ g : finiteVariableStage γ ι T S →+* D,
      IsStageLift δ deg f t S g := by
    induction S using Finset.induction_on with
    | empty => exact exists_isStageLift_empty δ deg f t hinj hf
    | insert j S hj ih =>
      exact ih.elim fun g hg ↦ 
        exists_isStageLift_insert δ deg f t (hdeg j) (hsucc S j hj) (ht j) hg
  choose g hg using hex
  obtain ⟨G, hG, -⟩ := finiteVariableStages_directedColimit Aᵢ γ ι T
    hsupp g fun S U x y hxy ↦ by
      have hx := finiteVariableStage_le_of_subset γ ι T
        (Finset.subset_union_left (s₂ := U)) x.2
      have hy := finiteVariableStage_le_of_subset γ ι T
        (Finset.subset_union_right (s₁ := S)) y.2
      refine (isStageLift_agree δ deg f t hT Finset.subset_union_left (hg S) (hg (S ∪ U)) x x.2
        hx).trans (Eq.trans ?_ (isStageLift_agree δ deg f t hT Finset.subset_union_right (hg U)
        (hg (S ∪ U)) y y.2 hy).symm)
      exact congrArg (g (S ∪ U)) (Subtype.ext hxy)
  refine ⟨G, fun S ↦ ?_⟩
  have h : G.comp (finiteVariableStage γ ι T S).subtype = g S := RingHom.ext (hG S)
  exact h ▸ hg S

private theorem map_dpow_generator (hT : ∀ j, T j ∈ Aᵢ (deg j)) {g : A →+* D}
    (hg : ∀ S, IsStageLift δ deg f t S
      (g.comp (finiteVariableStage γ ι T S).subtype)) (n : ℕ)
    (j : J) (hj : T j ∈ positiveEvenPart Aᵢ) :
    δ.dpow n (g (T j)) = g (γ.dpow n (T j)) := by
  rcases Nat.even_or_odd (deg j) with heven | hodd
  · exact (congrArg _ ((hg {j}).2.1 j (Finset.mem_singleton_self j))).trans
      ((hg {j}).2.2.1 j (Finset.mem_singleton_self j) n heven).symm
  · have hz := (positiveEven_homogeneous_eq_zero_or_grade Aᵢ (hT j)
      hj).resolve_right fun ⟨c, hc⟩ ↦ Nat.not_even_iff_odd.2 hodd (hc ▸ even_two_mul _)
    exact dpow_map_zero γ δ g hz n

/-- Let $A$ be generated over the graded algebra $P$ by the variables $T_j$ of degrees $d_j > 0$,
where each stage with one more variable is the extension by this variable. A homomorphism
$f \colon P \to D$ of graded algebras that is compatible with the divided powers of $P$ in $A$, and
elements $t_j \in D$ of degree $d_j$, extend uniquely to a homomorphism $A \to D$ of graded rings
with divided powers with $T_j \mapsto t_j$. -/
@[stacks 0F4I "mapping property"]
theorem existsUnique_ringHom_of_isOneVariableStage (Pᵢ : ℕ → Submodule R P) [GradedAlgebra Pᵢ]
    (hinj : Function.Injective ι) (hι : ∀ (m : ℕ) (p : P), p ∈ Pᵢ m → ι p ∈ Aᵢ m)
    (hT : ∀ j, T j ∈ Aᵢ (deg j)) (hdeg : ∀ j, 0 < deg j)
    (hsupp : ∀ x : A, ∃ S : Finset J, x ∈ finiteVariableStage γ ι T S)
    (hsucc : ∀ (S : Finset J) (j : J), j ∉ S → IsOneVariableStage γ ι T S j (deg j) (hdeg j))
    (hf : ∀ (m : ℕ) (p : P), p ∈ Pᵢ m → f p ∈ Dᵢ m)
    (hfdp : ∀ (n : ℕ) (p : P), p ∈ positiveEvenPart Pᵢ →
      ∃ q : P, γ.dpow n (ι p) = ι q ∧ δ.dpow n (f p) = f q)
    (ht : ∀ j, t j ∈ Dᵢ (deg j)) :
    ∃! G : A →+* D,
      (∀ p : P, G (ι p) = f p) ∧ (∀ j : J, G (T j) = t j) ∧
      (∀ (m : ℕ) (x : A), x ∈ Aᵢ m → G x ∈ Dᵢ m) ∧
      (∀ (n : ℕ) (x : A), x ∈ positiveEvenPart Aᵢ → δ.dpow n (G x) = G (γ.dpow n x)) := by
  obtain ⟨G, hG⟩ := exists_ringHom_eq_stageLift δ deg f t hinj hT hdeg hsupp hsucc
    (fun m p hp ↦ hf m p (mem_grade_of_map_mem_grade Pᵢ Aᵢ ι hι hinj m hp)) ht
  have hGgrade (m : ℕ) (x : A) (hx : x ∈ Aᵢ m) : G x ∈ Dᵢ m :=
    (hsupp x).elim fun S hS ↦ (hG S).2.2.2 m ⟨x, hS⟩ hx
  have hGcoeff (p : P) : G (ι p) = f p := (hG ∅).1 p
  refine ⟨G, ⟨hGcoeff, fun j ↦ (hG {j}).2.1 j (Finset.mem_singleton_self j), hGgrade,
    fun n x hx ↦ ?_⟩, fun g hg ↦ RingHom.ext fun x ↦ ?_⟩
  · obtain ⟨S, hS⟩ := hsupp x
    refine ringHom_dpow_of_finiteVariableStage Pᵢ Aᵢ Dᵢ γ δ ι T S deg hι hT G hGgrade
      (fun n p hp ↦ ?_) (map_dpow_generator δ deg f t hT hG) hS hx n
    obtain ⟨q, h₁, h₂⟩ := hfdp n p (mem_positiveEvenPart_of_map_mem_positiveEvenPart Pᵢ Aᵢ ι hι
      hinj hp)
    rw [h₁, hGcoeff, hGcoeff, h₂]
  · obtain ⟨S, hS⟩ := hsupp x
    refine isStageLift_agree δ deg f t hT subset_rfl (g₁ := g.comp (Subring.subtype _))
      ⟨hg.1, fun j _ ↦ hg.2.1 j, fun j _ n heven ↦ ?_, fun m x ↦ hg.2.2.1 m x⟩ (hG S) x hS hS
    exact (hg.2.2.2 n _ (mem_positiveEvenPart_of_even _ _ (hdeg j) heven (hT j))).symm.trans
      (congrArg _ (hg.2.1 j))

end Lift

end DividedPowers.TateResolution
