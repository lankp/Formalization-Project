/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/TowerPresentation/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one argument for odd and even
variables; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MixedStage

/-!
# Divided power polynomial algebras from a mapping property

Let $C$ be a graded algebra with divided powers that is generated, with divided powers, by a
subalgebra $P$ of degree $0$ and homogeneous elements $T_j$ of positive degrees. If homomorphisms
out of $C$ can be prescribed on $P$ and on the $T_j$, then $C$ is the divided power polynomial
algebra over $P$ on the $T_j$.

## Main definitions

* `DividedPowers.TateResolution.HasVariableMappingProperty`: the mapping property.
* `DividedPowers.TateResolution.gradedDividedPowerPolynomialOfMappingProperty`: the presentation.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v z

attribute [local instance] GradedDPAlgebra.ring GradedDPAlgebra.algebra
  GradedDPAlgebra.graded GradedDPAlgebra.strict

variable {R : Type u} {P : Type v} {C : Type z}
  [CommRing R] [Ring P] [Algebra R P] [Ring C] [Algebra R C]
  {Cᵢ : ℕ → Submodule R C} [GradedAlgebra Cᵢ] [IsStrictlyGradedComm Cᵢ]
  (δ : DividedPowerStructure Cᵢ) (ι : P →ₐ[R] C) {Jdx : ℕ → Type z}
  (T : (Σ n : ℕ, Jdx n) → C)

/-- Every homomorphism from $P$ to the part of degree $0$ of a graded algebra $E$ with divided
powers and every choice of elements $t_j \in E$ of the degrees of the $T_j$ extend to a homomorphism
$C \to E$ of graded algebras with divided powers. The algebras $E$ are in the universe of $C$. -/
def HasVariableMappingProperty : Prop :=
  ∀ (E : GradedDPAlgebra.{u, z} R) (f : P →ₐ[R] E.carrier), (∀ p : P, f p ∈ E.grade 0) →
    ∀ t : (Σ n : ℕ, Jdx n) → E.carrier, (∀ j, t j ∈ E.grade (j.1 + 1)) →
      ∃ G : C →+* E.carrier, (∀ p : P, G (ι p) = f p) ∧ (∀ j, G (T j) = t j) ∧
        (∀ (m : ℕ) (x : C), x ∈ Cᵢ m → G x ∈ E.grade m) ∧
        (∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ → E.gamma.dpow n (G x) = G (δ.dpow n x))

/-- The homomorphism from $P$ to a stage. -/
def stageCoefficient (S : Finset (Σ n : ℕ, Jdx n)) :
    P →ₐ[R] finiteVariableStage δ ι T S where
  toFun p := ⟨ι p, mem_finiteVariableStage_coefficient δ ι T S p⟩
  map_one' := Subtype.ext (map_one ι)
  map_mul' p q := Subtype.ext (map_mul ι p q)
  map_zero' := Subtype.ext (map_zero ι)
  map_add' p q := Subtype.ext (map_add ι p q)
  commutes' r := Subtype.ext (ι.commutes r)

/-- The degree $n + 1$ of a variable with index in `Jdx n`. It is an abbreviation so that degrees
are compared by computation. -/
abbrev varDeg : (Σ n : ℕ, Jdx n) → ℕ := fun j ↦ j.1 + 1

variable [hι : IsHomogeneousVariableFamily Cᵢ ι T]
  (hdeg : ∀ j : (Σ n : ℕ, Jdx n), T j ∈ Cᵢ (j.1 + 1))

include hdeg

section OneVariable

variable {δ ι T} {S : Finset (Σ n : ℕ, Jdx n)} {j : Σ n : ℕ, Jdx n}
  {E : GradedDPAlgebra.{u, z} R} (i : GradedDPHom (stageDPAlgebra δ ι T varDeg hdeg S) E)
  {g : E.carrier}

private theorem exists_extension_of_stage (hmap : HasVariableMappingProperty δ ι T) (hj : j ∉ S)
    (hg : g ∈ E.grade (j.1 + 1)) :
    ∃ ρ : C →+* E.carrier, (∀ b : finiteVariableStage δ ι T S, ρ b = i.hom b) ∧ ρ (T j) = g ∧
      (∀ (m : ℕ) (x : C), x ∈ Cᵢ m → ρ x ∈ E.grade m) ∧
      ∀ (n : ℕ) (x : C), x ∈ positiveEvenPart Cᵢ → E.gamma.dpow n (ρ x) = ρ (δ.dpow n x) := by
  classical
  let t (k : Σ n : ℕ, Jdx n) : E.carrier := if k = j then g else
    if hk : k ∈ S then i.hom ⟨T k, mem_finiteVariableStage_generator δ ι T hk⟩ else 0
  have ht (k) : t k ∈ E.grade (k.1 + 1) := by
    unfold t
    split_ifs with h hk
    · exact h ▸ hg
    · exact i.map_grade _ _ (hdeg k)
    · exact Submodule.zero_mem _
  have htS (k) (hk : k ∈ S) : t k = i.hom ⟨T k, mem_finiteVariableStage_generator δ ι T hk⟩ :=
    (ite_eq_right (ne_of_mem_of_not_mem hk hj)).trans (dite_eq_left hk)
  obtain ⟨ρ, hρι, hρT, hρgrade, hρdpow⟩ := hmap E (i.hom.comp (stageCoefficient δ ι T S))
    (fun p ↦ i.map_grade 0 _ (hι.coefficient_mem p)) t ht
  refine ⟨ρ, DFunLike.congr_fun (finiteVariableStage_ringHom_ext δ ι T S
    (ρ.comp (finiteVariableStage δ ι T S).subtype) i.hom.toRingHom hρι
    (fun k hk ↦ (hρT k).trans (htS k hk)) fun k hk n ↦ ?_),
    (hρT j).trans (ite_eq_left rfl), hρgrade, hρdpow⟩
  by_cases hpos : T k ∈ positiveEvenPart Cᵢ
  · refine (hρdpow n _ hpos).symm.trans ?_
    rw [hρT, htS k hk]
    exact i.map_dpow n _ ((mem_positiveEvenPart_stageGrade_iff δ ι T S _).2 hpos)
  · have h0 : (⟨δ.dpow n (T k), mem_finiteVariableStage_dpow_generator δ ι T hk n⟩ :
        finiteVariableStage δ ι T S) = 0 := Subtype.ext (δ.dpow_null hpos)
    exact ((congrArg ρ (δ.dpow_null hpos)).trans (map_zero ρ)).trans
      ((congrArg i.hom h0).trans (map_zero i.hom)).symm

omit [IsStrictlyGradedComm Cᵢ] hdeg in
private theorem map_dpow_of_leftInverse {A B : Type*} [Ring A] [Algebra R A] [Ring B] [Algebra R B]
    {Aᵢ : ℕ → Submodule R A} [GradedAlgebra Aᵢ] [IsStrictlyGradedComm Aᵢ]
    {Bᵢ : ℕ → Submodule R B} [GradedAlgebra Bᵢ] [IsStrictlyGradedComm Bᵢ]
    (α : DividedPowerStructure Aᵢ) (β : DividedPowerStructure Bᵢ) (f : A →+* B) (h : B →+* A)
    (hf : ∀ n x, x ∈ positiveEvenPart Aᵢ → β.dpow n (f x) = f (α.dpow n x))
    (hh : ∀ m x, x ∈ Bᵢ m → h x ∈ Aᵢ m) {a : A} {b : B} (hab : f a = b) (hba : h b = a) (n : ℕ) :
    f (α.dpow n a) = β.dpow n b := by
  by_cases ha : a ∈ positiveEvenPart Aᵢ
  · rw [← hf n a ha, hab]
  · rw [α.dpow_null ha, map_zero, β.dpow_null fun hb ↦ ha
      (hba ▸ ringHom_mem_positiveEvenPart Bᵢ Aᵢ h hh hb)]

omit hι hdeg in
private theorem finiteVariableStage_insert_le [DecidableEq (Σ n : ℕ, Jdx n)] {W : Subring C}
    (hS : finiteVariableStage δ ι T S ≤ W) (hj : T j ∈ W) (hdp : ∀ n, δ.dpow n (T j) ∈ W) :
    finiteVariableStage δ ι T (insert j S) ≤ W := by
  refine Subring.closure_le.2 ?_
  rintro _ (⟨p, rfl⟩ | ⟨l, hl, h⟩)
  · exact hS (mem_finiteVariableStage_coefficient δ ι T S p)
  · rcases Finset.mem_insert.1 hl with rfl | hl
    · rcases h with rfl | ⟨n, rfl⟩
      exacts [hj, hdp n]
    · exact hS (Subring.subset_closure (Or.inr ⟨l, hl, h⟩))

private theorem exists_ringEquiv_stage_insert (hmap : HasVariableMappingProperty δ ι T)
    [DecidableEq (Σ n : ℕ, Jdx n)] (hj : j ∉ S) (hg : g ∈ E.grade (j.1 + 1))
    (hE : ∀ x, x ∈ finiteVariableStage E.gamma i.hom (fun _ : Unit ↦ g) {()})
    (k : E.carrier →+* C) (hki : ∀ b : finiteVariableStage δ ι T S, k (i.hom b) = b)
    (hkg : k g = T j) (hkgrade : ∀ m x, x ∈ E.grade m → k x ∈ Cᵢ m)
    (hkdpow : ∀ n x, x ∈ positiveEvenPart E.grade → δ.dpow n (k x) = k (E.gamma.dpow n x)) :
    ∃ e : E.carrier ≃+* finiteVariableStage δ ι T (insert j S),
      (∀ x, (e x : C) = k x) ∧ ∀ m x, x ∈ E.grade m ↔ (e x : C) ∈ Cᵢ m := by
  obtain ⟨ρ, hρi, hρg, hρgrade, hρdpow⟩ := exists_extension_of_stage hdeg i hmap hj hg
  have hkdg := map_dpow_of_leftInverse E.gamma δ k ρ hkdpow hρgrade hkg hρg
  have hρdg := map_dpow_of_leftInverse δ E.gamma ρ k hρdpow hkgrade hρg hkg
  have hW {W : Subring E.carrier} (hi : ∀ b, i.hom b ∈ W) (h : g ∈ W)
      (hd : ∀ n, E.gamma.dpow n g ∈ W) (x) : x ∈ W := by
    refine Subring.closure_le.2 ?_ (hE x)
    rintro _ (⟨b, rfl⟩ | ⟨_, -, rfl | ⟨n, rfl⟩⟩)
    exacts [hi b, h, hd n]
  have hρk : Function.LeftInverse ρ k := hW (W := (ρ.comp k).eqLocus (RingHom.id _))
    (fun b ↦ (congrArg ρ (hki b)).trans (hρi b)) ((congrArg ρ hkg).trans hρg)
    fun n ↦ (congrArg ρ (hkdg n)).trans (hρdg n)
  have hjS := Finset.mem_insert_self j S
  have hk (x) : k x ∈ finiteVariableStage δ ι T (insert j S) := by
    refine hW (W := (finiteVariableStage δ ι T (insert j S)).comap k) (fun b ↦ ?_) ?_
      (fun n ↦ ?_) x <;> rw [Subring.mem_comap]
    · rw [hki b]
      exact finiteVariableStage_le_of_subset δ ι T (Finset.subset_insert j S) b.2
    · exact hkg ▸ mem_finiteVariableStage_generator δ ι T hjS
    · exact hkdg n ▸ mem_finiteVariableStage_dpow_generator δ ι T hjS n
  have hsurj : finiteVariableStage δ ι T (insert j S) ≤ k.range :=
    finiteVariableStage_insert_le (fun b hb ↦ ⟨i.hom ⟨b, hb⟩, hki ⟨b, hb⟩⟩) ⟨g, hkg⟩
      fun n ↦ ⟨_, hkdg n⟩
  refine ⟨RingEquiv.ofBijective (k.codRestrict _ hk)
    ⟨fun x y h ↦ hρk.injective (congrArg Subtype.val h), fun y ↦ ?_⟩,
    fun _ ↦ rfl, fun m x ↦ ⟨hkgrade m x, fun hx ↦ hρk x ▸ hρgrade m _ hx⟩⟩
  obtain ⟨x, hx⟩ := hsurj y.2
  exact ⟨x, Subtype.ext hx⟩

end OneVariable

/-- The inclusion of a stage into its extension by one odd variable. -/
noncomputable def stageToOddVariableHom (S : Finset (Σ n : ℕ, Jdx n)) (d : ℕ) (hd : 0 < d)
    (hodd : Odd d) :
    GradedDPHom (stageDPAlgebra δ ι T varDeg hdeg S)
      (oddVariableDPAlgebra (stageGrade δ ι T S)
        (stageDividedPowers δ ι T varDeg hdeg S) d hd hodd) where
  hom := OddVariableExtension.inclusionAlgHom (stageGrade δ ι T S) d
  map_grade m _ ha := OddVariableExtension.inclusion_mem_grade (stageGrade δ ι T S) d m ha
  map_dpow := oddVariableDividedPowerStructure_isExtension (stageGrade δ ι T S)
    (stageDividedPowers δ ι T varDeg hdeg S) d hd hodd

/-- The inclusion of a stage into its extension by one even variable. -/
noncomputable def stageToEvenVariableHom (S : Finset (Σ n : ℕ, Jdx n)) (d : ℕ)
    (hd : 0 < d) [Fact (Even d)] :
    GradedDPHom (stageDPAlgebra δ ι T varDeg hdeg S)
      (evenVariableDPAlgebra (stageGrade δ ι T S)
        (stageDividedPowers δ ι T varDeg hdeg S) d hd) where
  hom := (EvenVariableAlgebra.coeffAlgHom :
    finiteVariableStage δ ι T S →ₐ[R] EvenVariableAlgebra (finiteVariableStage δ ι T S))
  map_grade m a ha := (EvenVariableAlgebra.coeffEmbedding_mem_grade_iff
    (stageGrade δ ι T S) d m a).2 ha
  map_dpow n _ ha :=
    dpow_coeffEmbedding d hd (stageDividedPowers δ ι T varDeg hdeg S) n ha

/-- The stage of $S \cup \{j\}$ is the extension of the stage of $S$ by the variable $T_j$ of odd
degree. -/
theorem exists_oddVariableExtension_ringEquiv_stage_insert
    [DecidableEq (Σ n : ℕ, Jdx n)] (hmap : HasVariableMappingProperty δ ι T)
    {S : Finset (Σ n : ℕ, Jdx n)} {j : Σ n : ℕ, Jdx n} (hj : j ∉ S) (hodd : Odd (j.1 + 1)) :
    ∃ e : OddVariableExtension (stageGrade δ ι T S) (j.1 + 1) ≃+*
        finiteVariableStage δ ι T (insert j S),
      (∀ b, (e (OddVariableExtension.inclusion (stageGrade δ ι T S) (j.1 + 1) b) : C) = b) ∧
      (e (OddVariableExtension.generator (stageGrade δ ι T S) (j.1 + 1)) : C) = T j ∧
      (∀ m x, x ∈ OddVariableExtension.grade (stageGrade δ ι T S) (j.1 + 1) m ↔
        (e x : C) ∈ Cᵢ m) ∧
      ∀ n x, x ∈ positiveEvenPart (OddVariableExtension.grade (stageGrade δ ι T S) (j.1 + 1)) →
        δ.dpow n (e x : C) = e ((oddVariableDividedPowerStructure (stageGrade δ ι T S)
          (stageDividedPowers δ ι T varDeg hdeg S) (j.1 + 1) j.1.succ_pos hodd).dpow n x) := by
  let Sᵢ := stageGrade δ ι T S
  let β := stageDividedPowers δ ι T varDeg hdeg S
  have hS (n : ℕ) (b : finiteVariableStage δ ι T S) (_ : b ∈ positiveEvenPart Sᵢ) :
      δ.dpow n (b : C) = β.dpow n b := rfl
  obtain ⟨k, hk, -⟩ := existsUnique_oddVariableExtension_ringHom Sᵢ Cᵢ
    (finiteVariableStage δ ι T S).subtype (fun _ _ hb ↦ hb) (j.1 + 1) hodd (T j) (hdeg j)
  have hkd := oddVariableExtension_ringHom_dpow Sᵢ β Cᵢ δ _ (fun _ _ hb ↦ hb) hS (j.1 + 1)
    j.1.succ_pos hodd (T j) (hdeg j) k hk.1 hk.2.1
  obtain ⟨e, he, hgrade⟩ := exists_ringEquiv_stage_insert hdeg
    (stageToOddVariableHom δ ι T hdeg S (j.1 + 1) j.1.succ_pos hodd) hmap hj
    (OddVariableExtension.generator_mem_grade Sᵢ (j.1 + 1)) (fun x ↦ by
      rw [← OddVariableExtension.inclusion_fst_add_inclusion_snd_mul_generator Sᵢ (j.1 + 1) x]
      exact Subring.add_mem _ (Subring.subset_closure (Or.inl ⟨_, rfl⟩)) (Subring.mul_mem _
        (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subring.subset_closure (Or.inr ⟨(), by simp, Or.inl rfl⟩))))
    k hk.1 hk.2.1 hk.2.2 hkd
  exact ⟨e, fun b ↦ (he _).trans (hk.1 b), (he _).trans hk.2.1, hgrade, fun n x hx ↦
    (congrArg (δ.dpow n) (he x)).trans ((hkd n x hx).trans (he _).symm)⟩

/-- The stage of $S \cup \{j\}$ is the extension of the stage of $S$ by the variable $T_j$ of even
degree. -/
theorem exists_evenVariableAlgebra_ringEquiv_stage_insert
    [DecidableEq (Σ n : ℕ, Jdx n)] (hmap : HasVariableMappingProperty δ ι T)
    {S : Finset (Σ n : ℕ, Jdx n)} {j : Σ n : ℕ, Jdx n} (hj : j ∉ S)
    [heven : Fact (Even (j.1 + 1))] :
    ∃ e : EvenVariableAlgebra (finiteVariableStage δ ι T S) ≃+*
        finiteVariableStage δ ι T (insert j S),
      (∀ b, (e (EvenVariableAlgebra.coeffEmbedding b) : C) = b) ∧
      (e (EvenVariableAlgebra.monomial 1 1) : C) = T j ∧
      (∀ m x, x ∈ EvenVariableAlgebra.grade (stageGrade δ ι T S) (j.1 + 1) m ↔
        (e x : C) ∈ Cᵢ m) ∧
      ∀ n x, x ∈ positiveEvenPart (EvenVariableAlgebra.grade (stageGrade δ ι T S) (j.1 + 1)) →
        δ.dpow n (e x : C) = e ((evenVariableDividedPowerStructure (j.1 + 1) j.1.succ_pos
          (stageDividedPowers δ ι T varDeg hdeg S)).dpow n x) := by
  let Sᵢ := stageGrade δ ι T S
  let β := stageDividedPowers δ ι T varDeg hdeg S
  have hS (n : ℕ) (b : finiteVariableStage δ ι T S) (_ : b ∈ positiveEvenPart Sᵢ) :
      δ.dpow n (b : C) = β.dpow n b := rfl
  obtain ⟨k, hk, -⟩ := existsUnique_evenVariableAlgebra_ringHom Sᵢ Cᵢ δ
    (finiteVariableStage δ ι T S).subtype (fun _ _ hb ↦ hb) (j.1 + 1) j.1.succ_pos heven.out (T j)
    (hdeg j)
  have hkd := evenVariableAlgebra_ringHom_dpow Sᵢ β Cᵢ δ _ hS (j.1 + 1) j.1.succ_pos (T j)
    (hdeg j) k hk.1 hk.2.1 hk.2.2
  have hg : EvenVariableAlgebra.monomial 1 1 ∈
      EvenVariableAlgebra.grade Sᵢ (j.1 + 1) (j.1 + 1) := by
    simpa only [one_mul] using EvenVariableAlgebra.monomial_one_mem_grade Sᵢ (j.1 + 1) 1
  have hkg : k (EvenVariableAlgebra.monomial 1 1) = T j := (hk.2.1 1).trans
    (δ.dpow_one (mem_positiveEvenPart_of_even Cᵢ _ j.1.succ_pos heven.out (hdeg j)))
  obtain ⟨e, he, hgrade⟩ := exists_ringEquiv_stage_insert hdeg
    (stageToEvenVariableHom δ ι T hdeg S (j.1 + 1) j.1.succ_pos) hmap hj
    hg
    (mem_finiteVariableStage_evenVariable Sᵢ β (j.1 + 1) j.1.succ_pos) k hk.1 hkg hk.2.2 hkd
  exact ⟨e, fun b ↦ (he _).trans (hk.1 b), (he _).trans hkg, hgrade, fun n x hx ↦
    (congrArg (δ.dpow n) (he x)).trans ((hkd n x hx).trans (he _).symm)⟩

/-- An algebra $C$ with an injective homomorphism from $P$, covered by the finite stages of the
$T_j$ and with the mapping property is a graded divided power polynomial algebra over $P$ on the
$T_j$. -/
noncomputable def gradedDividedPowerPolynomialOfMappingProperty
    (hιinj : Function.Injective ι)
    (hfin : ∀ x : C, ∃ S : Finset (Σ n : ℕ, Jdx n), x ∈ finiteVariableStage δ ι T S)
    (hmap : HasVariableMappingProperty δ ι T) :
    GradedDividedPowerPolynomial Cᵢ δ ι where
  indices := Jdx
  generator := T
  generator_mem := hdeg
  coefficient_mem := hι.coefficient_mem
  coefficient_injective := hιinj
  finite_support := hfin
  successor S j hj := by
    let _ : DecidableEq (Σ n : ℕ, Jdx n) := Classical.decEq _
    exact ⟨stageAlgebra δ ι T S, fun _ ↦ rfl, stageGrade δ ι T S, stageGradedAlgebra δ ι T S,
      stageStrictlyGradedComm δ ι T S, stageDividedPowers δ ι T varDeg hdeg S, fun _ _ _ ↦ rfl,
      exists_oddVariableExtension_ringEquiv_stage_insert δ ι T hdeg hmap hj, fun heven ↦
        have : Fact (Even (j.1 + 1)) := ⟨heven⟩
        exists_evenVariableAlgebra_ringEquiv_stage_insert δ ι T hdeg hmap hj⟩

end DividedPowers.TateResolution
