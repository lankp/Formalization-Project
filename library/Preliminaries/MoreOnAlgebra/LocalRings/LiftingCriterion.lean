/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/LocalRings/LiftingCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.MoreOnAlgebra.TopologicalRings.AdicCriterion
import Mathlib.Tactic.Basify

/-!
# The local lifting criterion for formal smoothness

A local homomorphism `φ : R → S` of local rings is formally smooth for the topologies of the maximal
ideals if and only if lifts exist along `A → A ⧸ J`, for `A` local with nilpotent maximal ideal,
`J ^ 2 = 0`, and a map `S → A ⧸ J` that is an isomorphism on residue fields. If `S` is Noetherian,
small extensions `A → A ⧸ J` suffice.

## Main definitions

* `InfinitesimalLifting.FormallySmoothAdic`: formal smoothness for these topologies.
* `InfinitesimalLifting.LiftsLocalSquareZero`: lifts exist along the maps `A → A ⧸ J` above.
* `InfinitesimalLifting.LiftsLocalSmallExtension`: lifts exist along those that are small
  extensions.

## Main results

* `InfinitesimalLifting.formallySmoothAdic_iff_liftsLocalSquareZero`: the criterion.
* `RingHom.continuous_adic_iff_exists_pow_le_ker`: the continuous homomorphisms to discrete rings.
* `RingHom.pow_le_ker_of_comp_eq`: a lift along a kernel of square zero kills a power of an ideal.

## References

* [Stacks Project, Tag 0DYG](https://stacks.math.columbia.edu/tag/0DYG)
-/

@[expose] public section

open IsLocalRing

/-- A homomorphism to a discrete ring is continuous for the `I`-adic topology if and only if it
kills a power of `I`. -/
theorem RingHom.continuous_adic_iff_exists_pow_le_ker {S B : Type*} [CommRing S] [CommRing B]
    [TopologicalSpace B] [DiscreteTopology B] (I : Ideal S) (f : S →+* B) :
    @Continuous S B I.adicTopology _ f ↔ ∃ n : ℕ, 1 ≤ n ∧ I ^ n ≤ RingHom.ker f := by
  have : IsTopologicalRing B := { }
  rw [(is_bot_adic_iff (A := B)).2 inferInstance]
  exact RingHom.continuous_adic_iff f I ⊥

/-- Let `ker p` have square zero.  If `p ∘ g'` kills `I ^ n`, then `g'` kills `I ^ (2 n)`. -/
theorem RingHom.pow_le_ker_of_comp_eq {S B C : Type*} [CommRing S] [CommRing B] [CommRing C]
    {p : B →+* C} (hk : RingHom.ker p ^ 2 = ⊥) {I : Ideal S} {n : ℕ} {g : S →+* C}
    (hn : I ^ n ≤ RingHom.ker g) {g' : S →+* B} (h : p.comp g' = g) :
    I ^ (n * 2) ≤ RingHom.ker g' := by
  rw [pow_mul, RingHom.ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun s hs ↦ ?_) 2).trans hk.le
  exact (RingHom.congr_fun h s).trans (hn hs)

namespace InfinitesimalLifting

universe u v w

/-- Formal smoothness of a homomorphism of local rings for the topologies of the maximal ideals,
tested on algebras of the universe `u₁`. -/
def FormallySmoothAdic.{u₁, v₁, w₁}
    {R : Type v₁} {S : Type w₁} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) : Prop :=
  letI : TopologicalSpace R := (IsLocalRing.maximalIdeal R).adicTopology
  letI : IsTopologicalRing R := (IsLocalRing.maximalIdeal R).ringFilterBasis.isTopologicalRing
  letI : IsLinearTopology R R := (IsLocalRing.maximalIdeal R).isLinearTopology
  letI : TopologicalSpace S := (IsLocalRing.maximalIdeal S).adicTopology
  letI : IsTopologicalRing S := (IsLocalRing.maximalIdeal S).ringFilterBasis.isTopologicalRing
  letI : IsLinearTopology S S := (IsLocalRing.maximalIdeal S).isLinearTopology
  IsFormallySmooth.{u₁} φ

/-- Lifts exist along `A → A ⧸ J` for every local ring `A` with nilpotent maximal ideal and every
ideal `J` with `J ^ 2 = 0`, if `S → A ⧸ J` is an isomorphism on residue fields. -/
def LiftsLocalSquareZero.{u₁, v₁, w₁}
    {R : Type v₁} {S : Type w₁} [CommRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) : Prop :=
  ∀ (A : Type u₁) [CommRing A] [IsLocalRing A] (J : Ideal A)
    [IsLocalRing (A ⧸ J)], J ^ 2 = ⊥ →
    (∃ n : ℕ, 0 < n ∧ IsLocalRing.maximalIdeal A ^ n = ⊥) →
    ∀ (f : R →+* A) [IsLocalHom f] (gbar : S →+* A ⧸ J) [IsLocalHom gbar],
      gbar.comp φ = (Ideal.Quotient.mk J).comp f →
      Function.Bijective (IsLocalRing.ResidueField.map gbar) →
      ∃ g : S →+* A, IsLocalHom g ∧ g.comp φ = f ∧
        (Ideal.Quotient.mk J).comp g = gbar

/-- Lifts exist along every small extension `A → A ⧸ J` of local rings with nilpotent maximal
ideals, if `S → A ⧸ J` is an isomorphism on residue fields. -/
def LiftsLocalSmallExtension.{u₁, v₁, w₁}
    {R : Type v₁} {S : Type w₁} [CommRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) : Prop :=
  ∀ (A : Type u₁) [CommRing A] [IsLocalRing A] (J : Ideal A)
    [IsLocalRing (A ⧸ J)], J ^ 2 = ⊥ →
    (∃ n : ℕ, 0 < n ∧ IsLocalRing.maximalIdeal A ^ n = ⊥) →
    IsSmallExtension (CommRingCat.ofHom (Ideal.Quotient.mk J)) →
    ∀ (f : R →+* A) [IsLocalHom f] (gbar : S →+* A ⧸ J) [IsLocalHom gbar],
      gbar.comp φ = (Ideal.Quotient.mk J).comp f →
      Function.Bijective (IsLocalRing.ResidueField.map gbar) →
      ∃ g : S →+* A, IsLocalHom g ∧ g.comp φ = f ∧
        (Ideal.Quotient.mk J).comp g = gbar

/-! ### Lifts along a surjection -/

/-- Lifts of `g : S → C` along `p : B → C` that extend `f`. -/
private def HasLift {R S B C : Type*} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
    (φ : R →+* S) (p : B →+* C) (f : R →+* B) (g : S →+* C) : Prop :=
  ∃ g' : S →+* B, g'.comp φ = f ∧ p.comp g' = g

/-- If the product of two ideals is zero, so is that of ideals of a subring that they contain. -/
private theorem mul_eq_bot_of_forall_mem {B : Type*} [CommRing B] {P : Subring B} {I J : Ideal B}
    (h : I * J = ⊥) {I' J' : Ideal P} (hI : ∀ x ∈ I', (x : B) ∈ I) (hJ : ∀ x ∈ J', (x : B) ∈ J) :
    I' * J' = ⊥ := by
  refine le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy ↦ Subtype.ext ?_)
  exact (Submodule.mem_bot B).1 (h ▸ Ideal.mul_mem_mul (hI x hx) (hJ y hy))

/-- A surjection of local rings is bijective on residue fields. -/
private theorem residueField_map_bijective {P Q : Type*} [CommRing P] [CommRing Q] [IsLocalRing P]
    [IsLocalRing Q] (p : P →+* Q) [IsLocalHom p] (hp : Function.Surjective p) :
    Function.Bijective (ResidueField.map p) := by
  refine ⟨(ResidueField.map p).injective, fun y ↦ ?_⟩
  obtain ⟨c, rfl⟩ := residue_surjective y
  obtain ⟨b, rfl⟩ := hp c
  exact ⟨residue P b, ResidueField.map_residue p b⟩

section

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] {φ : R →+* S}
  {B C : Type u} [CommRing B] [CommRing C] {p : B →+* C} {f : R →+* B} {g : S →+* C}

/-- Lifts exist along a bijection. -/
private theorem HasLift.of_injective (hp : Function.Surjective p) (hi : Function.Injective p)
    (h : g.comp φ = p.comp f) : HasLift φ p f g := by
  let e := RingEquiv.ofBijective p ⟨hi, hp⟩
  refine ⟨e.symm.toRingHom.comp g, RingHom.ext fun r ↦ hi ?_, RingHom.ext fun s ↦ ?_⟩
  · exact (e.apply_symm_apply _).trans (RingHom.congr_fun h r)
  · exact e.apply_symm_apply _

/-- A lift exists if one exists over the image of `g`. -/
private theorem HasLift.of_range (hp : Function.Surjective p) (h : g.comp φ = p.comp f)
    (H : ∀ (P : Subring B) (q : P →+* g.range) (f' : R →+* P), Function.Surjective q →
      (∀ x, (q x : C) = p x) → g.rangeRestrict.comp φ = q.comp f' →
        HasLift φ q f' g.rangeRestrict) : HasLift φ p f g := by
  let P := g.range.comap p
  let q : P →+* g.range := (p.comp P.subtype).codRestrict _ fun x ↦ x.2
  let f' : R →+* P := f.codRestrict P fun r ↦ ⟨φ r, RingHom.congr_fun h r⟩
  have hq : Function.Surjective q := fun y ↦ by
    obtain ⟨x, hx⟩ := hp y
    exact ⟨⟨x, (hx ▸ y.2 : p x ∈ g.range)⟩, Subtype.ext hx⟩
  obtain ⟨g', h₁, h₂⟩ := H P q f' hq (fun _ ↦ rfl)
    (RingHom.ext fun r ↦ Subtype.ext (RingHom.congr_fun h r))
  exact ⟨P.subtype.comp g', RingHom.ext fun r ↦ congrArg Subtype.val (RingHom.congr_fun h₁ r),
    RingHom.ext fun s ↦ congrArg Subtype.val (RingHom.congr_fun h₂ s)⟩

/-- A ring is local if a quotient by an ideal of square zero is local. -/
private theorem isLocalRing_of_sq_ker [IsLocalRing C] (hp : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) : IsLocalRing B := by
  have : IsLocalHom p := ⟨fun x hx ↦ by
    obtain ⟨y, hy⟩ := hp ↑hx.unit⁻¹
    have hm : x * y - 1 ∈ RingHom.ker p := by simp [RingHom.mem_ker, hy]
    have hn : IsNilpotent (x * y - 1) := ⟨2, by simpa [hk] using Ideal.pow_mem_pow hm 2⟩
    exact isUnit_of_mul_isUnit_left (y := y) (by simpa using hn.isUnit_one_add)⟩
  exact RingHom.domain_isLocalRing p

variable [IsLocalRing S] {n : ℕ}

/-- If `C` is a quotient of `S` by an ideal that contains `𝔪 ^ n`, and `B → C` is surjective with a
kernel of square zero, then `𝔪_B` is nilpotent. -/
private theorem maximalIdeal_pow_eq_bot [IsLocalRing B] [IsLocalRing C]
    (hp : Function.Surjective p) (hk : RingHom.ker p ^ 2 = ⊥) (hg : Function.Surjective g)
    (hn : maximalIdeal S ^ n ≤ RingHom.ker g) : maximalIdeal B ^ (n * 2) = ⊥ := by
  have h : (maximalIdeal B ^ n).map p ≤ ⊥ := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective p hp, ← map_maximalIdeal_of_surjective g hg,
      ← Ideal.map_pow]
    exact Ideal.map_le_iff_le_comap.2 hn
  have h' : maximalIdeal B ^ n ≤ RingHom.ker p := fun x hx ↦ h (Ideal.mem_map_of_mem p hx)
  rw [pow_mul, ← le_bot_iff, ← hk]
  exact Ideal.pow_right_mono h' 2

/-- Lifts along a surjection `p : B → C` with a kernel of square zero exist if `S → C` is surjective
and lifts along `B → B ⧸ ker p` exist as in the criterion. -/
private theorem HasLift.of_quotient [IsLocalHom φ] [IsLocalRing C]
    (hp : Function.Surjective p) (hk : RingHom.ker p ^ 2 = ⊥) (hg : Function.Surjective g)
    (h0 : 0 < n) (hn : maximalIdeal S ^ n ≤ RingHom.ker g) (h : g.comp φ = p.comp f)
    (H : ∀ [IsLocalRing B] [IsLocalRing (B ⧸ RingHom.ker p)],
      (∃ n : ℕ, 0 < n ∧ maximalIdeal B ^ n = ⊥) →
      ∀ (f : R →+* B) [IsLocalHom f] (gbar : S →+* B ⧸ RingHom.ker p) [IsLocalHom gbar],
        gbar.comp φ = (Ideal.Quotient.mk _).comp f →
        Function.Bijective (ResidueField.map gbar) →
        ∃ g : S →+* B, IsLocalHom g ∧ g.comp φ = f ∧ (Ideal.Quotient.mk _).comp g = gbar) :
    HasLift φ p f g := by
  have : IsLocalRing B := isLocalRing_of_sq_ker hp hk
  let e := p.quotientKerEquivOfSurjective hp
  have : IsLocalRing (B ⧸ RingHom.ker p) := e.symm.isLocalRing
  have : IsLocalHom g := .of_surjective g hg
  have : IsLocalHom (p.comp f) := h ▸ inferInstance
  have : IsLocalHom f := isLocalHom_of_comp f p
  let g₀ : S →+* B ⧸ RingHom.ker p := e.symm.toRingHom.comp g
  have hg₀ : Function.Surjective g₀ := e.symm.surjective.comp hg
  have : IsLocalHom g₀ := .of_surjective g₀ hg₀
  have he (b : B) : e (Ideal.Quotient.mk _ b) = p b := p.quotientKerEquivOfSurjective_apply_mk hp b
  have heg (s : S) : e (g₀ s) = g s := e.apply_symm_apply _
  have h' : g₀.comp φ = (Ideal.Quotient.mk (RingHom.ker p)).comp f := RingHom.ext fun r ↦
    e.injective ((heg (φ r)).trans ((RingHom.congr_fun h r).trans (he (f r)).symm))
  obtain ⟨g', -, h₁, h₂⟩ := H ⟨n * 2, Nat.mul_pos h0 two_pos, maximalIdeal_pow_eq_bot hp hk hg hn⟩ f
    g₀ h' (residueField_map_bijective g₀ hg₀)
  refine ⟨g', h₁, RingHom.ext fun s ↦ ?_⟩
  exact (he (g' s)).symm.trans ((congrArg e (RingHom.congr_fun h₂ s)).trans (heg s))

end

/-! ### The criterion for extensions of square zero -/

section

variable {R : Type v} {S : Type w} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  {φ : R →+* S} [IsLocalHom φ]

/-- A local homomorphism to a quotient of a local ring with `𝔪 ^ n = 0` kills `𝔪 ^ n`. -/
private theorem pow_le_ker_of_pow_eq_bot {A : Type*} [CommRing A] [IsLocalRing A] (J : Ideal A)
    [IsLocalRing (A ⧸ J)] {n : ℕ} (hA : maximalIdeal A ^ n = ⊥) (g : S →+* A ⧸ J) [IsLocalHom g] :
    maximalIdeal S ^ n ≤ RingHom.ker g := by
  rw [RingHom.ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine (Ideal.pow_right_mono (map_maximalIdeal_le g) n).trans ?_
  rw [← map_maximalIdeal_of_surjective _ (Ideal.Quotient.mk_surjective (I := J)), ← Ideal.map_pow,
    hA, Ideal.map_bot]

omit [IsLocalHom φ] in
private theorem FormallySmoothAdic.liftsLocalSquareZero (hφ : FormallySmoothAdic.{u} φ) :
    LiftsLocalSquareZero.{u} φ := by
  intro A _ _ J _ hJ ⟨n, hn, hA⟩ f _ g _ h _
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : DiscreteTopology (A ⧸ J) :=
    QuotientAddGroup.discreteTopology (isOpen_discrete (J : Set A))
  have hg := pow_le_ker_of_pow_eq_bot J hA g
  have hf : maximalIdeal R ^ n ≤ RingHom.ker f := by
    rw [RingHom.ker, ← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact (Ideal.pow_right_mono (map_maximalIdeal_le f) n).trans hA.le
  obtain ⟨g', -, h₁, h₂⟩ := hφ.2 A J hJ f
    ((RingHom.continuous_adic_iff_exists_pow_le_ker _ f).2 ⟨n, hn, hf⟩) g
    ((RingHom.continuous_adic_iff_exists_pow_le_ker _ g).2 ⟨n, hn, hg⟩) h
  have : IsLocalHom ((Ideal.Quotient.mk J).comp g') := h₂ ▸ inferInstance
  exact ⟨g', isLocalHom_of_comp g' (Ideal.Quotient.mk J), h₁, h₂⟩

private theorem LiftsLocalSquareZero.formallySmoothAdic (hφ : LiftsLocalSquareZero.{u} φ) :
    FormallySmoothAdic.{u} φ := by
  refine ⟨(RingHom.continuous_adic_iff φ _ _).2 ⟨1, le_rfl, fun x hx ↦ ?_⟩, ?_⟩
  · exact map_nonunit φ x (by simpa using hx)
  intro A _ _ _ J hJ f _ g hg h
  have : DiscreteTopology (A ⧸ J) :=
    QuotientAddGroup.discreteTopology (isOpen_discrete (J : Set A))
  obtain ⟨n, hn, hS⟩ := (RingHom.continuous_adic_iff_exists_pow_le_ker _ g).1 hg
  suffices H : HasLift φ (Ideal.Quotient.mk J) f g by
    obtain ⟨g', h₁, h₂⟩ := H
    exact ⟨g', (RingHom.continuous_adic_iff_exists_pow_le_ker _ g').2 ⟨n * 2,
      Nat.mul_pos hn two_pos, RingHom.pow_le_ker_of_comp_eq (by rwa [Ideal.mk_ker]) hS h₂⟩, h₁, h₂⟩
  obtain hA | hA := subsingleton_or_nontrivial (A ⧸ J)
  · have : Subsingleton A := by
      have : J = ⊤ := Ideal.Quotient.subsingleton_iff.1 hA
      exact (Submodule.subsingleton_iff A).1
        (subsingleton_of_bot_eq_top (by rw [← hJ, this, Ideal.top_pow]))
    exact .of_injective Ideal.Quotient.mk_surjective (Function.injective_of_subsingleton _) h
  refine .of_range Ideal.Quotient.mk_surjective h fun P q f' hq hqp hf' ↦ ?_
  have : IsLocalRing g.range := .of_surjective' _ g.rangeRestrict_surjective
  have hk : RingHom.ker q ^ 2 = ⊥ := by
    have hqJ (x) (hx : x ∈ RingHom.ker q) : (x : A) ∈ J :=
      Ideal.Quotient.eq_zero_iff_mem.1 ((hqp x).symm.trans congr($hx))
    rw [pow_two] at hJ ⊢
    exact mul_eq_bot_of_forall_mem hJ hqJ hqJ
  exact .of_quotient hq hk g.rangeRestrict_surjective hn
    (fun s hs ↦ Subtype.ext (hS hs)) hf' fun h ↦ hφ P _ hk h

end

/-! ### The criterion for small extensions -/

/-- A module over a local ring that the maximal ideal annihilates is semisimple. -/
private theorem isSemisimpleModule_of_smul_eq_zero {A M : Type*} [CommRing A] [IsLocalRing A]
    [AddCommGroup M] [Module A M] (h : ∀ a ∈ maximalIdeal A, ∀ x : M, a • x = 0) :
    IsSemisimpleModule A M := by
  have ht : Module.IsTorsionBySet A M (maximalIdeal A) := fun x a ↦ h a a.2 x
  let : Module (A ⧸ maximalIdeal A) M := ht.module
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  exact ht.isSemisimpleModule_iff.1 inferInstance

section

variable {R : Type v} {S : Type w} [CommRing R] [CommRing S] {φ : R →+* S}
  {B C : Type u} [CommRing B] [CommRing C] {p : B →+* C} {f : R →+* B} {g : S →+* C}

/-- The map `B ⧸ I → C`. -/
private def desc {I : Ideal B} (hI : I ≤ RingHom.ker p) : B ⧸ I →+* C := Ideal.Quotient.lift I p hI

private theorem desc_mk {I : Ideal B} (hI : I ≤ RingHom.ker p) (x : B) :
    desc hI (Ideal.Quotient.mk I x) = p x := rfl

/-- The elements of `∏ B ⧸ I_i` that `p` kills in every coordinate. -/
private def kerPi {ι : Type*} (I : ι → Ideal B) (hI : ∀ i, I i ≤ RingHom.ker p) :
    Submodule B (∀ i, B ⧸ I i) where
  carrier := {m | ∀ i, desc (hI i) (m i) = 0}
  zero_mem' i := map_zero _
  add_mem' ha hb i := (map_add _ _ _).trans (by rw [ha i, hb i, add_zero])
  smul_mem' b m hm i := by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (m i)
    have h : p x = 0 := by simpa only [← hx, desc_mk] using hm i
    have h' : (b • m) i = Ideal.Quotient.mk (I i) (b * x) := by rw [map_mul, hx]; rfl
    rw [h', desc_mk, map_mul, h, mul_zero]

private theorem exists_of_mem_kerPi {ι : Type*} {I : ι → Ideal B} {hI : ∀ i, I i ≤ RingHom.ker p}
    (m : kerPi I hI) (i : ι) : ∃ x ∈ RingHom.ker p, Ideal.Quotient.mk (I i) x = m.1 i := by
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (m.1 i)
  exact ⟨x, (congrArg (desc (hI i)) hx).trans (m.2 i), hx⟩

/-- The diagonal `ker p → ∏ B ⧸ I_i`. -/
private def toKerPi {ι : Type*} (I : ι → Ideal B) (hI : ∀ i, I i ≤ RingHom.ker p) :
    RingHom.ker p →ₗ[B] kerPi I hI where
  toFun x := ⟨fun i ↦ Ideal.Quotient.mk (I i) x, fun _ ↦ x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `𝔪 * ker p = 0` and the ideals `I_i` have intersection zero in `ker p`, the diagonal has a
linear retraction. -/
private theorem exists_retraction_toKerPi [IsLocalRing B]
    (hm : maximalIdeal B * RingHom.ker p = ⊥) {ι : Type*} (I : ι → Ideal B)
    (hI : ∀ i, I i ≤ RingHom.ker p) (hinj : ∀ x ∈ RingHom.ker p, (∀ i, x ∈ I i) → x = 0) :
    ∃ r : kerPi I hI →ₗ[B] RingHom.ker p, ∀ x, r (toKerPi I hI x) = x := by
  have : IsSemisimpleModule B (kerPi I hI) := isSemisimpleModule_of_smul_eq_zero fun a ha m ↦
    Subtype.ext <| funext fun i ↦ by
      obtain ⟨x, hx, h⟩ := exists_of_mem_kerPi m i
      have h0 : a * x = 0 := by simpa [hm] using Ideal.mul_mem_mul ha hx
      change a • m.1 i = 0
      rw [← h]
      exact congrArg (Ideal.Quotient.mk (I i)) h0
  have hj : Function.Injective (toKerPi I hI) := (injective_iff_map_eq_zero _).2 fun x hx ↦
    Subtype.ext <| hinj x x.2 fun i ↦ Ideal.Quotient.eq_zero_iff_mem.1 congr($hx.1 i)
  obtain ⟨r, hr⟩ := IsSemisimpleModule.extension_property _ hj LinearMap.id
  exact ⟨r, LinearMap.congr_fun hr⟩

section

variable {ι : Type*} {I : ι → Ideal B} {hI : ∀ i, I i ≤ RingHom.ker p} {g' : ∀ i, S →+* B ⧸ I i}

/-- The differences `x - g'_i(s)`, for an element `x` over `g(s)`. -/
private def defect (hg : ∀ i, (desc (hI i)).comp (g' i) = g) (s : S) (x : B) (hx : p x = g s) :
    kerPi I hI :=
  ⟨fun i ↦ Ideal.Quotient.mk (I i) x - g' i s, fun i ↦ by
    rw [map_sub, desc_mk, hx, sub_eq_zero]
    exact (RingHom.congr_fun (hg i) s).symm⟩

private theorem defect_add (hg : ∀ i, (desc (hI i)).comp (g' i) = g)
    {s t : S} {x y : B} (hx : p x = g s) (hy : p y = g t) :
    defect hg (s + t) (x + y) (by simp [hx, hy]) = defect hg s x hx + defect hg t y hy := by
  refine Subtype.ext (funext fun i ↦ ?_)
  change Ideal.Quotient.mk (I i) (x + y) - g' i (s + t) =
    (Ideal.Quotient.mk (I i) x - g' i s) + (Ideal.Quotient.mk (I i) y - g' i t)
  rw [map_add, map_add]
  ring

private theorem defect_mul (hg : ∀ i, (desc (hI i)).comp (g' i) = g)
    (hk : ∀ x y, p x = 0 → p y = 0 → x * y = 0) {s t : S} {x y : B}
    (hx : p x = g s) (hy : p y = g t) :
    defect hg (s * t) (x * y) (by simp [hx, hy]) =
      x • defect hg t y hy + y • defect hg s x hx := by
  refine Subtype.ext (funext fun i ↦ ?_)
  obtain ⟨a, ha, ha'⟩ := exists_of_mem_kerPi (defect hg s x hx) i
  obtain ⟨c, hc, hc'⟩ := exists_of_mem_kerPi (defect hg t y hy) i
  have h0 : (Ideal.Quotient.mk (I i) x - g' i s) * (Ideal.Quotient.mk (I i) y - g' i t) = 0 :=
    (congrArg₂ (· * ·) ha' hc').symm.trans
      ((map_mul _ a c).symm.trans (by rw [hk a c ha hc, map_zero]))
  change Ideal.Quotient.mk (I i) (x * y) - g' i (s * t) =
    Ideal.Quotient.mk (I i) x * (Ideal.Quotient.mk (I i) y - g' i t) +
      Ideal.Quotient.mk (I i) y * (Ideal.Quotient.mk (I i) x - g' i s)
  rw [map_mul, map_mul]
  linear_combination -h0

private theorem defect_eq_zero (hg : ∀ i, (desc (hI i)).comp (g' i) = g)
    {s : S} {x : B} (hx : p x = g s)
    (h : ∀ i, g' i s = Ideal.Quotient.mk (I i) x) : defect hg s x hx = 0 :=
  Subtype.ext (funext fun i ↦ sub_eq_zero.2 (h i).symm)

/-- With a retraction `r` of the diagonal, `x - r(x - g'_i(s))` does not depend on the element `x`
over `g(s)`. -/
private theorem sub_defect_eq (hg : ∀ i, (desc (hI i)).comp (g' i) = g)
    (r : kerPi I hI →ₗ[B] RingHom.ker p)
    (hr : ∀ x, r (toKerPi I hI x) = x) {s : S} {x y : B} (hx : p x = g s) (hy : p y = g s) :
    y - r (defect hg s y hy) = x - r (defect hg s x hx) := by
  let v : RingHom.ker p := ⟨y - x, by simp [RingHom.mem_ker, hy, hx]⟩
  have h : defect hg s y hy = defect hg s x hx + toKerPi I hI v := by
    refine Subtype.ext (funext fun i ↦ ?_)
    change Ideal.Quotient.mk (I i) y - g' i s =
      Ideal.Quotient.mk (I i) x - g' i s + Ideal.Quotient.mk (I i) (y - x)
    rw [map_sub]
    ring
  rw [h, map_add, hr, Submodule.coe_add]
  ring

end

/-- Let `𝔪 * ker p = 0`, and let `I_i` be ideals with intersection zero in `ker p`. A lift along `p`
exists if lifts along all `B ⧸ I_i → C` exist. -/
private theorem HasLift.of_family [IsLocalRing B] (hp : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) (hm : maximalIdeal B * RingHom.ker p = ⊥) {ι : Type*}
    (I : ι → Ideal B) (hI : ∀ i, I i ≤ RingHom.ker p)
    (hinj : ∀ x ∈ RingHom.ker p, (∀ i, x ∈ I i) → x = 0) (h : g.comp φ = p.comp f)
    (H : ∀ i, HasLift φ (desc (hI i)) ((Ideal.Quotient.mk (I i)).comp f) g) :
    HasLift φ p f g := by
  have hk' (x y : B) (hx : p x = 0) (hy : p y = 0) : x * y = 0 := by
    simpa [← pow_two, hk] using Ideal.mul_mem_mul (I := RingHom.ker p) (J := RingHom.ker p) hx hy
  choose g' hφ hg using H
  obtain ⟨r, hr⟩ := exists_retraction_toKerPi hm I hI hinj
  choose b hb using fun s ↦ hp (g s)
  let G (s : S) : B := b s - r (defect hg s (b s) (hb s))
  have hG {s : S} {x : B} (hx : p x = g s) : G s = x - r (defect hg s x hx) :=
    sub_defect_eq hg r hr hx (hb s)
  have hG₀ {s : S} {x : B} (hx : p x = g s) (h : ∀ i, g' i s = Ideal.Quotient.mk (I i) x) :
      G s = x := by
    simp [hG hx, defect_eq_zero hg hx h]
  refine ⟨{
    toFun := G
    map_one' := hG₀ (by simp) (by simp)
    map_mul' s t := ?_
    map_zero' := hG₀ (by simp) (by simp)
    map_add' s t := ?_ }, RingHom.ext fun r ↦ ?_, RingHom.ext fun s ↦ ?_⟩
  · have h0 := hk' _ _ (r (defect hg s _ (hb s))).2 (r (defect hg t _ (hb t))).2
    rw [hG (s := s * t) (x := b s * b t) (by simp [hb]), defect_mul hg hk' (hb s) (hb t)]
    simp only [G, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
    linear_combination -h0
  · rw [hG (s := s + t) (x := b s + b t) (by simp [hb]), defect_add hg (hb s) (hb t),
      map_add, Submodule.coe_add]
    ring
  · exact hG₀ (RingHom.congr_fun h r).symm fun i ↦ RingHom.congr_fun (hφ i) r
  · exact (map_sub p _ _).trans
      ((congrArg₂ _ (hb s) (r (defect hg s _ (hb s))).2).trans (sub_zero _))

/-- If no ideal lies strictly between `I` and `ker p`, the kernel of `B ⧸ I → C` is simple. -/
private theorem isSimpleModule_ker_desc {I : Ideal B} (hI : I ⋖ RingHom.ker p) :
    IsSimpleModule (B ⧸ I) (RingHom.ker (desc hI.le)) := by
  have hm (J : Ideal (B ⧸ I)) : (J.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) = J :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective J
  have hk : (RingHom.ker (desc hI.le)).comap (Ideal.Quotient.mk I) = RingHom.ker p := rfl
  refine isSimpleModule_iff_isAtom.2 ⟨fun h ↦ hI.ne' ?_, fun J hJ ↦ ?_⟩
  · rw [← hk, h, ← RingHom.ker, Ideal.mk_ker]
  · have hIJ : I ≤ Ideal.comap (Ideal.Quotient.mk I) J := fun x hx ↦ by
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    obtain h | h := hI.eq_or_eq hIJ (Ideal.comap_mono hJ.le)
    · rw [← hm J, h, Ideal.map_quotient_self]
    · exact absurd ((hm J).symm.trans ((congrArg _ (h.trans hk.symm)).trans (hm _))) hJ.ne

/-- An element of a semisimple ideal that lies in all maximal subideals is zero. -/
private theorem eq_zero_of_forall_covBy {J : Ideal B} [IsSemisimpleModule B J] {x : B} (hx : x ∈ J)
    (h : ∀ I : Ideal B, I ⋖ J → x ∈ I) : x = 0 := by
  have hj : (⟨x, hx⟩ : J) ∈ Module.jacobson B J := by
    refine Submodule.mem_sInf.2 fun K hK ↦ ?_
    have hc : IsCoatom (J.mapIic K) := (OrderIso.isCoatom_iff _ _).2 hK
    obtain ⟨y, hy, hyx⟩ := h _ (Set.Iic.isCoatom_iff.1 hc)
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  rw [IsSemisimpleModule.jacobson_eq_bot] at hj
  exact congrArg Subtype.val ((Submodule.mem_bot B).1 hj)

/-- The quotient map by a simple ideal is a small extension if the quotient is Artinian. -/
private theorem isSmallExtension_mk [IsLocalRing B] (J : Ideal B) [IsLocalRing (B ⧸ J)]
    [IsArtinianRing (B ⧸ J)] [IsSimpleModule B J] :
    IsSmallExtension (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
  have : IsArtinian B (B ⧸ J) := isArtinian_of_surjective_algebraMap (S := B) (R := B ⧸ J)
    Ideal.Quotient.mk_surjective
  have : IsArtinianRing B := (isArtinian_iff_submodule_quotient J).2 ⟨inferInstance, this⟩
  refine ⟨‹_›, ‹_›, ‹_›, ‹_›, Ideal.Quotient.mk_surjective, ?_⟩
  change Module.length B (RingHom.ker (Ideal.Quotient.mk J)) = 1
  rw [Ideal.mk_ker]
  exact Module.length_eq_one B J

variable [IsLocalRing S] [IsLocalHom φ] {n : ℕ}

/-- Lifts along `p` exist if `S → C` is surjective and `𝔪 * ker p = 0`. -/
private theorem LiftsLocalSmallExtension.hasLift_of_surjective (hφ : LiftsLocalSmallExtension.{u} φ)
    [IsNoetherianRing S] [IsLocalRing B] [IsLocalRing C] (hp : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) (hm : maximalIdeal B * RingHom.ker p = ⊥)
    (hg : Function.Surjective g) (h0 : 0 < n) (hn : maximalIdeal S ^ n ≤ RingHom.ker g)
    (h : g.comp φ = p.comp f) : HasLift φ p f g := by
  have : IsSemisimpleModule B (RingHom.ker p) := isSemisimpleModule_of_smul_eq_zero fun a ha x ↦
    Subtype.ext (by simpa [hm] using Ideal.mul_mem_mul ha x.2)
  have : IsNoetherianRing C := isNoetherianRing_of_surjective S C g hg
  have hC : maximalIdeal C ^ n = ⊥ := by
    rw [← map_maximalIdeal_of_surjective g hg, ← Ideal.map_pow]
    exact le_bot_iff.1 (Ideal.map_le_iff_le_comap.2 hn)
  have : IsArtinianRing C := (isArtinianRing_iff_isNilpotent_maximalIdeal C).2 ⟨n, hC⟩
  refine .of_family hp hk hm (ι := {I : Ideal B // I ⋖ RingHom.ker p}) (fun I ↦ I.1)
    (fun I ↦ I.2.le) (fun x hx H ↦ eq_zero_of_forall_covBy hx fun I hI ↦ H ⟨I, hI⟩) h
    fun ⟨I, hI⟩ ↦ ?_
  have hq : Function.Surjective (desc hI.le) := fun c ↦ (hp c).imp' (Ideal.Quotient.mk I) fun _ ↦ id
  have hs : RingHom.ker (desc hI.le) ^ 2 = ⊥ := by
    have : RingHom.ker (desc hI.le) = (RingHom.ker p).map (Ideal.Quotient.mk I) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    rw [this, ← Ideal.map_pow, hk, Ideal.map_bot]
  refine .of_quotient hq hs hg h0 hn h fun {_ _} hN ↦ ?_
  have : IsSimpleModule (B ⧸ I) (RingHom.ker (desc hI.le)) := isSimpleModule_ker_desc hI
  have : IsArtinianRing ((B ⧸ I) ⧸ RingHom.ker (desc hI.le)) :=
    (RingHom.quotientKerEquivOfSurjective hq).symm.isArtinianRing
  exact hφ (B ⧸ I) _ hs hN (isSmallExtension_mk _)

/-- Lifts along `p` exist if `nil(B) * ker p = 0`. -/
private theorem LiftsLocalSmallExtension.hasLift_of_nilradical_mul
    (hφ : LiftsLocalSmallExtension.{u} φ) [IsNoetherianRing S] (hp : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) (hm : nilradical B * RingHom.ker p = ⊥)
    (h0 : 0 < n) (hn : maximalIdeal S ^ n ≤ RingHom.ker g) (h : g.comp φ = p.comp f) :
    HasLift φ p f g := by
  obtain hC | hC := subsingleton_or_nontrivial C
  · refine .of_injective hp ((injective_iff_map_eq_zero p).2 fun x _ ↦ ?_) h
    have h1 : (1 : B) * 1 ∈ RingHom.ker p ^ 2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [hk, mul_one] at h1
    rw [← mul_one x, (Submodule.mem_bot B).1 h1, mul_zero]
  refine .of_range hp h fun P q f' hq hqp hf' ↦ ?_
  have hqk (x) (hx : x ∈ RingHom.ker q) : (x : B) ∈ RingHom.ker p := (hqp x).symm.trans congr($hx)
  have : IsLocalRing g.range := .of_surjective' _ g.rangeRestrict_surjective
  have hk' : RingHom.ker q ^ 2 = ⊥ := by
    rw [pow_two] at hk ⊢
    exact mul_eq_bot_of_forall_mem hk hqk hqk
  have : IsLocalRing P := isLocalRing_of_sq_ker hq hk'
  have hn' : maximalIdeal S ^ n ≤ RingHom.ker g.rangeRestrict := fun s hs ↦ Subtype.ext (hn hs)
  have hP := maximalIdeal_pow_eq_bot hq hk' g.rangeRestrict_surjective hn'
  refine hφ.hasLift_of_surjective hq hk' (mul_eq_bot_of_forall_mem hm (fun x hx ↦ ⟨n * 2, ?_⟩) hqk)
    g.rangeRestrict_surjective h0 hn' hf'
  have hx' := Ideal.pow_mem_pow hx (n * 2)
  rw [hP] at hx'
  exact congrArg Subtype.val ((Submodule.mem_bot P).1 hx')

end

/-- Lifts along a surjection `p : B → C` with a kernel of square zero exist if a power of the
nilradical of `B` annihilates the kernel. -/
private theorem LiftsLocalSmallExtension.hasLift {R : Type v} {S : Type w} [CommRing R]
    [IsLocalRing R] [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {φ : R →+* S} [IsLocalHom φ]
    (hφ : LiftsLocalSmallExtension.{u} φ) (k : ℕ) {B C : Type u} [CommRing B] [CommRing C]
    {p : B →+* C} {f : R →+* B} {g : S →+* C} {n : ℕ} (hp : Function.Surjective p)
    (hk : RingHom.ker p ^ 2 = ⊥) (hm : nilradical B ^ k * RingHom.ker p = ⊥)
    (h0 : 0 < n) (hn : maximalIdeal S ^ n ≤ RingHom.ker g) (h : g.comp φ = p.comp f) :
    HasLift φ p f g := by
  induction k generalizing C n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Ideal.top_mul] at hm
    exact .of_injective hp ((RingHom.injective_iff_ker_eq_bot p).2 hm) h
  | succ k ih =>
    let I := nilradical B * RingHom.ker p
    have hI : I ≤ RingHom.ker p := Ideal.mul_le_right
    have hq : Function.Surjective (desc hI) := fun c ↦ (hp c).imp' (Ideal.Quotient.mk I) fun _ ↦ id
    have hd : RingHom.ker (desc hI) = (RingHom.ker p).map (Ideal.Quotient.mk I) :=
      (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm
    have hs : RingHom.ker (desc hI) ^ 2 = ⊥ := by rw [hd, ← Ideal.map_pow, hk, Ideal.map_bot]
    have hN : nilradical (B ⧸ I) ≤ (nilradical B).map (Ideal.Quotient.mk I) := fun x ⟨m, hx⟩ ↦ by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨l, hl⟩ : b ^ m ∈ nilradical B :=
        Ideal.mul_le_left (Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow _ b m).trans hx))
      exact Ideal.mem_map_of_mem _ ⟨m * l, (pow_mul b m l).trans hl⟩
    have hm' : nilradical (B ⧸ I) * RingHom.ker (desc hI) = ⊥ := by
      refine le_bot_iff.1 ((Ideal.mul_mono_left hN).trans ?_)
      rw [hd, ← Ideal.map_mul, Ideal.map_quotient_self]
    obtain ⟨g₁, h₁, h₂⟩ := hφ.hasLift_of_nilradical_mul (f := (Ideal.Quotient.mk I).comp f)
      hq hs hm' h0 hn h
    obtain ⟨g₂, h₃, h₄⟩ := ih (g := g₁) Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact le_bot_iff.1 ((Ideal.pow_right_mono hI 2).trans hk.le))
      (by rwa [Ideal.mk_ker, ← mul_assoc, ← pow_succ]) (Nat.mul_pos h0 two_pos)
      (RingHom.pow_le_ker_of_comp_eq hs hn h₂) h₁
    exact ⟨g₂, h₃, RingHom.ext fun s ↦ (congrArg (desc hI) (RingHom.congr_fun h₄ s)).trans
      (RingHom.congr_fun h₂ s)⟩

/-- A local homomorphism of local rings is formally smooth for the topologies of the maximal ideals
if and only if lifts exist along the quotients by ideals of square zero of local rings with
nilpotent maximal ideal, for homomorphisms that are isomorphisms on residue fields. If the target is
Noetherian, small extensions suffice. -/
@[stacks 0DYG, ega "0 22.1.4", sga "1 III 2.2" "(iv ter)", sga "1 III 2.1" "(i) ⇔ (iv bis)"]
theorem formallySmoothAdic_iff_liftsLocalSquareZero
    {R : Type v} {S : Type w} [CommRing R] [IsLocalRing R]
    [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] :
    (FormallySmoothAdic.{u, v, w} φ ↔ LiftsLocalSquareZero.{u, v, w} φ) ∧
      (IsNoetherianRing S →
        (FormallySmoothAdic.{u, v, w} φ ↔ LiftsLocalSmallExtension.{u, v, w} φ)) := by
  refine ⟨⟨fun h ↦ h.liftsLocalSquareZero, fun h ↦ h.formallySmoothAdic⟩,
    fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · exact fun A _ _ J _ hJ hA _ f _ g _ ↦ h.liftsLocalSquareZero A J hJ hA f g
  · refine LiftsLocalSquareZero.formallySmoothAdic fun A _ _ J _ hJ ⟨n, h0, hA⟩ f _ g _ hg _ ↦ ?_
    have hN : nilradical A ^ n = ⊥ :=
      le_bot_iff.1 ((Ideal.pow_right_mono (nilradical_le_prime _) n).trans hA.le)
    have hS := pow_le_ker_of_pow_eq_bot J hA g
    obtain ⟨g', h₁, h₂⟩ := h.hasLift n Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
      (by rw [hN, Ideal.bot_mul]) h0 hS hg
    have : IsLocalHom ((Ideal.Quotient.mk J).comp g') := h₂ ▸ inferInstance
    exact ⟨g', isLocalHom_of_comp g' (Ideal.Quotient.mk J), h₁, h₂⟩

end InfinitesimalLifting
