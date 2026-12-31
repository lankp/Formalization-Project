/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Injective.lean
StacksFrontier/Algebra/Module/InjectiveHull/Basic/IndecomposableInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Injective
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Small
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective modules over Noetherian rings

An injective module over a Noetherian ring satisfies Baer's criterion, also when the ring is not
small for the universe of the module. So direct sums of injective modules are injective, and so is
the submodule of the elements that a power of an ideal kills.

## Main results

* `Module.Baer.of_isNoetherianRing`: an injective module over a Noetherian ring satisfies Baer's
  criterion.
* `Module.directSum_injective`: a direct sum of injective modules is injective.
* `Module.injective_primaryComponent`: the elements that a power of an ideal kills form an injective
  module.

## References

* [Stacks Project, Tag 08XV](https://stacks.math.columbia.edu/tag/08XV)
* [Stacks Project, Tag 08XW](https://stacks.math.columbia.edu/tag/08XW)
-/

@[expose] public section

open scoped DirectSum

universe u v w

namespace Module

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- If `A ⧸ J` is small, then so is `A ⧸ J ^ n`. -/
private theorem small_quotient_pow (J : Ideal A) [Small.{v} (A ⧸ J)] (n : ℕ) :
    Small.{v} (A ⧸ J ^ n) := by
  induction n with
  | zero =>
    have : Subsingleton (A ⧸ J ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]; infer_instance
    infer_instance
  | succ n ih =>
    let K : Submodule A A := J ^ n
    let H : Submodule A A := J ^ (n + 1)
    have hHK : H ≤ K := Ideal.pow_le_pow_right n.le_succ
    have : Small.{v} (K ⧸ J • (⊤ : Submodule A K)) := Module.Finite.small (A ⧸ J) _
    let f : (K ⧸ J • (⊤ : Submodule A K)) →ₗ[A] K.map H.mkQ :=
      Submodule.liftQ _ (H.mkQ.submoduleMap K) (Submodule.smul_le.mpr fun a ha x _ ↦ by
        refine Subtype.ext ((Submodule.Quotient.mk_eq_zero H).mpr ?_)
        change a * (x : A) ∈ J ^ (n + 1)
        rw [pow_succ']
        exact Ideal.mul_mem_mul ha x.2)
    have hf : Function.Surjective f := fun y ↦ by
      obtain ⟨x, rfl⟩ := H.mkQ.submoduleMap_surjective K y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
    have := small_of_surjective hf
    have : Small.{v} ((A ⧸ H) ⧸ K.map H.mkQ) :=
      small_map (Submodule.quotientQuotientEquivQuotient H K hHK).toEquiv
    have : Small.{v} ((A ⧸ H) ⧸ (K.map H.mkQ).toAddSubgroup) :=
      ‹Small.{v} ((A ⧸ H) ⧸ K.map H.mkQ)›
    have : Small.{v} (K.map H.mkQ).toAddSubgroup := ‹Small.{v} (K.map H.mkQ)›
    exact small_map (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      (s := (K.map H.mkQ).toAddSubgroup))

/-- By the Artin–Rees lemma, a linear map from an ideal whose values are killed by a power of `J`
vanishes on the elements that lie in a large power of `J`. -/
private theorem exists_pow_inf_le_ker {E : Type v} [AddCommGroup E] [Module A E] {I : Ideal A}
    (g : I →ₗ[A] E) {J : Ideal A} {k : ℕ} (hk : ∀ a ∈ J ^ k, ∀ x, a • g x = 0) :
    ∃ n, ∀ x : I, (x : A) ∈ J ^ n → g x = 0 := by
  obtain ⟨m, hm⟩ := (J ^ k).exists_pow_inf_eq_pow_smul (I : Submodule A A)
  refine ⟨k * (m + 1), fun x hx ↦ ?_⟩
  have hle : J ^ k • (I : Submodule A A) ≤ (LinearMap.ker g).map I.subtype :=
    Submodule.smul_le.mpr fun a ha y hy ↦ ⟨a • ⟨y, hy⟩, (map_smul g a _).trans (hk a ha _), rfl⟩
  have hx' : (x : A) ∈ (J ^ k) ^ (m + 1) • (⊤ : Submodule A A) ⊓ I :=
    ⟨by simpa [← pow_mul] using hx, x.2⟩
  rw [hm _ m.le_succ, show m + 1 - m = 1 by lia, pow_one] at hx'
  obtain ⟨z, hz, hzx⟩ := hle (Submodule.smul_mono le_rfl inf_le_right hx')
  exact Subtype.ext hzx ▸ hz

/-- The quotient of `A` by the annihilator of `E` is small: it embeds into the endomorphisms of `E`.
-/
private theorem small_quotient_annihilator (A : Type u) [CommRing A] (E : Type v) [AddCommGroup E]
    [Module A E] : Small.{v} (A ⧸ Module.annihilator A E) :=
  small_map (RingHom.quotientKerEquivRange (Module.toAddMonoidEnd A E)).toEquiv

/-- A linear map into an injective module extends along an injective map into a small module. -/
private theorem Injective.exists_comp_eq_of_small {A : Type u} [Ring A] {E : Type v}
    [AddCommGroup E] [Module A E] [Module.Injective A E] {M N : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Small.{v} N] (f : M →ₗ[A] N) (hf : Function.Injective f)
    (g : M →ₗ[A] E) :
    ∃ h : N →ₗ[A] E, h ∘ₗ f = g := by
  have : Small.{v} M := small_of_injective hf
  obtain ⟨h, hh⟩ := Module.Injective.out (Q := E)
    ((Shrink.linearEquiv A N).symm.toLinearMap ∘ₗ f ∘ₗ (Shrink.linearEquiv A M).toLinearMap)
    ((Shrink.linearEquiv A N).symm.injective.comp (hf.comp (Shrink.linearEquiv A M).injective))
    (g ∘ₗ (Shrink.linearEquiv A M).toLinearMap)
  exact ⟨h ∘ₗ (Shrink.linearEquiv A N).symm.toLinearMap, LinearMap.ext fun x ↦ by
    simpa using hh ((Shrink.linearEquiv A M).symm x)⟩

/-- If linear maps into `E` extend from the submodules of `A ⧸ J`, then a linear map from an ideal
to `E` that vanishes on the elements of `J` extends to `A ⧸ J`. -/
private theorem exists_extension_quotient {A : Type u} [CommRing A] {E : Type v} [AddCommGroup E]
    [Module A E] {I J : Ideal A}
    (hE : ∀ (N : Submodule A (A ⧸ J)) (g : N →ₗ[A] E), ∃ h : A ⧸ J →ₗ[A] E, h ∘ₗ N.subtype = g)
    (g : I →ₗ[A] E) (hg : ∀ x : I, (x : A) ∈ J → g x = 0) :
    ∃ h : A ⧸ J →ₗ[A] E, ∀ x : I, h (Submodule.mkQ J x) = g x := by
  let f : I →ₗ[A] A ⧸ J := (Submodule.mkQ J).comp I.subtype
  have hf : LinearMap.ker f ≤ LinearMap.ker g := fun x hx ↦
    hg x ((Submodule.Quotient.mk_eq_zero J).mp hx)
  obtain ⟨h, hh⟩ := hE (LinearMap.range f)
    ((LinearMap.ker f).liftQ g hf ∘ₗ f.quotKerEquivRange.symm.toLinearMap)
  refine ⟨h, fun x ↦ (LinearMap.congr_fun hh (f.rangeRestrict x)).trans ?_⟩
  have : f.quotKerEquivRange.symm (f.rangeRestrict x) = Submodule.Quotient.mk x :=
    f.quotKerEquivRange.symm_apply_eq.mpr rfl
  simp [this]

/-- An injective module over a Noetherian ring satisfies Baer's criterion, whatever the universe of
the ring is. -/
theorem Baer.of_isNoetherianRing (E : Type v) [AddCommGroup E] [Module A E] [Module.Injective A E] :
    Module.Baer A E := fun I g ↦ by
  have := small_quotient_annihilator A E
  obtain ⟨n, hn⟩ := exists_pow_inf_le_ker (J := Module.annihilator A E) (k := 1) g fun a ha x ↦ by
    rw [pow_one] at ha
    exact Module.mem_annihilator.mp ha _
  have := small_quotient_pow (Module.annihilator A E) n
  obtain ⟨h, hh⟩ := exists_extension_quotient (J := Module.annihilator A E ^ n)
    (fun N ↦ Injective.exists_comp_eq_of_small N.subtype N.subtype_injective) g hn
  exact ⟨h ∘ₗ Submodule.mkQ _, fun x hx ↦ hh ⟨x, hx⟩⟩

/-- If each value of a linear map from a finite module lies in a member of a directed family of
submodules, then one member contains all values. -/
private theorem exists_forall_mem_of_directed {R M N ι : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N] [Nonempty ι] (g : M →ₗ[R] N)
    {F : ι → Submodule R N} (hF : Directed (· ≤ ·) F) (h : ∀ x, ∃ i, g x ∈ F i) :
    ∃ i, ∀ x, g x ∈ F i := by
  classical
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := R) (M := M)
  choose i hi using h
  obtain ⟨j, hj⟩ := hF.finset_le (T.image i)
  have hle : (⊤ : Submodule R M) ≤ (F j).comap g := hT ▸ Submodule.span_le.mpr fun x hx ↦
    hj _ (Finset.mem_image_of_mem i hx) (hi x)
  exact ⟨j, fun x ↦ hle trivial⟩

/-- A direct sum of injective modules over a Noetherian ring is injective. -/
@[stacks 08XV]
theorem directSum_injective
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    {ι : Type v} (M : ι → Type (max v w)) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] [∀ i, Module.Injective R (M i)] : Module.Injective R (⨁ i, M i) := by
  refine Baer.injective fun I g ↦ ?_
  classical
  let F (S : Finset ι) : Submodule R (⨁ i, M i) :=
    ⨅ i ∉ S, LinearMap.ker (DirectSum.component R ι M i)
  have hF : Monotone F := fun S T hST ↦ le_iInf₂ fun i hi ↦ iInf₂_le i fun h ↦ hi (hST h)
  obtain ⟨S, hS⟩ := exists_forall_mem_of_directed g hF.directed_le fun x ↦
    ⟨DFinsupp.support (g x), by
      simp only [F, Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun i hi ↦ DFinsupp.notMem_support_iff.mp hi⟩
  choose h hh using fun i ↦
    Baer.of_isNoetherianRing (A := R) (M i) I (DirectSum.component R ι M i ∘ₗ g)
  refine ⟨∑ i ∈ S, DirectSum.lof R ι M i ∘ₗ h i, fun x hx ↦ DirectSum.ext_component R fun j ↦ ?_⟩
  have hj := hS ⟨x, hx⟩
  simp only [F, Submodule.mem_iInf, LinearMap.mem_ker] at hj
  simp only [LinearMap.sum_apply, map_sum, LinearMap.comp_apply, DirectSum.component.of]
  by_cases hjS : j ∈ S
  · simpa [hjS] using hh j x hx
  · simp [hjS, hj]

/-- The elements of an injective module over a Noetherian ring that a power of the ideal `J` kills
form an injective module. -/
@[stacks 08XW "part (2)", sga "2 IV 2.2"]
theorem injective_primaryComponent (E : Type v) [AddCommGroup E] [Module A E]
    [Module.Injective A E] (J : Ideal A) : Module.Injective A (Ideal.primaryComponent E J) := by
  refine Baer.injective fun I g ↦ ?_
  obtain ⟨k, hk⟩ := exists_forall_mem_of_directed ((Ideal.primaryComponent E J).subtype ∘ₗ g)
    (F := fun n ↦ Submodule.torsionBySet A E ↑(J ^ n))
    (Monotone.directed_le fun m n h ↦ Submodule.torsionBySet_le_torsionBySet_of_subset
      (Ideal.pow_le_pow_right h)) fun x ↦ (Ideal.primaryComponent_mem ..).mp (g x).2
  obtain ⟨n, hn⟩ := exists_pow_inf_le_ker (J := J) (k := k) g fun a ha x ↦
    Subtype.ext ((Submodule.mem_torsionBySet_iff ..).mp (hk x) ⟨a, ha⟩)
  obtain ⟨h, hh⟩ := exists_extension_quotient (J := J ^ n) (fun N ↦
    (Baer.of_isNoetherianRing (A := A) E).extension_property N.subtype N.subtype_injective)
    ((Ideal.primaryComponent E J).subtype ∘ₗ g) fun x hx ↦ by simp [hn x hx]
  refine ⟨(h ∘ₗ Submodule.mkQ (J ^ n)).codRestrict _ fun a ↦
    (Ideal.primaryComponent_mem ..).mpr ⟨n, (Submodule.mem_torsionBySet_iff ..).mpr ?_⟩,
    fun x hx ↦ Subtype.ext (hh ⟨x, hx⟩)⟩
  rintro ⟨b, hb⟩
  change b • h (Submodule.mkQ (J ^ n) a) = 0
  rw [← map_smul, ← map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr, map_zero]
  exact Ideal.mul_mem_right _ _ hb

/-- The elements of an injective module over a Noetherian ring that a power of `f` kills form an
injective module. -/
@[stacks 08XW "part (1)", sga "2 IV 2.2" "principal ideal case"]
theorem injective_iSup_torsionBy_pow (E : Type v) [AddCommGroup E] [Module A E]
    [Module.Injective A E] (f : A) :
    Module.Injective A (⨆ n : ℕ, Submodule.torsionBy A E (f ^ n) : Submodule A E) := by
  have h : (⨆ n : ℕ, Submodule.torsionBy A E (f ^ n)) = Ideal.primaryComponent E (.span {f}) := by
    simp [Ideal.primaryComponent, Ideal.span_singleton_pow]
  exact h ▸ injective_primaryComponent E _
end Module
