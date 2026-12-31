/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Basic/IndecomposableInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence

/-!
# Indecomposable injective modules

An indecomposable injective module `E` is an injective hull of each of its nonzero submodules. Its
endomorphism ring is local. The ring elements that kill a nonzero element of `E` form a prime ideal
`p`, and over a Noetherian ring `E` is an injective hull of the residue field of `p`.

## Main results

* `Module.Subobject.isInjectiveHull_arrow_of_indecomposable`: `E` is an injective hull of each of
  its nonzero submodules.
* `Module.endomorphismRing_isLocalRing`: the endomorphism ring of `E` is local.
* `Module.exists_prime_eq_zeroDivisorsOn`: the ring elements that kill a nonzero element of `E` form
  a prime ideal.
* `Module.exists_isInjectiveHull_residueField_of_indecomposable`: over a Noetherian ring, `E` is an
  injective hull of a residue field.

## References

* [Stacks Project, Tag 08Y7](https://stacks.math.columbia.edu/tag/08Y7)
* [Stacks Project, Tag 08Y9](https://stacks.math.columbia.edu/tag/08Y9)
-/

@[expose] public section

open CategoryTheory

universe u v

namespace Module

/-- A nonzero submodule of an indecomposable injective module is essential. -/
private theorem exists_smul_mem_of_indecomposable {R : Type u} [Ring R] {E : ModuleCat.{v} R}
    [CategoryTheory.Injective E] (hE : Indecomposable E) {A : Submodule R E} (hA : A ≠ ⊥) (x : E)
    (hx : x ≠ 0) : ∃ r : R, r • x ∈ A ∧ r • x ≠ 0 := by
  have := injective_module_of_injective_object R E
  obtain ⟨C, hAC, hess, _⟩ := exists_injective_essential_extension A
  obtain ⟨r, hr⟩ := Module.Injective.out C.subtype C.subtype_injective LinearMap.id
  let e := (Submodule.prodEquivOfIsCompl C _ (LinearMap.isCompl_of_proj hr)).symm.toModuleIso ≪≫
    (ModuleCat.biprodIsoProd (.of R C) (.of R (LinearMap.ker r))).symm
  have hC : C = ⊤ := by
    rcases hE.2 _ _ e with h | h <;> rw [ModuleCat.isZero_iff_subsingleton] at h
    · exact (hA (le_bot_iff.mp (hAC.trans (Submodule.subsingleton_iff_eq_bot.mp h).le))).elim
    · rw [← sup_bot_eq C, ← Submodule.subsingleton_iff_eq_bot.mp h]
      exact (LinearMap.isCompl_of_proj hr).sup_eq_top
  exact hess ⟨x, hC ▸ Submodule.mem_top⟩ (by simpa using hx)

/-- An indecomposable injective module is an injective hull of each of its nonzero submodules. -/
@[stacks 08Y7 "injective_hull"]
lemma Subobject.isInjectiveHull_arrow_of_indecomposable
    (R : Type u) [Ring R] (E : ModuleCat.{v} R) [CategoryTheory.Injective E]
    (hE : Indecomposable E) (M : Subobject E) (hM : M ≠ ⊥) :
    IsInjectiveHull M.arrow := by
  refine ⟨inferInstance, (isEssentialMono_iff_exists_smul_mem_range _).mpr
    (exists_smul_mem_of_indecomposable hE fun h ↦ hM ?_)⟩
  rw [← Subobject.mk_arrow M, Subobject.mk_eq_bot_iff_zero]
  exact ModuleCat.hom_ext (LinearMap.range_eq_bot.mp h)

/-- Two nonzero submodules of an indecomposable injective module have a nonzero intersection. -/
@[stacks 08Y7 "nonzero_intersection"]
lemma Subobject.inf_ne_bot_of_indecomposable_injective (R : Type u) [Ring R]
    (E : ModuleCat.{v} R) [CategoryTheory.Injective E] (hE : Indecomposable E)
    (A B : Subobject E) (hA : A ≠ ⊥) (hB : B ≠ ⊥) : A ⊓ B ≠ ⊥ := by
  simpa [inf_comm] using (Subobject.isInjectiveHull_arrow_of_indecomposable R E hE A hA).2 B hB

/-- An indecomposable module is nontrivial. -/
private theorem nontrivial_of_indecomposable {R : Type u} [Ring R] {E : ModuleCat.{v} R}
    (hE : Indecomposable E) : Nontrivial E :=
  not_subsingleton_iff_nontrivial.mp fun _ ↦ hE.1 (ModuleCat.isZero_of_subsingleton _)

section Endomorphisms

variable {R : Type u} {E : Type v} [CommRing R] [AddCommGroup E] [Module R E]
    [Module.Injective R E] (hE : Indecomposable (ModuleCat.of R E))
include hE

/-- Two nonzero submodules of an indecomposable injective module have a common nonzero element. -/
private theorem exists_mem_ne_zero_of_indecomposable {A B : Submodule R E} (hA : A ≠ ⊥)
    (hB : B ≠ ⊥) : ∃ x ∈ A, x ∈ B ∧ x ≠ 0 := by
  have := injective_object_of_injective_module R E
  obtain ⟨x, hx, hx0⟩ := B.ne_bot_iff.mp hB
  obtain ⟨r, hr, hr0⟩ := exists_smul_mem_of_indecomposable hE hA x hx0
  exact ⟨_, hr, B.smul_mem r hx, hr0⟩

/-- An endomorphism of an indecomposable injective module is invertible if and only if its kernel is
zero. -/
private theorem isUnit_end_iff (f : Module.End R E) : IsUnit f ↔ LinearMap.ker f = ⊥ := by
  rw [LinearMap.ker_eq_bot, Module.End.isUnit_iff]
  refine ⟨fun h ↦ h.1, fun hf ↦ ⟨hf, fun x ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := Module.Injective.out f hf LinearMap.id
  have := nontrivial_of_indecomposable hE
  have hrange : LinearMap.range f ≠ ⊥ := fun h ↦ by
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    exact hy (hf (by simp [LinearMap.range_eq_bot.mp h]))
  have hker : LinearMap.ker g = ⊥ := by
    by_contra h
    obtain ⟨_, ⟨y, rfl⟩, hy, hy0⟩ := exists_mem_ne_zero_of_indecomposable hE hrange h
    exact hy0 (by rw [show y = 0 from (hg y).symm.trans hy, map_zero])
  exact ⟨g x, LinearMap.ker_eq_bot.mp hker (hg (g x))⟩

/-- The endomorphisms of an indecomposable injective module with nonzero kernel form a two-sided
ideal, which is maximal, and the other endomorphisms are invertible. -/
@[stacks 08Y7 "endomorphism_ring_local"]
theorem exists_maximalIdeal_endomorphismRing :
    ∃ I : Ideal (Module.End R E), I.IsTwoSided ∧ I.IsMaximal ∧
      (∀ φ : Module.End R E, φ ∈ I ↔ LinearMap.ker φ ≠ ⊥) ∧
      (∀ φ : Module.End R E, φ ∉ I → IsUnit φ) := by
  have := nontrivial_of_indecomposable hE
  let I : Ideal (Module.End R E) :=
    { carrier := {φ | LinearMap.ker φ ≠ ⊥}
      zero_mem' := by simp
      add_mem' := fun {f g} hf hg ↦ by
        obtain ⟨x, hx, hx', h0⟩ := exists_mem_ne_zero_of_indecomposable hE hf hg
        exact (Submodule.ne_bot_iff _).mpr ⟨x, by
          rw [LinearMap.mem_ker, LinearMap.add_apply, hx, hx', add_zero], h0⟩
      smul_mem' := fun a f hf h ↦ hf (eq_bot_mono (LinearMap.ker_le_ker_comp f a) h) }
  have hunit (φ : Module.End R E) (hφ : φ ∉ I) : IsUnit φ :=
    (isUnit_end_iff hE φ).mpr (not_not.mp hφ)
  refine ⟨I, ⟨fun {f} a hf h ↦ hf ?_⟩, Ideal.isMaximal_def.mpr ⟨?_, fun J hJ ↦ ?_⟩,
    fun _ ↦ Iff.rfl, hunit⟩
  · have ha : IsUnit a := (isUnit_end_iff hE a).mpr (eq_bot_mono (LinearMap.ker_le_ker_comp a f) h)
    exact (isUnit_end_iff hE f).mp ((IsUnit.mul_right_iff ha).mp ((isUnit_end_iff hE _).mpr h))
  · exact fun h ↦ (h ▸ Submodule.mem_top : (1 : Module.End R E) ∈ I) LinearMap.ker_id
  · obtain ⟨φ, hφ, hφI⟩ := Set.exists_of_ssubset hJ
    exact Ideal.eq_top_of_isUnit_mem J hφ (hunit φ hφI)

/-- The endomorphism ring of an indecomposable injective module is local. It need not be
commutative. -/
@[stacks 08Y7 "endomorphism_ring_local"]
theorem endomorphismRing_isLocalRing : IsLocalRing (Module.End R E) := by
  have := nontrivial_of_indecomposable hE
  obtain ⟨I, -, hI, hker, -⟩ := exists_maximalIdeal_endomorphismRing hE
  refine .of_nonunits_add fun f g hf hg ↦ ?_
  simp only [mem_nonunits_iff, isUnit_end_iff hE, ← hker] at hf hg ⊢
  exact I.add_mem hf hg

end Endomorphisms

/-- The ring elements that kill a nonzero element of an indecomposable injective module form a prime
ideal. -/
@[stacks 08Y7 "zero_divisors_prime"]
theorem exists_prime_eq_zeroDivisorsOn {R : Type u} [CommRing R]
    (E : ModuleCat.{v} R) [CategoryTheory.Injective E] (hE : Indecomposable E) :
    ∃ p : Ideal R, p.IsPrime ∧ (p : Set R) = {r : R | ∃ m : E, m ≠ 0 ∧ r • m = 0} := by
  have := nontrivial_of_indecomposable hE
  let p : Ideal R :=
    { carrier := {r | ∃ m : E, m ≠ 0 ∧ r • m = 0}
      zero_mem' := (exists_ne (0 : E)).imp fun m hm ↦ ⟨hm, zero_smul R m⟩
      add_mem' := by
        rintro r s ⟨m, hm, hr⟩ ⟨n, hn, hs⟩
        obtain ⟨t, ht, ht0⟩ := exists_smul_mem_of_indecomposable hE
          (A := Submodule.torsionBy R E s) ((Submodule.ne_bot_iff _).mpr ⟨n, hs, hn⟩) m hm
        exact ⟨t • m, ht0, by
          rw [add_smul, smul_comm, hr, smul_zero, (Submodule.mem_torsionBy_iff s _).mp ht,
            zero_add]⟩
      smul_mem' := by
        rintro a r ⟨m, hm, hr⟩
        exact ⟨m, hm, by rw [smul_assoc, hr, smul_zero]⟩ }
  refine ⟨p, ⟨fun h ↦ ?_, ?_⟩, rfl⟩
  · obtain ⟨m, hm, h1⟩ : (1 : R) ∈ p := h ▸ Submodule.mem_top
    exact hm (one_smul R m ▸ h1)
  · rintro r s ⟨m, hm, h⟩
    by_cases hs : s • m = 0
    · exact .inr ⟨m, hm, hs⟩
    · exact .inl ⟨s • m, hs, by rwa [smul_smul]⟩

/-- An indecomposable injective module is an injective module over the localization at the prime
ideal of the ring elements that kill one of its nonzero elements. -/
@[stacks 08Y7 "injective_over_localization"]
theorem exists_injective_localizationAtPrime_module
    {R : Type u} [CommRing R] (E : ModuleCat.{v} R) [CategoryTheory.Injective E]
    (hE : Indecomposable E) (p : Ideal R) (hp : p.IsPrime)
    (hpE : (p : Set R) = {r : R | ∃ m : E, m ≠ 0 ∧ r • m = 0}) :
    ∃ moduleStructure : Module (Localization.AtPrime p) E,
      letI := moduleStructure
      (∀ (r : R) (x : E), algebraMap R (Localization.AtPrime p) r • x = r • x) ∧
        CategoryTheory.Injective (ModuleCat.of (Localization.AtPrime p) E) := by
  let S := Localization.AtPrime p
  have : Module.Injective R E := Module.injective_module_of_injective_object R E
  have hg (s : p.primeCompl) : IsUnit (algebraMap R (Module.End R E) s) :=
    (isUnit_end_iff hE _).mpr <| (Submodule.eq_bot_iff _).mpr fun m hm ↦ by_contra fun h0 ↦
      s.2 (hpE.symm.subset ⟨m, h0, hm⟩)
  let : IsLocalizedModule p.primeCompl (LinearMap.id : E →ₗ[R] E) :=
    { map_units := hg
      surj x := ⟨⟨x, 1⟩, by simp⟩
      exists_of_eq h := ⟨1, by simpa using h⟩ }
  let : Module S E := IsLocalizedModule.module p.primeCompl (LinearMap.id : E →ₗ[R] E)
  let : IsScalarTower R S E :=
    IsLocalizedModule.isScalarTower_module p.primeCompl (LinearMap.id : E →ₗ[R] E)
  refine ⟨inferInstance, algebraMap_smul S, (Module.injective_iff_injective_object S E).mp
    ⟨fun X Y _ _ _ _ i hi j ↦ ?_⟩⟩
  let : Module R X := Module.compHom X (algebraMap R S)
  let : Module R Y := Module.compHom Y (algebraMap R S)
  let : IsScalarTower R S X := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let : IsScalarTower R S Y := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  obtain ⟨k, hk⟩ := Module.Injective.out (i.restrictScalars R) hi (j.restrictScalars R)
  exact ⟨k.extendScalarsOfIsLocalization p.primeCompl S, hk⟩

/-- If the annihilator `p` of an element of an indecomposable injective module is prime, then `p`
consists of the ring elements that kill some nonzero element. -/
private theorem associatedPrime_eq_zeroDivisorsOn {R : Type u} [CommRing R] {E : ModuleCat.{v} R}
    [CategoryTheory.Injective E] (hE : Indecomposable E) {p : Ideal R} [hp : p.IsPrime] {x : E}
    (hx : x ≠ 0) (hpx : ∀ r, r ∈ p ↔ r • x = 0) :
    (p : Set R) = {r : R | ∃ m : E, m ≠ 0 ∧ r • m = 0} := by
  ext r
  refine ⟨fun hr ↦ ⟨x, hx, (hpx r).mp hr⟩, fun ⟨m, hm, hr⟩ ↦ ?_⟩
  obtain ⟨t, ht, ht0⟩ := exists_smul_mem_of_indecomposable hE
    (A := R ∙ x) (by simpa using hx) m hm
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp ht
  refine (hp.mem_or_mem (x := r) (y := a) ((hpx _).mpr ?_)).resolve_right fun h ↦ ht0 ?_
  · rw [mul_smul, ha, smul_comm, hr, smul_zero]
  · rw [← ha, (hpx a).mp h]

/-- An indecomposable injective module over a Noetherian ring is an injective hull of the residue
field of a prime ideal. The residue field is replaced by an isomorphic module in the universe of
`E`. -/
@[stacks 08Y9]
theorem exists_isInjectiveHull_residueField_of_indecomposable
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (E : ModuleCat.{v} R) [CategoryTheory.Injective E] (hE : Indecomposable E) :
    ∃ (p : PrimeSpectrum R) (K : ModuleCat.{v} R),
      Nonempty (K ≃ₗ[R] p.asIdeal.ResidueField) ∧
        ∃ (i : K ⟶ E) (_ : Mono i), IsInjectiveHull i := by
  have := nontrivial_of_indecomposable hE
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R E
  obtain ⟨hp', x, h⟩ := isAssociatedPrime_iff.mp hp
  have hpx (r : R) : r ∈ p ↔ r • x = 0 := by simp [h]
  have hx : x ≠ 0 := fun h0 ↦ hp'.ne_top ((Ideal.eq_top_iff_one p).mpr ((hpx 1).mpr (by simp [h0])))
  obtain ⟨_, hsmul, -⟩ := exists_injective_localizationAtPrime_module E hE p hp'
    (associatedPrime_eq_zeroDivisorsOn hE hx hpx)
  let A := Localization.AtPrime p
  have : IsScalarTower R A E := .of_algebraMap_smul hsmul
  let f : A →ₗ[A] E := LinearMap.toSpanSingleton A E x
  have hle : IsLocalRing.maximalIdeal A ≤ LinearMap.ker f := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    exact fun r hr ↦ (hsmul r x).trans ((hpx r).mp hr)
  have hker : IsLocalRing.maximalIdeal A = LinearMap.ker f :=
    (IsLocalRing.maximalIdeal.isMaximal A).eq_of_le (fun h ↦ hx <| by
      simpa [f] using (h ▸ Submodule.mem_top : (1 : A) ∈ LinearMap.ker f)) hle
  let gA : p.ResidueField →ₗ[A] E := (IsLocalRing.maximalIdeal A).liftQ f hle
  have hgA : Function.Injective gA :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ f hker)
  let g : p.ResidueField →ₗ[R] E := gA.restrictScalars R
  have hg : Function.Injective g := hgA
  let i : ModuleCat.of R (LinearMap.range g) ⟶ E := ModuleCat.ofHom (LinearMap.range g).subtype
  have hi : Mono i := (ModuleCat.mono_iff_injective i).mpr (Submodule.subtype_injective _)
  refine ⟨⟨p, hp'⟩, _, ⟨(LinearEquiv.ofInjective g hg).symm⟩, i, hi, inferInstance,
    (isEssentialMono_iff_exists_smul_mem_range i).mpr (exists_smul_mem_of_indecomposable hE ?_)⟩
  refine (Submodule.ne_bot_iff _).mpr ⟨g 1, ⟨⟨g 1, 1, rfl⟩, rfl⟩, fun h ↦ one_ne_zero (hg ?_)⟩
  rwa [map_zero]
end Module
