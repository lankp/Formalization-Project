/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Basic/DirectSumDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.MoreOnAlgebra.Module.Injective.Noetherian
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence

/-!
# Injective modules as direct sums of indecomposable modules

An injective module over a Noetherian ring is a direct sum of indecomposable injective modules.

## Main results

* `Module.exists_iso_directSum_of_injective`: the decomposition.

## References

* [Stacks Project, Tag 08YA](https://stacks.math.columbia.edu/tag/08YA)
-/

@[expose] public section

open CategoryTheory
open scoped DirectSum

universe u v

namespace Module

/-- A module that contains `R ⧸ p`, `p` prime, as an essential submodule is indecomposable. -/
private theorem indecomposable_of_essential_prime_quotient
    (R : Type u) [CommRing R] {p : Ideal R} [p.IsPrime]
    (Q : Type v) [AddCommGroup Q] [Module R Q]
    (f : R ⧸ p →ₗ[R] Q) (hf : Function.Injective f)
    (hess : ∀ x : Q, x ≠ 0 → ∃ r : R, r • x ∈ LinearMap.range f ∧ r • x ≠ 0) :
    Indecomposable (ModuleCat.of R Q) := by
  refine ⟨fun h ↦ ?_, fun Y Z e ↦ ?_⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp h
    exact one_ne_zero (hf (Subsingleton.elim (f 1) (f 0)))
  by_contra h
  push Not at h
  simp only [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at h
  obtain ⟨_, _⟩ := h
  let F : Q ≃ₗ[R] Y × Z := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  obtain ⟨r, ⟨a, hra⟩, hr⟩ := hess (F.symm (y, 0)) (by simpa using hy)
  obtain ⟨s, ⟨b, hsb⟩, hs⟩ := hess (F.symm (0, z)) (by simpa using hz)
  have ha : a ≠ 0 := by rintro rfl; exact hr (hra ▸ map_zero f)
  have hb : b ≠ 0 := by rintro rfl; exact hs (hsb ▸ map_zero f)
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  have hab : b' • f (Ideal.Quotient.mk p a') = a' • f (Ideal.Quotient.mk p b') := by
    have h (c d : R) : c • f (Ideal.Quotient.mk p d) = f (Ideal.Quotient.mk p (c * d)) :=
      (map_smul f c _).symm
    rw [h, h, mul_comm]
  have h0 : b' • f (Ideal.Quotient.mk p a') = 0 := F.injective <| Prod.ext
    (by rw [hab, hsb]; simp) (by rw [hra]; simp)
  rw [← map_smul, map_eq_zero_iff f hf, Algebra.smul_def] at h0
  exact mul_ne_zero hb ha h0

/-- A nonzero injective module over a Noetherian ring contains an indecomposable injective module.
-/
private theorem exists_injective_indecomposable_submodule
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : Type v) [AddCommGroup C] [Module R C] [Module.Injective R C] [Nontrivial C] :
    ∃ E : Submodule R C, Module.Injective R E ∧ Indecomposable (ModuleCat.of R E) := by
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R C
  obtain ⟨_, f, hf⟩ := (isAssociatedPrime_iff_exists_injective_linearMap p C).mp hp
  obtain ⟨E, hE, hess, hinj⟩ := exists_injective_essential_extension (LinearMap.range f)
  refine ⟨E, hinj, indecomposable_of_essential_prime_quotient R E
    (f.codRestrict E fun x ↦ hE ⟨x, rfl⟩) (fun x y h ↦ hf (congrArg Subtype.val h)) fun x hx ↦ ?_⟩
  obtain ⟨r, ⟨a, ha⟩, hr⟩ := hess x hx
  exact ⟨r, ⟨a, Subtype.ext ha⟩, fun h ↦ hr (congrArg Subtype.val h)⟩

/-- An independent set stays independent if an element is added that is disjoint from its supremum.
-/
private theorem sSupIndep_insert_of_disjoint {α : Type*} [CompleteLattice α] [IsModularLattice α]
    {s : Set α} (hs : sSupIndep s) {k : α} (hk : Disjoint (sSup s) k) : sSupIndep (insert k s) := by
  rintro a (rfl | ha)
  · exact hk.symm.mono_right (sSup_le_sSup (by simp))
  · refine ((hs ha).disjoint_sup_right_of_disjoint_sup_left
      (hk.mono_left (sup_le (le_sSup ha) (sSup_le_sSup Set.sdiff_subset)))).mono_right ?_
    refine sSup_le ?_
    rintro b ⟨rfl | hb, hba⟩
    · exact le_sup_right
    · exact le_sup_of_le_left (le_sSup ⟨hb, hba⟩)

/-- Let `s` be maximal among the independent sets of indecomposable injective submodules of a module
over a Noetherian ring.  Then an injective submodule that is disjoint from the sum of `s` is zero.
-/
private theorem subsingleton_of_maximal_of_disjoint
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {I : Type v} [AddCommGroup I] [Module R I] {s : Set (Submodule R I)}
    (hs : Maximal (· ∈ {s : Set (Submodule R I) | sSupIndep s ∧
      ∀ E ∈ s, Module.Injective R E ∧ Indecomposable (ModuleCat.of R E)}) s)
    {C : Submodule R I} [Module.Injective R C] (hdisj : Disjoint (sSup s) C) :
    Subsingleton C := by
  by_contra h
  have : Nontrivial C := not_subsingleton_iff_nontrivial.mp h
  obtain ⟨E, hE, hE'⟩ := exists_injective_indecomposable_submodule R C
  let e := C.equivSubtypeMap E
  let K := E.map C.subtype
  have hK : Indecomposable (ModuleCat.of R K) :=
    ⟨fun h ↦ hE'.1 (h.of_iso e.toModuleIso), fun Y Z e' ↦ hE'.2 Y Z (e.toModuleIso ≪≫ e')⟩
  have hKC : K ≤ C := Submodule.map_subtype_le C E
  have hKs : K ∈ s := hs.le_of_ge (y := insert K s)
    ⟨sSupIndep_insert_of_disjoint hs.prop.1 (hdisj.mono_right hKC), by
      rintro _ (rfl | h)
      · exact ⟨.of_retract e.symm.toLinearMap e.toLinearMap e.apply_symm_apply, hK⟩
      · exact hs.prop.2 _ h⟩ (Set.subset_insert _ _) (Set.mem_insert _ _)
  refine hK.1 (ModuleCat.isZero_iff_subsingleton.mpr (Submodule.subsingleton_iff_eq_bot.mpr ?_))
  exact le_bot_iff.mp (hdisj (le_sSup hKs) hKC)

/-- An injective module over a Noetherian ring is a direct sum of indecomposable injective modules.
-/
@[stacks 08YA "direct sum decomposition"]
theorem exists_iso_directSum_of_injective
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : ModuleCat.{v} R) [CategoryTheory.Injective I] :
    ∃ (ι : Type v) (E : ι → ModuleCat.{v} R)
      (_ : I ≅ ModuleCat.of R (⨁ i, E i)),
      (∀ i, CategoryTheory.Injective (E i)) ∧ (∀ i, Indecomposable (E i)) := by
  classical
  have : Module.Injective R I := injective_module_of_injective_object R I
  let S : Set (Set (Submodule R I)) := {s | sSupIndep s ∧
    ∀ E ∈ s, Module.Injective R E ∧ Indecomposable (ModuleCat.of R E)}
  obtain ⟨s, hs⟩ := zorn_subset S fun c hc hchain ↦ ⟨⋃₀ c,
    ⟨iSupIndep_sUnion_of_directed hchain.directedOn fun t ht ↦ (hc ht).1,
      fun E ⟨t, ht, hE⟩ ↦ (hc ht).2 E hE⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩
  have (i : s) : Module.Injective R i.1 := (hs.prop.2 _ i.2).1
  let f : (⨁ i : s, i.1) →ₗ[R] I := DirectSum.coeLinearMap fun i : s ↦ i.1
  have hf : Function.Injective f := ((sSupIndep_iff s).mp hs.prop.1).dfinsupp_lsum_injective
  have hrange : LinearMap.range f = sSup s := by
    rw [sSup_eq_iSup']
    exact (Submodule.iSup_eq_range_dfinsupp_lsum _).symm
  have := directSum_injective.{u, v, v} R fun i : s ↦ i.1
  obtain ⟨r, hr⟩ := Module.Injective.out f hf LinearMap.id
  let C := LinearMap.ker r
  have hC : Module.Injective R C := .of_retract C.subtype
    ((LinearMap.id - f ∘ₗ r).codRestrict C fun x ↦ by simp [C, hr]) fun x ↦
      Subtype.ext (by simp [LinearMap.mem_ker.mp x.2])
  have hdisj : Disjoint (sSup s) C := hrange ▸ Submodule.disjoint_def.mpr (by
    rintro _ ⟨x, rfl⟩ hx
    rw [show x = 0 from (hr x).symm.trans hx, map_zero])
  have hsub : Subsingleton C := subsingleton_of_maximal_of_disjoint hs hdisj
  have hsurj : Function.Surjective f := fun x ↦ ⟨r x, (sub_eq_zero.mp (congrArg Subtype.val
    (Subsingleton.elim (⟨x - f (r x), by simp [C, hr]⟩ : C) 0))).symm⟩
  exact ⟨s, fun i ↦ .of R i.1, (LinearEquiv.ofBijective f ⟨hf, hsurj⟩).symm.toModuleIso,
    fun i ↦ injective_object_of_injective_module R i.1, fun i ↦ (hs.prop.2 _ i.2).2⟩
end Module
