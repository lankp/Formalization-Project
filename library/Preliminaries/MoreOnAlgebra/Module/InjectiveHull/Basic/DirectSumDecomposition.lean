/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Basic/DirectSumDecomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Injective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective

/-!
# Injective modules over Noetherian rings

The action of `R` on an injective hull of `R ⧸ p`, `p` prime, extends to the local ring at `p`,
and the module is then an injective hull of the residue field `κ(p)`. Every injective module over
a Noetherian ring is a direct sum of indecomposable injective modules, each an injective hull of
a residue field.

## Main results

* `Module.exists_iso_directSum_of_injective` — over a Noetherian ring, every injective module is a
  direct sum of indecomposable injectives.

## References

* [Stacks Project, Tag 08Y8](https://stacks.math.columbia.edu/tag/08Y8)
* [Stacks Project, Tag 08YA](https://stacks.math.columbia.edu/tag/08YA)
-/

@[expose] public section

open CategoryTheory

namespace Module

universe u v w

/-! ### Localizing an injective hull at its prime

Let `p` be a prime ideal of a commutative ring `R`. If `E` is an injective hull of `R ⧸ p`, then
the action of `R` on `E` extends to the local ring at `p`, and `E` is an injective hull of the
residue field at `p` for this extended action. The scalar-tower witness records that the new action
extends the given `R`-action, while the displayed equality says that the new embedding restricts
along `R ⧸ p → p.ResidueField` to the original injective-hull embedding. -/

/-! ### Injective modules over Noetherian rings

Over a Noetherian ring, every injective module is a direct sum of indecomposable injective
modules, and every indecomposable injective module is an injective hull of the residue field at a
prime ideal. The two conclusions of the proposition are stated separately; in the second, a module
in the universe of the given injective module is identified by a linear equivalence with the
residue field, which permits the ring and its modules to live in independent universes. -/

section DirectSumDecomposition

open scoped DirectSum

/-- A module containing `R ⧸ p` as an essential submodule, `p` prime, is indecomposable. -/
private theorem indecomposable_of_essential_prime_quotient
    (R : Type u) [CommRing R] {p : Ideal R} [p.IsPrime]
    (Q : Type v) [AddCommGroup Q] [Module R Q]
    (f : R ⧸ p →ₗ[R] Q) (hf : Function.Injective f)
    (hess : ∀ x : Q, x ≠ 0 → ∃ r : R, r • x ∈ LinearMap.range f ∧ r • x ≠ 0) :
    Indecomposable (ModuleCat.of R Q) := by
  classical
  have hQ : ¬ Limits.IsZero (ModuleCat.of R Q) := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : R ⧸ p)
    exact hx (by
      apply hf
      have := (ModuleCat.isZero_iff_subsingleton.mp h)
      exact Subsingleton.elim _ _)
  refine ⟨hQ, ?_⟩
  intro Y Z e
  by_contra hYZ
  rcases not_or.mp hYZ with ⟨hY0, hZ0⟩
  let F : Q ≃ₗ[R] Y × Z := (e ≪≫ ModuleCat.biprodIsoProd Y Z).toLinearEquiv
  have hY : Nontrivial Y := not_subsingleton_iff_nontrivial.mp fun h => hY0
    (ModuleCat.isZero_iff_subsingleton.mpr h)
  have hZ : Nontrivial Z := not_subsingleton_iff_nontrivial.mp fun h => hZ0
    (ModuleCat.isZero_iff_subsingleton.mpr h)
  obtain ⟨y, hy⟩ := @exists_ne Y hY (0 : Y)
  obtain ⟨z, hz⟩ := @exists_ne Z hZ (0 : Z)
  let ey : Q := F.symm (y, 0)
  let ez : Q := F.symm (0, z)
  have hey : ey ≠ 0 := by
    intro h
    exact hy (by simpa [ey] using congrArg Prod.fst (congrArg F h))
  have hez : ez ≠ 0 := by
    intro h
    exact hz (by simpa [ez] using congrArg Prod.snd (congrArg F h))
  obtain ⟨r, hramem, hraa⟩ := hess ey hey
  obtain ⟨s, hsbmem, hsbb⟩ := hess ez hez
  obtain ⟨a, hra⟩ := hramem
  obtain ⟨b, hsb⟩ := hsbmem
  have hfa : f a ≠ 0 := by
    intro h
    exact hraa (by rw [← hra, h])
  have hfb : f b ≠ 0 := by
    intro h
    exact hsbb (by rw [← hsb, h])
  obtain ⟨aR, haR⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨bR, hbR⟩ := Ideal.Quotient.mk_surjective b
  have ha0 : a ≠ 0 := fun h => hfa (by simp [h])
  have hb0 : b ≠ 0 := fun h => hfb (by simp [h])
  have hab : bR • f a = aR • f b := by
    calc
      bR • f a = f (bR • a) := (map_smul f _ _).symm
      _ = f (aR • b) := by
        congr 1
        rw [← haR, ← hbR]
        simp [Algebra.smul_def, mul_comm]
      _ = aR • f b := map_smul f _ _
  have hab0 : bR • f a ≠ 0 := by
    intro h
    have hprod : (Ideal.Quotient.mk p bR) * a ≠ (0 : R ⧸ p) :=
      mul_ne_zero (by simpa [hbR] using hb0) ha0
    have harg : bR • a = 0 := hf (by simpa [map_smul] using h)
    exact hprod (by simpa [Algebra.smul_def] using harg)
  have hrightzero : Prod.fst (F (aR • f b)) = 0 := by
    rw [map_smul, hsb]
    simp [ez, F]
  have hleftzero' : Prod.snd (F (bR • f a)) = 0 := by
    rw [map_smul, hra]
    simp [ey, F]
  have hzero : F (bR • f a) = 0 := by
    apply Prod.ext
    · simpa [hab] using hrightzero
    · exact hleftzero'
  exact hab0 (F.injective (by simpa using hzero))

/-- A nonzero injective module over a Noetherian ring contains an indecomposable injective
submodule: the injective hull, inside the module, of an associated prime quotient. -/
private theorem exists_injective_indecomposable_submodule
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (C : Type v) [AddCommGroup C] [Module R C] [Module.Injective R C]
    [Nontrivial C] :
    ∃ E : Submodule R C, Module.Injective R E ∧
      Indecomposable (ModuleCat.of R E) := by
  classical
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R C
  obtain ⟨hp', f, hf⟩ :=
    (isAssociatedPrime_iff_exists_injective_linearMap (I := p) (M := C)).mp hp
  have : p.IsPrime := hp'
  obtain ⟨E, hE₀E, hessE, hEinj⟩ := exists_injective_essential_extension (LinearMap.range f)
  let fE : R ⧸ p →ₗ[R] E := f.codRestrict E (fun x => hE₀E ⟨x, rfl⟩)
  have hfE : Function.Injective fE := fun x y h => hf (congrArg (fun z : E => (z : C)) h)
  have hessE' : ∀ x : E, x ≠ 0 → ∃ r : R, r • x ∈ LinearMap.range fE ∧ r • x ≠ 0 := by
    intro x hx
    obtain ⟨r, hr, hr0⟩ := hessE x hx
    obtain ⟨a, ha⟩ := hr
    refine ⟨r, ⟨a, Subtype.ext ha⟩, ?_⟩
    intro hz
    exact hr0 (by simpa using congrArg (fun z : E => (z : C)) hz)
  exact ⟨E, hEinj, indecomposable_of_essential_prime_quotient R E fE hfE hessE'⟩

/-- A supremum of independent injective submodules is injective. -/
private theorem injective_iSup_of_independent_submodules
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M]
    (ι : Type v) (p : ι → Submodule R M)
    (hind : iSupIndep p) (hinj : ∀ i, Module.Injective R (p i)) :
    Module.Injective R (↑(⨆ i, p i) : Type v) := by
  classical
  let S : Submodule R M := ⨆ i, p i
  let f : (⨁ i, p i) →ₗ[R] M := DFinsupp.lsum ℕ fun i => (p i).subtype
  have hf : Function.Injective f := hind.dfinsupp_lsum_injective
  have e₀ : (⨁ i, p i) ≃ₗ[R] LinearMap.range f := LinearEquiv.ofInjective f hf
  have hRange : LinearMap.range f = S := by
    simpa [f] using (Submodule.iSup_eq_range_dfinsupp_lsum p).symm
  let e : (⨁ i, p i) ≃ₗ[R] S := e₀.trans (LinearEquiv.ofEq (LinearMap.range f) S hRange)
  have (i : ι) : Module.Injective R (p i) := hinj i
  exact injective_of_linearEquiv e (directSum_injective R (fun i => (p i : Type v)))

/-- The kernel of a retraction of an injective module onto a submodule is injective. -/
private theorem injective_ker_of_retraction {R : Type u} [Ring R] {M : Type v} [AddCommGroup M]
    [Module R M] [Module.Injective R M] {S : Submodule R M} (r : M →ₗ[R] S)
    (hr : ∀ x : S, r x = x) : Module.Injective R (LinearMap.ker r) := by
  let C := LinearMap.ker r
  let P : M →ₗ[R] M := LinearMap.id - S.subtype.comp r
  let q : M →ₗ[R] C := P.codRestrict C (by
    intro x
    apply LinearMap.mem_ker.mpr
    change r (P x) = 0
    simp [P, hr])
  have hq (x : C) : q x = x := by
    apply Subtype.ext
    change P (x : M) = x
    have hx : r (x : M) = 0 := LinearMap.mem_ker.mp x.property
    change (x : M) - S.subtype (r (x : M)) = (x : M)
    rw [hx]
    simp
  refine ⟨?_⟩
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := Module.Injective.out (R := R) (Q := M) f hf (C.subtype.comp g)
  refine ⟨q.comp h, ?_⟩
  intro x
  change q (h (f x)) = g x
  rw [hh x]
  exact hq (g x)

/-- Adding a submodule disjoint from the supremum of an independent set keeps it independent. -/
private theorem sSupIndep_insert_of_disjoint_sSup {R : Type u} [Ring R] {M : Type v}
    [AddCommGroup M] [Module R M] {s : Set (Submodule R M)} (hs : sSupIndep s) {K : Submodule R M}
    (hK : Disjoint (sSup s) K) : sSupIndep (insert K s) := by
  intro A hA
  rcases Set.mem_insert_iff.mp hA with hAK | hAs
  · rw [hAK]
    refine hK.symm.mono_right (sSup_le fun x hx => le_sSup ?_)
    rcases hx with ⟨hx, hxK⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact False.elim (hxK rfl)
    · exact hx
  · let B : Submodule R M := sSup (s \ {A})
    have hB : B ≤ sSup s := sSup_le fun x hx => le_sSup hx.1
    have hrest : sSup ((insert K s) \ {A}) ≤ B ⊔ K := by
      apply sSup_le
      intro x hx
      rcases hx with ⟨hx, hxA⟩
      rcases Set.mem_insert_iff.mp hx with rfl | hxS
      · exact le_sup_right
      · exact le_sup_of_le_left (le_sSup ⟨hxS, by simpa using hxA⟩)
    have hAB : Disjoint A (B ⊔ K) := by
      apply disjoint_iff.mpr
      apply (A ⊓ (B ⊔ K)).eq_bot_iff.mpr
      intro x hx
      have hxA : x ∈ A := hx.1
      obtain ⟨b, hb, k, hk, hbk⟩ := (Submodule.mem_sup.mp hx.2)
      have hkS : k ∈ sSup s := by
        have hxmb : x - b ∈ sSup s := (sSup s).sub_mem (le_sSup hAs hxA) (hB hb)
        have hkEq : x - b = k := by rw [← hbk]; abel
        rwa [hkEq] at hxmb
      have hk0 : k = 0 := (Submodule.mem_bot R).mp
        (disjoint_iff.mp hK ▸ (⟨hkS, hk⟩ : k ∈ sSup s ⊓ K))
      have hxB : x ∈ B := by
        rw [← hbk, hk0, add_zero]
        exact hb
      have hxinf' : x ∈ A ⊓ sSup (s \ {A}) := ⟨hxA, hxB⟩
      exact (Submodule.mem_bot R).mp ((disjoint_iff.mp (hs hAs)) ▸ hxinf')
    exact hAB.mono_right hrest

/-- A nonzero injective submodule of a module over a Noetherian ring contains a nonzero
injective indecomposable submodule. -/
private theorem exists_injective_indecomposable_le (R : Type u) [CommRing R] [IsNoetherianRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {C : Submodule R M} [Module.Injective R C]
    (hC : C ≠ ⊥) : ∃ K : Submodule R M, K ≤ C ∧ K ≠ ⊥ ∧ Module.Injective R K ∧
      Indecomposable (ModuleCat.of R K) := by
  have hCnontrivial : Nontrivial C := by
    apply not_subsingleton_iff_nontrivial.mp
    intro hsub
    apply hC
    apply C.eq_bot_iff.mpr
    intro x hx
    have hx0 : (⟨x, hx⟩ : C) = 0 := hsub.elim _ _
    exact congrArg (fun y : C => (y : M)) hx0
  obtain ⟨H, hHinj, hHind⟩ := exists_injective_indecomposable_submodule R C
  let kMap : H →ₗ[R] M := C.subtype.comp H.subtype
  have hkMap : Function.Injective kMap :=
    C.subtype_injective.comp H.subtype_injective
  let K : Submodule R M := LinearMap.range kMap
  have hKinj : Module.Injective R K :=
    injective_of_linearEquiv (LinearEquiv.ofInjective kMap hkMap) hHinj
  let eK : ModuleCat.of R H ≅ ModuleCat.of R K :=
    (LinearEquiv.ofInjective kMap hkMap).toModuleIso
  have hKind : Indecomposable (ModuleCat.of R K) := by
    refine ⟨?_, fun Y Z e => ?_⟩
    · intro hKzero
      apply hHind.1
      apply ModuleCat.isZero_iff_subsingleton.mpr
      have : Subsingleton K := ModuleCat.isZero_iff_subsingleton.mp hKzero
      exact ⟨fun a b => (eK.toLinearEquiv).injective (Subsingleton.elim _ _)⟩
    · exact hHind.2 Y Z (eK ≪≫ e)
  have hKC : K ≤ C := by
    intro x hx
    obtain ⟨y, rfl⟩ := hx
    exact (y : C).property
  have hKne : K ≠ ⊥ := by
    intro hKbot
    apply hHind.1
    apply ModuleCat.isZero_iff_subsingleton.mpr
    refine ⟨fun a b => hkMap ?_⟩
    have ha : kMap a = 0 := (Submodule.mem_bot R).mp
      (hKbot ▸ LinearMap.mem_range_self kMap a)
    have hb : kMap b = 0 := (Submodule.mem_bot R).mp
      (hKbot ▸ LinearMap.mem_range_self kMap b)
    exact ha.trans hb.symm
  exact ⟨K, hKC, hKne, hKinj, hKind⟩

/-- An injective module over a Noetherian ring is isomorphic to a direct sum of indecomposable
injective modules. -/
@[stacks 08YA "direct sum decomposition"]
theorem exists_iso_directSum_of_injective
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : ModuleCat.{v} R) [CategoryTheory.Injective I] :
    ∃ (ι : Type v) (E : ι → ModuleCat.{v} R)
      (_ : I ≅ ModuleCat.of R (⨁ i, E i)),
      (∀ i, CategoryTheory.Injective (E i)) ∧ (∀ i, Indecomposable (E i)) := by
  classical
  let Good : Set (Set (Submodule R I)) := {s |
    sSupIndep s ∧ ∀ E ∈ s,
      Module.Injective R E ∧ Indecomposable (ModuleCat.of R E)}
  have hchain : ∀ c : Set (Set (Submodule R I)), c ⊆ Good →
      IsChain (· ⊆ ·) c → ∃ ub ∈ Good, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hcc
    refine ⟨⋃₀ c, ⟨iSupIndep_sUnion_of_directed hcc.directedOn fun t ht => (hc ht).1, ?_⟩,
      fun s hs => Set.subset_sUnion_of_mem hs⟩
    intro E hE
    obtain ⟨t, ht, hEt⟩ := Set.mem_sUnion.mp hE
    exact (hc ht).2 E hEt
  obtain ⟨s, hsGood, hmax⟩ := zorn_subset Good hchain
  obtain ⟨hsInd, hsFacts⟩ := hsGood
  let S : Submodule R I := sSup s
  let p : s → Submodule R I := fun i => i.1
  have hind : iSupIndep p := by
    rw [sSupIndep_iff] at hsInd
    exact hsInd
  have hSinj : Module.Injective R S := by
    have hinjSup : Module.Injective R (↑(⨆ i : s, p i) : Type v) :=
      injective_iSup_of_independent_submodules R (I : Type v) s p hind
        (fun i => (hsFacts i.1 i.2).1)
    have hS_eq : (⨆ i : s, p i) = S := by
      apply le_antisymm
      · exact iSup_le fun i => le_sSup i.property
      · exact sSup_le fun E hE => le_iSup (fun i : s => p i) ⟨E, hE⟩
    exact injective_of_linearEquiv (LinearEquiv.ofEq (⨆ i : s, p i) S hS_eq) hinjSup
  have hIinj : Module.Injective R I := Module.injective_module_of_injective_object R I
  let j : S →ₗ[R] I := S.subtype
  obtain ⟨r, hr⟩ := Module.Injective.out (R := R) (Q := S)
    j S.subtype_injective LinearMap.id
  let C : Submodule R I := LinearMap.ker r
  have hSC : Disjoint S C := by
    apply disjoint_iff.mpr
    apply (S ⊓ C).eq_bot_iff.mpr
    intro x hx
    have hxS : x ∈ S := hx.1
    have hrx0 : r x = 0 := LinearMap.mem_ker.mp hx.2
    have hxS0 : (⟨x, hxS⟩ : S) = 0 := (hr ⟨x, hxS⟩).symm.trans hrx0
    exact congrArg (fun y : S => (y : I)) hxS0
  have hCinj : Module.Injective R C := injective_ker_of_retraction r hr
  have hStop : S = ⊤ := by
    by_contra hS
    have hCne : C ≠ ⊥ := by
      intro hC
      apply hS
      apply le_antisymm le_top
      intro x _
      let P : I →ₗ[R] I := LinearMap.id - j.comp r
      have hmem : P x ∈ C := by
        apply LinearMap.mem_ker.mpr
        change r (P x) = 0
        simp [P, hr]
      have hz : P x = 0 := by
        rw [hC] at hmem
        simpa using hmem
      have hxEq : x = j (r x) := by
        have hx0 : x - j (r x) = 0 := hz
        exact sub_eq_zero.mp hx0
      rw [hxEq]
      exact (r x).property
    obtain ⟨K, hKC, hKne, hKinj, hKind⟩ := exists_injective_indecomposable_le R hCne
    have hKnot : K ∉ s := by
      intro hKs
      have hKbot : K ≤ ⊥ := (le_inf (le_sSup hKs) hKC).trans hSC.le_bot
      exact hKne (bot_unique hKbot)
    have hTind : sSupIndep (insert K s) :=
      sSupIndep_insert_of_disjoint_sSup hsInd (hSC.mono_right hKC)
    have hTfacts : ∀ A ∈ insert K s,
        Module.Injective R A ∧ Indecomposable (ModuleCat.of R A) := by
      intro A hA
      rcases Set.mem_insert_iff.mp hA with rfl | hAs
      · exact ⟨hKinj, hKind⟩
      · exact hsFacts A hAs
    exact hKnot (hmax ⟨hTind, hTfacts⟩ (Set.subset_insert _ _) (Set.mem_insert _ _))
  let eI : (⨁ i : s, (i.1 : Submodule R I)) ≃ₗ[R] I := hind.linearEquiv (by
    change (⨆ i : s, (i.1 : Submodule R I)) = ⊤
    change sSup s = ⊤ at hStop
    rw [sSup_eq_iSup] at hStop
    simpa only [iSup_subtype] using hStop)
  refine ⟨s, fun i => ModuleCat.of R (i.1 : Submodule R I),
    (LinearEquiv.toModuleIso eI).symm, ?_, ?_⟩
  · intro i
    have : Module.Injective R (i.1 : Submodule R I) := (hsFacts i.1 i.2).1
    exact Module.injective_object_of_injective_module R (i.1 : Submodule R I)
  · intro i
    exact (hsFacts i.1 i.2).2

end DirectSumDecomposition
end Module
