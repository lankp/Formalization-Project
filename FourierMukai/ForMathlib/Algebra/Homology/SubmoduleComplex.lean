/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.ShortComplex.ModuleCatQuasiIso
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Complexes of submodules of a module with an endomorphism

Let `E` be an endomorphism of a module `M` and let $X^n$, $n\in\mathbb Z$, be submodules with
$E(X^n)\subseteq X^{n+1}$ and $E^2=0$ on them.  This file defines the cochain complex
$(X^\bullet,E)$ and reads morphisms, short exact sequences and quasi-isomorphisms of such complexes
on the elements of `M`.

## Main definitions

* `CochainComplex.ofEndomorphism`: the complex $(X^\bullet,E)$.
* `CochainComplex.ofEndomorphismMap`: the morphism given by a linear map which commutes with the
  endomorphisms.

## Main results

* `CochainComplex.quasiIsoAt_ofEndomorphismMap_iff` and
  `CochainComplex.quasiIso_ofEndomorphismMap_iff`: quasi-isomorphisms on elements.
* `CochainComplex.shortExact_ofEndomorphism`: short exact sequences on elements.

## Tags

cochain complex, quasi-isomorphism, short exact sequence, module
-/

@[expose] public section

universe u w

open CategoryTheory

namespace CochainComplex

variable {R : Type u} [Ring R] {M M' M'' : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [AddCommGroup M''] [Module R M'']

/-- The cochain complex with the terms $X^n$, for submodules $X^n$ of a module `M` and an
endomorphism `E` of `M` which maps $X^n$ to $X^{n+1}$ and has square zero on them. -/
noncomputable def ofEndomorphism (E : M →ₗ[R] M) (X : ℤ → Submodule R M)
    (hE : ∀ n, ∀ x ∈ X n, E x ∈ X (n + 1)) (hE' : ∀ n, ∀ x ∈ X n, E (E x) = 0) :
    CochainComplex (ModuleCat.{w} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (X n))
    (fun n ↦ ModuleCat.ofHom (E.restrict (hE n)))
    fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (hE' n x x.2))

variable {E : M →ₗ[R] M} {X : ℤ → Submodule R M} {hE : ∀ n, ∀ x ∈ X n, E x ∈ X (n + 1)}
  {hE' : ∀ n, ∀ x ∈ X n, E (E x) = 0}
  {F : M' →ₗ[R] M'} {Y : ℤ → Submodule R M'} {hF : ∀ n, ∀ x ∈ Y n, F x ∈ Y (n + 1)}
  {hF' : ∀ n, ∀ x ∈ Y n, F (F x) = 0}
  {G : M'' →ₗ[R] M''} {Z : ℤ → Submodule R M''} {hG : ∀ n, ∀ x ∈ Z n, G x ∈ Z (n + 1)}
  {hG' : ∀ n, ∀ x ∈ Z n, G (G x) = 0}

variable (hE hE') in
/-- The differential of the complex of submodules is the endomorphism. -/
theorem coe_ofEndomorphism_d {n m : ℤ} (h : n + 1 = m) (x : X n) :
    (show X m from (ofEndomorphism E X hE hE').d n m
      (show (ofEndomorphism E X hE hE').X n from x)).1 =
      E x := by
  subst h
  exact congrArg Subtype.val (congr($(CochainComplex.of_d (fun n ↦ ModuleCat.of R (X n))
    (fun n ↦ ModuleCat.ofHom (E.restrict (hE n))) n) x))

/-- The morphism of complexes of submodules given by a linear map which maps $X^n$ to $Y^n$ and
commutes with the endomorphisms on $X^n$. -/
noncomputable def ofEndomorphismMap (f : M →ₗ[R] M') (hf : ∀ n, ∀ x ∈ X n, f x ∈ Y n)
    (hfE : ∀ n, ∀ x ∈ X n, f (E x) = F (f x)) :
    ofEndomorphism E X hE hE' ⟶ ofEndomorphism F Y hF hF' where
  f n := ModuleCat.ofHom (f.restrict (hf n))
  comm' n m h := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
    let x' : X n := x
    exact (coe_ofEndomorphism_d hF hF' h (⟨f x', hf n _ x'.2⟩ : Y n)).trans
      ((hfE n x' x'.2).symm.trans (congrArg f (coe_ofEndomorphism_d hE hE' h x').symm))

/-- A morphism of complexes of submodules is a quasi-isomorphism in degree `n + 1` if and only if it
reflects boundaries in this degree and every cycle of the target is the image of a cycle up to a
boundary. -/
theorem quasiIsoAt_ofEndomorphismMap_iff {f : M →ₗ[R] M'} {hf : ∀ n, ∀ x ∈ X n, f x ∈ Y n}
    {hfE : ∀ n, ∀ x ∈ X n, f (E x) = F (f x)} (n : ℤ) :
    QuasiIsoAt (ofEndomorphismMap (hE := hE) (hE' := hE') (hF := hF) (hF' := hF') f hf hfE)
      (n + 1) ↔
    (∀ x ∈ X (n + 1), E x = 0 → ∀ y ∈ Y n, F y = f x → ∃ z ∈ X n, E z = x) ∧
      ∀ y ∈ Y (n + 1), F y = 0 → ∃ x ∈ X (n + 1), E x = 0 ∧ ∃ z ∈ Y n, F z = y - f x := by
  have dX {m k : ℤ} (h : m + 1 = k) := coe_ofEndomorphism_d hE hE' h
  have dY {m k : ℤ} (h : m + 1 = k) := coe_ofEndomorphism_d hF hF' h
  let φ := (HomologicalComplex.shortComplexFunctor' _ _ n (n + 1) (n + 1 + 1)).map
    (ofEndomorphismMap (hE := hE) (hE' := hE') (hF := hF) (hF' := hF') f hf hfE)
  refine (quasiIsoAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp)).trans
    ⟨fun (_ : ShortComplex.QuasiIso φ) ↦ ⟨fun x hx hx0 y hy hyx ↦ ?_, fun y hy hy0 ↦ ?_⟩,
      fun ⟨hinj, hsurj⟩ ↦ ShortComplex.quasiIso_of_forall_exists _ (fun x hx y hy ↦ ?_) fun y hy ↦
        ?_⟩
  · obtain ⟨z, hz⟩ := ShortComplex.exists_f_eq_of_quasiIso φ (x := (⟨x, hx⟩ : X (n + 1)))
      (Subtype.ext ((dX rfl ⟨x, hx⟩).trans hx0)) (y := (⟨y, hy⟩ : Y n))
      (Subtype.ext ((dY rfl ⟨y, hy⟩).trans hyx))
    let z : X n := z
    exact ⟨z.1, z.2, (dX rfl z).symm.trans (congrArg Subtype.val hz)⟩
  · obtain ⟨x, hx, z, hz⟩ := ShortComplex.exists_f_eq_sub_of_quasiIso φ
      (y := (⟨y, hy⟩ : Y (n + 1))) (Subtype.ext ((dY rfl ⟨y, hy⟩).trans hy0))
    let x : X (n + 1) := x
    let z : Y n := z
    exact ⟨x.1, x.2, (dX rfl x).symm.trans (congrArg Subtype.val hx), z.1, z.2,
      (dY rfl z).symm.trans (congrArg Subtype.val hz)⟩
  · obtain ⟨z, hz, hzx⟩ := hinj x.1 x.2 ((dX rfl x).symm.trans (congrArg Subtype.val hx)) y.1 y.2
      ((dY rfl y).symm.trans (congrArg Subtype.val hy))
    exact ⟨(⟨z, hz⟩ : X n), Subtype.ext ((dX rfl _).trans hzx)⟩
  · obtain ⟨x, hx, hx0, z, hz, hzy⟩ := hsurj y.1 y.2
      ((dY rfl y).symm.trans (congrArg Subtype.val hy))
    exact ⟨(⟨x, hx⟩ : X (n + 1)), Subtype.ext ((dX rfl _).trans hx0), (⟨z, hz⟩ : Y n),
      Subtype.ext ((dY rfl _).trans hzy)⟩

/-- A morphism of complexes of submodules is a quasi-isomorphism if and only if it reflects
boundaries and every cycle of the target is the image of a cycle up to a boundary. -/
theorem quasiIso_ofEndomorphismMap_iff {f : M →ₗ[R] M'} {hf : ∀ n, ∀ x ∈ X n, f x ∈ Y n}
    {hfE : ∀ n, ∀ x ∈ X n, f (E x) = F (f x)} :
    QuasiIso (ofEndomorphismMap (hE := hE) (hE' := hE') (hF := hF) (hF' := hF') f hf hfE) ↔
      (∀ n, ∀ x ∈ X (n + 1), E x = 0 → ∀ y ∈ Y n, F y = f x → ∃ z ∈ X n, E z = x) ∧
        ∀ n, ∀ y ∈ Y (n + 1), F y = 0 → ∃ x ∈ X (n + 1), E x = 0 ∧ ∃ z ∈ Y n, F z = y - f x := by
  rw [quasiIso_iff]
  refine ⟨fun h ↦ ⟨fun n ↦ ((quasiIsoAt_ofEndomorphismMap_iff n).1 (h (n + 1))).1,
    fun n ↦ ((quasiIsoAt_ofEndomorphismMap_iff n).1 (h (n + 1))).2⟩, ?_⟩
  rintro ⟨hinj, hsurj⟩ m
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by ring⟩
  exact (quasiIsoAt_ofEndomorphismMap_iff n).2 ⟨hinj n, hsurj n⟩

/-- A sequence $0\to X^\bullet\to Y^\bullet\to Z^\bullet\to0$ of complexes of submodules is short
exact if it is so on elements in every degree. -/
theorem shortExact_ofEndomorphism {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    {hf : ∀ n, ∀ x ∈ X n, f x ∈ Y n} {hfE : ∀ n, ∀ x ∈ X n, f (E x) = F (f x)}
    {hg : ∀ n, ∀ x ∈ Y n, g x ∈ Z n} {hgF : ∀ n, ∀ x ∈ Y n, g (F x) = G (g x)}
    (h0 : ofEndomorphismMap (hE := hE) (hE' := hE') (hF := hF) (hF' := hF') f hf hfE ≫
      ofEndomorphismMap (hE := hF) (hE' := hF') (hF := hG) (hF' := hG') g hg hgF = 0)
    (hinj : ∀ n, ∀ x ∈ X n, f x = 0 → x = 0)
    (hexact : ∀ n, ∀ y ∈ Y n, g y = 0 → ∃ x ∈ X n, f x = y)
    (hsurj : ∀ n, ∀ z ∈ Z n, ∃ y ∈ Y n, g y = z) :
    (ShortComplex.mk _ _ h0).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · refine (ShortComplex.moduleCat_exact_iff _).2 fun y hy ↦ ?_
    obtain ⟨x, hx, hxy⟩ := hexact n y.1 y.2 (congrArg Subtype.val hy)
    exact ⟨(⟨x, hx⟩ : X n), Subtype.ext hxy⟩
  · refine (ModuleCat.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
    exact Subtype.ext (hinj n x.1 x.2 (congrArg Subtype.val hx))
  · refine (ModuleCat.epi_iff_surjective _).2 fun z ↦ ?_
    obtain ⟨y, hy, hyz⟩ := hsurj n z.1 z.2
    exact ⟨(⟨y, hy⟩ : Y n), Subtype.ext hyz⟩

end CochainComplex
