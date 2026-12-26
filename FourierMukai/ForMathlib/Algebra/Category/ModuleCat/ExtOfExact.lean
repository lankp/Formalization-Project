/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ProjectiveResolutionOfExact
public import FourierMukai.ForMathlib.CategoryTheory.Abelian.Projective.ExtCocycles
public import FourierMukai.ForMathlib.LinearAlgebra.HomSequence
public import FourierMukai.ForMathlib.RingTheory.LengthSubquotient
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic

/-!
# Ext of modules from an exact sequence of projective modules

For an exact sequence $\cdots \to X_1 \to X_0 \to Z \to 0$ of modules over a commutative ring
with projective $X_n$, and a module $K$, the length of $\operatorname{Ext}^n_R(Z, K)$ is that of
the cohomology of $\operatorname{Hom}_R(X, K)$, with cocycles and coboundaries as submodules of
linear maps.

## Main results

* `ModuleCat.length_ext_eq_of_exact`: the length of Ext from the exact sequence.

## Tags

Ext, projective resolution
-/

public section

universe u

open CategoryTheory Abelian

namespace ModuleCat

variable {R : Type u} [CommRing R] (X : ℕ → Type u) [∀ n, AddCommGroup (X n)]
  [∀ n, Module R (X n)] (d : ∀ n, X (n + 1) →ₗ[R] X n) (K : Type u) [AddCommGroup K] [Module R K]

variable (hd : ∀ n, d n ∘ₗ d (n + 1) = 0) {Z : Type u} [AddCommGroup Z] [Module R Z]
  (ε : X 0 →ₗ[R] Z) (hε : ε ∘ₗ d 0 = 0)
  (hexact : ∀ n, LinearMap.range (d (n + 1)) = LinearMap.ker (d n))
  (hexact₀ : LinearMap.range (d 0) = LinearMap.ker ε) (hsurj : Function.Surjective ε)
  [∀ n, Module.Projective R (X n)]

include hd hε hexact hexact₀ hsurj in
/-- For an exact sequence $\cdots \to X_1 \to X_0 \to Z \to 0$ of modules with projective $X_n$,
the length of $\operatorname{Ext}^n_R(Z, K)$ is the length of the cocycles modulo the coboundaries
of degree `n` of $\operatorname{Hom}_R(X, K)$. -/
theorem length_ext_eq_of_exact (n : ℕ) :
    Module.length R (Ext.{u} (ModuleCat.of R Z) (ModuleCat.of R K) n) =
      Module.length R (Module.homSeqCohomology X d K n) := by
  let P := projectiveResolutionOfExact X d hd ε hε hexact hexact₀ hsurj
  rw [P.length_ext_eq R (ModuleCat.of R K) n]
  have hD : ∀ m (g : P.complex.X m ⟶ ModuleCat.of R K),
      (P.homD R (ModuleCat.of R K) m g).hom = g.hom ∘ₗ d m := fun m g ↦ by
    rw [ProjectiveResolution.homD_apply, show P.complex.d (m + 1) m = ModuleCat.ofHom (d m) from
      chainComplexOfLinearMaps_d X d hd m]
    exact ModuleCat.hom_comp (ModuleCat.ofHom (d m)) g
  let e : (P.complex.X n ⟶ ModuleCat.of R K) ≃ₗ[R] (X n →ₗ[R] K) :=
    ModuleCat.homLinearEquiv (S := R) (M := ModuleCat.of R (X n)) (N := ModuleCat.of R K)
  refine Module.length_subquotient_congr e.toLinearMap e.injective ?_ ?_
  · refine Submodule.ext fun φ ↦ ⟨?_, fun hφ ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩
      have hg' : P.homD R (ModuleCat.of R K) n g = 0 := hg
      exact (hD n g).symm.trans (congrArg ModuleCat.Hom.hom hg')
    · have hφ' : φ ∘ₗ d n = 0 := hφ
      have h0 : P.homD R (ModuleCat.of R K) n (ModuleCat.ofHom φ) = 0 :=
        ModuleCat.hom_ext ((hD n (ModuleCat.ofHom φ)).trans hφ')
      exact ⟨ModuleCat.ofHom φ, h0, rfl⟩
  · rcases n with _ | m
    · exact Submodule.map_bot _
    · refine Submodule.ext fun φ ↦ ⟨?_, ?_⟩
      · rintro ⟨g, ⟨h, rfl⟩, rfl⟩
        exact ⟨h.hom, (hD m h).symm⟩
      · rintro ⟨ψ, rfl⟩
        exact ⟨P.homD R (ModuleCat.of R K) m (ModuleCat.ofHom ψ), ⟨_, rfl⟩,
          hD m (ModuleCat.ofHom ψ)⟩

end ModuleCat
