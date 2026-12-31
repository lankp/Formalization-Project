/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleComposition
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryProducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorLeftPropertyP
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.DifferentialGradedAlgebra.SemiFreeComplex
public import Preliminaries.DividedPowerAlgebra.TateResolution.AdjoinHomogeneousCycleEquiv
public import Preliminaries.DividedPowerAlgebra.TateResolution.CoefficientChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.DerivationExtension
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradeHomologySequence
public import Preliminaries.DividedPowerAlgebra.TateResolution.MinimalAlgebraResolution

/-!
# Examples of the structures on graded families of submodules

The zero differential, the identity and the zero derivation are examples of the differentials, the
chain maps, the quasi-isomorphisms and the derivations used for Tate resolutions.

## Main results

* `DCAG.Examples.isGradeDifferential_zero`, `DCAG.Examples.isGradedComplex_zero`:
  the zero differential.
* `DCAG.Examples.isGradeChainMap_id`, `DCAG.Examples.isGradeQuasiIso_id`: the
  identity of a complex.
* `DCAG.Examples.isShortExactPair_id_zero`: the sequence $0 \to A \to A \to 0 \to 0$.
* `DCAG.Examples.isCoefficientChange_id`: the identity of a graded divided power polynomial
  algebra.
* `DCAG.Examples.isStageDerivation_zero`, `DCAG.Examples.isDualDerivation_zero`: the
  zero derivation.
* `DCAG.Examples.nonempty_chainEquiv_refl`: an algebra over itself, with the identity.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 6.1.
-/

public section

open DifferentialGraded DividedPowers DividedPowers.TateResolution

universe u v

namespace DCAG.Examples

section Complexes

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  {dA : A →ₗ[R] A}

/-- Zero is a differential on every family of submodules. -/
theorem isGradeDifferential_zero : IsGradeDifferential 𝒜 0 where
  map_mem n _ _ := zero_mem (𝒜 n)
  map_zero_grade _ _ := rfl
  map_map _ _ _ := rfl

/-- The identity is a chain map. -/
theorem isGradeChainMap_id : IsGradeChainMap 𝒜 dA 𝒜 dA LinearMap.id where
  map_mem _ _ hx := hx
  map_differential _ _ _ := rfl

/-- The sequence $0 \to A \to A \to 0 \to 0$ of modules with differentials is exact. -/
theorem isShortExactPair_id_zero (h : IsGradeDifferential 𝒜 dA) :
    IsShortExactPair 𝒜 dA 𝒜 dA (fun _ ↦ (⊥ : Submodule R A)) 0 LinearMap.id 0 where
  left := h
  middle := h
  right := isGradeDifferential_zero _
  chainMap_left := isGradeChainMap_id 𝒜
  chainMap_right := ⟨fun _ _ _ ↦ zero_mem _, fun _ _ _ ↦ rfl⟩
  injective _ _ _ hx := hx
  exact _ y hy := ⟨fun _ ↦ ⟨y, hy, rfl⟩, fun _ ↦ rfl⟩
  surjective n _ hc := ⟨0, zero_mem (𝒜 n), ((Submodule.mem_bot R).1 hc).symm⟩

end Complexes

section Modules

variable {Q : Type u} [CommRing Q] {M : Type v} [AddCommGroup M] [Module Q M]
  (ℳ : ℕ → Submodule Q M)

/-- A module with homogeneous pieces and the zero differential is a complex. -/
theorem isGradedComplex_zero : IsGradedComplex ℳ 0 where
  map_mem n _ _ := zero_mem (ℳ n)
  map_grade_zero _ _ := rfl
  map_map _ := rfl

/-- The identity of a module with a differential is a quasi-isomorphism. -/
theorem isGradeQuasiIso_id (dM : M →ₗ[Q] M) : IsGradeQuasiIso ℳ dM ℳ dM LinearMap.id where
  map_mem_grade _ _ hm := hm
  map_differential _ := rfl
  exists_differential_eq _ _ _ _ y hy hdy := ⟨y, hy, hdy⟩
  exists_map_add_differential n y hy hdy :=
    ⟨y, hy, hdy, 0, zero_mem (ℳ (n + 1)), (map_zero dM).trans (sub_self y).symm⟩

end Modules

section DividedPowerPolynomials

variable {R : Type*} {P : Type*} {A : Type*} [CommRing R] [CommRing P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)

/-- The identity is a change of coefficients. -/
theorem isCoefficientChange_id :
    G.IsCoefficientChange G (RingHom.id P) (Function.Embedding.refl _) (RingHom.id A) where
  varDegree_eq _ := rfl
  map_coefficient _ := rfl
  map_generator _ := rfl
  map_mem h := h
  map_dpow _ _ _ := rfl

/-- The zero map is a derivation of every degree $-n$ on every stage. -/
theorem isStageDerivation_zero (d : A →ₗ[R] A) (V : Finset G.Variable) (n : ℕ) :
    G.IsStageDerivation d V n 0 :=
  .zero G V n

/-- At a variable $S_\beta$ below $S_\alpha$ the derivation dual to $S_\alpha$ is zero. -/
theorem isDualDerivation_zero [LinearOrder G.Variable] [LocallyFiniteOrderBot G.Variable]
    (d : A →ₗ[R] A) {a b : G.Variable} (hab : b < a) : G.IsDualDerivation d a (fun _ ↦ 0) b 0 where
  isStageDerivation := .zero G _ _
  apply_eq _ _ _ _ := rfl
  eq_zero _ := rfl
  apply_generator h := absurd h hab.ne

end DividedPowerPolynomials

/-- An algebra over itself is isomorphic to itself, as a complex over the algebra. -/
theorem nonempty_chainEquiv_refl {R : Type u} [CommRing R] (A : StrictCommDGAlgebra.{u, v} R) :
    Nonempty (StrictCommDGAlgebra.Under.ChainEquiv id (.refl A) (.refl A)) :=
  ⟨.refl _⟩

end DCAG.Examples
