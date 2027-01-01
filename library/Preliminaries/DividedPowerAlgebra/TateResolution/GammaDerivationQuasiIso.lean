/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DifferentialGradedAlgebra.SemiFreeHomogeneousLift
public import Preliminaries.DifferentialGradedAlgebra.SemiFreeHomogeneousQuasiIso
public import Preliminaries.DividedPowerAlgebra.TateResolution.GammaDerivationDifferential
public import Preliminaries.Tags.Attribute

/-!
# Γ-derivations and quasi-isomorphisms

For a graded divided power polynomial algebra $P\langle X\rangle$ with a differential, a
(surjective) quasi-isomorphism `U ⟶ V` of DG modules over $P\langle X\rangle$ induces a
(surjective) quasi-isomorphism
$\mathrm{Der}^\gamma_P(P\langle X\rangle,U)\to\mathrm{Der}^\gamma_P(P\langle X\rangle,V)$ of the
complexes of Γ-derivations ([Avr98, Corollary 6.2.4]). Following the source, this is
[Avr98, Proposition 6.2.3] combined with [Avr98, Proposition 1.3.2]: the Γ-derivations are the
homogeneous maps on the semi-free DG module of Γ-differentials.

## Main results

* `…exists_isGammaDerivation_comp_eq`, `…exists_isGammaDerivation_comp_sub_eq_differential`,
  `…exists_isGammaDerivation_eq_differential`: a surjection of DG modules induces a surjection on
  Γ-derivations, and a quasi-isomorphism induces a bijection on the homology of the Γ-derivations
  ([Avr98, Corollary 6.2.4]).

## Implementation notes

The complex of Γ-derivations is not bundled; the corollary is stated on elements, with the
differential `gammaDerivationDifferential` and the conventions of the module docstring of
`GammaDerivation`. The surjectivity in each degree is the lifting property of the free graded
module underlying the DG module of Γ-differentials,
`DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_eq`. The statement on `Hom` of
[Avr98, Proposition 1.3.2] enters on homogeneous maps,
as `DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_sub_eq_differential` and
`DifferentialGradedModule.IsSemiFree.exists_homogeneousMapDifferential_eq`.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Corollary 6.2.4.

## Tags

divided powers, derivation, quasi-isomorphism, semi-free
-/

public section

universe u v w

open CategoryTheory

namespace DividedPowers.TateResolution.GradedDividedPowerPolynomial

open DifferentialGradedModule

variable {R : Type u} {P : Type v} {A : Type w} [CommRing R] [Ring P] [Algebra R P] [Ring A]
  [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] [IsStrictlyGradedComm 𝒜]
  {γ : DividedPowerStructure 𝒜} {ι : P →ₐ[R] A} (G : GradedDividedPowerPolynomial 𝒜 γ ι)
  (d : A →ₗ[R] A) [IsDifferentialGradedAlgebra 𝒜 d] [IsCompatibleWithDifferential γ d]
  {U V : DifferentialGradedModule.{u, w, w} (regradedDifferentialGradedAlgebra 𝒜 d)}

/-- A chain Γ-derivation of homological degree `-n` is $\beta\circ d$ for a closed homogeneous
map `β` of degree `n` on the DG module of Γ-differentials. -/
theorem exists_compUniversalGammaDerivation_eq_of_gammaDerivationDifferential_eq_zero {n : ℤ}
    {ϑ : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading (-n) ϑ)
    (hc : gammaDerivationDifferential d U n ϑ = 0) :
    ∃ f : HomogeneousMap (regradedDifferentialGradedAlgebra 𝒜 d) (G.gammaDifferentials d) U n,
      homogeneousMapDifferential _ f = 0 ∧ (G.compUniversalGammaDerivation d U n f).1 = ϑ := by
  obtain ⟨f, hf⟩ := (G.bijective_comp_universalGammaDerivation d U n).2
    ⟨ϑ, mem_gammaDerivations.2 h⟩
  have hϑ : (G.compUniversalGammaDerivation d U n f).1 = ϑ := congrArg Subtype.val hf
  exact ⟨f, (G.homogeneousMapDifferential_eq_zero_iff d U f).2 (hϑ.symm ▸ hc), hϑ⟩

/-- **Corollary 6.2.4** [Avr98], surjectivity. A surjective homomorphism `β : U ⟶ V` of DG modules
over `A = P⟨X⟩` induces a surjection on the Γ-derivations of every degree.

Source statement: "If $U\to V$ is a (surjective) quasi-isomorphism of DG modules over $A\langle
X\rangle$, then so is $\mathrm{Der}^\gamma_A(A\langle X\rangle,U)\to\mathrm{Der}^\gamma_A(A\langle
X\rangle,V)$."

This is the word "surjective" of the conclusion: by [Avr98, Proposition 6.2.3 (4)] the Γ-derivations
are the homogeneous maps on the DG module of Γ-differentials, whose underlying graded module is
free, and those lift through a surjection by
`DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_eq`. No quasi-isomorphism is needed.
The complex of Γ-derivations is not bundled, so the sentence is rendered on elements by three
statements, with the differential `gammaDerivationDifferential`: this one, that the map is
surjective in each degree when `β` is surjective;
`exists_isGammaDerivation_comp_sub_eq_differential`, that every cocycle of the target is the image
of a cocycle up to a coboundary; and `exists_isGammaDerivation_eq_differential`, that a cocycle
whose image is a coboundary is a coboundary. The last two are AxiomMath's criterion
`DifferentialGradedModule.IsQuasiIsomorphism` in elementwise form. The conventions (right
modules, cohomological degrees, a Γ-derivation of homological degree `-n` having cohomological
degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.4" "(surjectivity), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_comp_eq (β : U ⟶ V) (hβ : Function.Surjective β.toFun) {n : ℤ}
    {ϑ' : A →ₗ[R] V.M} (h' : G.IsGammaDerivation V.grading (-n) ϑ') :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-n) ϑ ∧ β.toFun ∘ₗ ϑ = ϑ' := by
  obtain ⟨f', hf'⟩ := (G.bijective_comp_universalGammaDerivation d V n).2
    ⟨ϑ', mem_gammaDerivations.2 h'⟩
  obtain ⟨f, hf⟩ := IsSemiFree.exists_homogeneousMap_comp_eq β hβ f'
  refine ⟨_, mem_gammaDerivations.1 (G.compUniversalGammaDerivation d U n f).2, ?_⟩
  rw [← G.compUniversalGammaDerivation_compHomogeneousMap d β f,
    show β.compHomogeneousMap f = f' from Subtype.ext hf, hf']

/-- **Corollary 6.2.4** [Avr98], quasi-isomorphism, surjectivity on homology. For a
quasi-isomorphism `β : U ⟶ V` of DG modules over `A = P⟨X⟩`, every chain Γ-derivation `ϑ'` into `V`
is `β ∘ ϑ` for a chain Γ-derivation `ϑ` into `U`, up to the differential of a Γ-derivation into `V`.

Source statement: "If $U\to V$ is a (surjective) quasi-isomorphism of DG modules over $A\langle
X\rangle$, then so is $\mathrm{Der}^\gamma_A(A\langle X\rangle,U)\to\mathrm{Der}^\gamma_A(A\langle
X\rangle,V)$."

The complex of Γ-derivations is not bundled: this is the surjectivity on homology of the map induced
by `β`, on elements, with the differential `gammaDerivationDifferential`. The conventions (right
modules, cohomological degrees, a Γ-derivation of homological degree `-n` having cohomological
degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.4"
  "(surjectivity on homology), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_comp_sub_eq_differential (β : U ⟶ V)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ϑ' : A →ₗ[R] V.M} (h' : G.IsGammaDerivation V.grading (-n) ϑ')
    (hc : gammaDerivationDifferential d V n ϑ' = 0) :
    ∃ ϑ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-n) ϑ ∧
      gammaDerivationDifferential d U n ϑ = 0 ∧
      ∃ υ : A →ₗ[R] V.M, G.IsGammaDerivation V.grading (-(n - 1)) υ ∧
        ϑ' - β.toFun ∘ₗ ϑ = gammaDerivationDifferential d V (n - 1) υ := by
  obtain ⟨f', hf'c, rfl⟩ :=
    G.exists_compUniversalGammaDerivation_eq_of_gammaDerivationDifferential_eq_zero d h' hc
  obtain ⟨f, hf, g, hg⟩ :=
    IsSemiFree.exists_homogeneousMap_comp_sub_eq_differential.{u, w, w}
      (fun k hk ↦ cohomologicalGrade_of_pos 𝒜 hk) β hβq hf'c
  refine ⟨_, mem_gammaDerivations.1 (G.compUniversalGammaDerivation d U n f).2, ?_,
    _, mem_gammaDerivations.1 (G.compUniversalGammaDerivation d V (n - 1) g).2, ?_⟩
  · rw [G.gammaDerivationDifferential_compUniversalGammaDerivation d U f, hf]
    exact LinearMap.zero_comp _
  · rw [G.gammaDerivationDifferential_compUniversalGammaDerivation d V g, hg,
      compUniversalGammaDerivation_val, compUniversalGammaDerivation_val, LinearMap.sub_comp,
      LinearMap.comp_assoc]

/-- **Corollary 6.2.4** [Avr98], quasi-isomorphism, injectivity on homology. For a quasi-isomorphism
`β : U ⟶ V` of DG modules over `A = P⟨X⟩`, a chain Γ-derivation `ϑ` into `U` whose image `β ∘ ϑ` is
the differential of a Γ-derivation into `V` is the differential of a Γ-derivation into `U`.

Source statement: "If $U\to V$ is a (surjective) quasi-isomorphism of DG modules over $A\langle
X\rangle$, then so is $\mathrm{Der}^\gamma_A(A\langle X\rangle,U)\to\mathrm{Der}^\gamma_A(A\langle
X\rangle,V)$."

The complex of Γ-derivations is not bundled: this is the injectivity on homology of the map induced
by `β`, on elements, with the differential `gammaDerivationDifferential`. The conventions (right
modules, cohomological degrees, a Γ-derivation of homological degree `-n` having cohomological
degree `n`) are those of the module docstring of `GammaDerivation`.

This is the case of coefficients in degree zero: the print allows a DG algebra $A$ of coefficients,
here it is the ring `P`. The variables have positive degree. -/
@[paper Avr98 "6.2.4"
  "(injectivity on homology), coefficients in degree 0, variables in positive degree"]
theorem exists_isGammaDerivation_eq_differential (β : U ⟶ V)
    (hβq : QuasiIso ((DifferentialGradedModule.forgetToCochainComplex _).map β)) {n : ℤ}
    {ϑ : A →ₗ[R] U.M} (h : G.IsGammaDerivation U.grading (-n) ϑ)
    (hc : gammaDerivationDifferential d U n ϑ = 0)
    {υ' : A →ₗ[R] V.M} (hυ' : G.IsGammaDerivation V.grading (-(n - 1)) υ')
    (hb : β.toFun ∘ₗ ϑ = gammaDerivationDifferential d V (n - 1) υ') :
    ∃ υ : A →ₗ[R] U.M, G.IsGammaDerivation U.grading (-(n - 1)) υ ∧
      ϑ = gammaDerivationDifferential d U (n - 1) υ := by
  obtain ⟨f, hfc, rfl⟩ :=
    G.exists_compUniversalGammaDerivation_eq_of_gammaDerivationDifferential_eq_zero d h hc
  obtain ⟨g', hg'⟩ := (G.bijective_comp_universalGammaDerivation d V (n - 1)).2
    ⟨υ', mem_gammaDerivations.2 hυ'⟩
  have hg : (homogeneousMapDifferential _ g').1 = β.toFun ∘ₗ f.1 :=
    G.eq_of_comp_universalGammaDerivation_eq d (homogeneousMapDifferential _ g').2.2
      (β.compHomogeneousMap f).2.2 (by
        rw [← G.gammaDerivationDifferential_compUniversalGammaDerivation d V g', hg', ← hb,
          compUniversalGammaDerivation_val, LinearMap.comp_assoc])
  obtain ⟨g, hgU⟩ := IsSemiFree.exists_homogeneousMapDifferential_eq.{u, w, w}
    (fun k hk ↦ cohomologicalGrade_of_pos 𝒜 hk) β hβq hfc hg
  refine ⟨_, mem_gammaDerivations.1 (G.compUniversalGammaDerivation d U (n - 1) g).2, ?_⟩
  rw [G.gammaDerivationDifferential_compUniversalGammaDerivation d U g, hgU]
  exact G.compUniversalGammaDerivation_val d U _

end DividedPowers.TateResolution.GradedDividedPowerPolynomial
