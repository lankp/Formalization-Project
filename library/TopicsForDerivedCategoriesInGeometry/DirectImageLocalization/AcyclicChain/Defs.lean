/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs

/-!
# Acyclic chains of ideals

Let `(R, 𝔪)` be a local ring and `f : Y ⟶ Spec R` a morphism from an algebraic space.  An acyclic
chain for `f` is a descending chain `𝒪_Y = I₀ ⊋ I₁ ⊇ I₂ ⊇ ⋯` of quasi-coherent ideals such that
`𝔪 Iⱼ ⊆ Iⱼ₊₁`, such that the ideals `Iⱼ` with `j ≥ 1` have no higher cohomology, and such that every
`𝔪ᵇ 𝒪_Y` contains some `Iⱼ`.

## Main definitions

* `DCAG.DirectImageLocalization.IsAcyclicChain`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 7.3.

## Tags

chain of ideals, acyclic, local ring
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits IsLocalRing
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]

/-- **Definition 7.3** (`def:acyclic-chain`): a chain `𝒪_Y = I₀ ⊋ I₁ ⊇ I₂ ⊇ ⋯` of ideals of `𝒪_Y`
satisfying the conditions (a), (b) and (c), for a morphism `f : Y ⟶ Spec R` to the spectrum of a
local ring `(R, 𝔪)`.

Source statement: "Let $(R,\mathfrak{m},k)$ be a Noetherian local ring.  Suppose
$f\colon Y \to \operatorname{Spec}(R)$ is a proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(R)} \cong \mathbf{R}f_\ast\mathcal{O}_Y$.  Consider a chain
$\mathcal{O}_Y = \mathcal{I}_0 \supsetneq \mathcal{I}_1 \supseteq \mathcal{I}_2 \supseteq \cdots$ of
ideals of $\mathcal{O}_Y$.  We use the following conditions on such a chain: (a) the inclusion
$\mathfrak{m}\mathcal{I}_{j-1} \subseteq \mathcal{I}_j$ holds for all $j \geq 1$; (b) the groups
$H^i(Y,\mathcal{I}_j)$ vanish for all $i > 0$ and $j \geq 1$; (c) for every $b \geq 1$, there exists
$j$ with $\mathcal{I}_j \subseteq \mathfrak{m}^b\mathcal{O}_Y$."

The conditions are used together.  They are stated for every morphism `f`: the hypotheses on `f` are
those of the results.  An ideal is a quasi-coherent submodule of `𝒪_Y`, which is the first field,
and `H^i(Y, I)` is the group of morphisms `𝒪_Y ⟶ I[i]` of `D(𝒪_Y)`. -/
@[paper Lan26m "def:acyclic-chain"]
structure IsAcyclicChain (f : Y ⟶ Affine.space U)
    (I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule) : Prop where
  /-- The submodules `Iⱼ` of `𝒪_Y` are quasi-coherent. -/
  isQuasicoherentOnSite (j : ℕ) : (I j).toSheafOfModules.IsQuasicoherentOnSite
  /-- The chain begins with `𝒪_Y`. -/
  zero : I 0 = ⊤
  /-- The ideal `I₁` is proper. -/
  one_ne_top : I 1 ≠ ⊤
  /-- The chain is descending. -/
  antitone : Antitone I
  /-- Condition (a): `𝔪 Iⱼ ⊆ Iⱼ₊₁`. -/
  smul_le (j : ℕ) : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS Y))
    (baseIdealSheaf f (maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) (I j) ≤ I (j + 1)
  /-- Condition (b): `Hⁱ(Y, Iⱼ) = 0` for `i > 0` and `j ≥ 1`. -/
  subsingleton_hom_shift (j : ℕ) (hj : 1 ≤ j) (i : ℤ) (hi : 0 < i) :
    Subsingleton (structureObj Y ⟶
      ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) 0).obj
        (I j).toSheafOfModules)⟦i⟧)
  /-- Condition (c): every `𝔪ᵇ 𝒪_Y` with `b ≥ 1` contains some `Iⱼ`. -/
  exists_le (b : ℕ) (hb : 1 ≤ b) :
    ∃ j, I j ≤ baseIdealSheaf f (maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b)

attribute [paper Lan26m "def:acyclic-chain-a"] IsAcyclicChain.smul_le
attribute [paper Lan26m "def:acyclic-chain-b"] IsAcyclicChain.subsingleton_hom_shift
attribute [paper Lan26m "def:acyclic-chain-c"] IsAcyclicChain.exists_le

end DCAG.DirectImageLocalization
