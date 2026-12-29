/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.Relative
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.CohenMacaulay
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.FibrePartners

/-!
# The fibres of Fourier–Mukai partners

Let $f_i \colon Y_i \to S$, $i = 1, 2$, be proper flat morphisms to a Noetherian algebraic space
which are Fourier–Mukai $S$-partners.  For every morphism $\operatorname{Spec}(K) \to S$ from the
spectrum of a field, the fibres are Fourier–Mukai $K$-partners; so they have the same Krull
dimension, and one is Cohen–Macaulay (and equidimensional) if and only if the other is.

## Main results

* `DCAG.Invariance.dimension_fibre_eq` and
  `DCAG.Invariance.isCohenMacaulay_fibre_iff`: [Lan26k, Corollary 1.4 (1), (2)].
* `DCAG.Invariance.hasRelativeDimensionLE_iff`: [Lan26k, Corollary 1.4 (3)].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4.
* [Stacks] The Stacks Project, Tag 06LR.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform

universe u

namespace DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **Corollary 1.4** (`cor:intro_relative`), (1): the fibres of Fourier–Mukai partners have the
same Krull dimension.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose
$f_i\colon Y_i\to S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are
Fourier–Mukai $S$-partners. For every $s\in|S|$, write
$(Y_i)_s=Y_i\times_S\operatorname{Spec}(\kappa(s))$. (1) $\dim (Y_1)_s=\dim (Y_2)_s$ for every
$s\in|S|$".

It holds for the fibres over every morphism from the spectrum of a field to $S$; the printed case is
the one of the residue field $\operatorname{Spec}(\kappa(s)) \to S$ of a point, which is
`DCAG.Openness.residueRepresentative`. -/
@[paper Lan26k "cor:intro_relative" "(1)"]
theorem dimension_fibre_eq
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (s : Representative S') :
    dimension B S hS (pullback f₁ s.hom).1 (pullback f₁ s.hom).2 =
      dimension B S hS (pullback f₂ s.hom).1 (pullback f₂ s.hom).2 :=
  have h := dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ
    s
  dimension_eq_of_isEquivalenceOn (hk := s.contained) (σ := s.toBase)
    (BaseChange.isProperHom_snd hf₁) (BaseChange.isProperHom_snd hf₂) h.1 h.2

/-- **Corollary 1.4** (`cor:intro_relative`), (2): the fibres of Fourier–Mukai partners are
Cohen–Macaulay, respectively Cohen–Macaulay and equidimensional, at the same time.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose
$f_i\colon Y_i\to S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are
Fourier–Mukai $S$-partners. For every $s\in|S|$, write
$(Y_i)_s=Y_i\times_S\operatorname{Spec}(\kappa(s))$. [...] (2) $(Y_1)_s$ is Cohen–Macaulay if, and
only if, $(Y_2)_s$ is Cohen–Macaulay; the same holds for being Cohen–Macaulay and equidimensional".

It holds for the fibres over every morphism from the spectrum of a field to $S$; the printed case is
the one of the residue field $\operatorname{Spec}(\kappa(s)) \to S$ of a point, which is
`DCAG.Openness.residueRepresentative`. -/
@[paper Lan26k "cor:intro_relative" "(2)"]
theorem isCohenMacaulay_fibre_iff
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (s : Representative S') :
    (AlgebraicSpace.IsCohenMacaulay (pullback f₁ s.hom) ↔ AlgebraicSpace.IsCohenMacaulay
      (pullback f₂ s.hom)) ∧
      ((AlgebraicSpace.IsCohenMacaulay (pullback f₁ s.hom) ∧ IsEquidimensional (pullback f₁ s.hom))
        ↔
        (AlgebraicSpace.IsCohenMacaulay (pullback f₂ s.hom) ∧ IsEquidimensional
          (pullback f₂ s.hom))) :=
  have h := dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ
    s
  ⟨isCohenMacaulay_iff_of_isEquivalenceOn (hk := s.contained) (σ := s.toBase)
      (BaseChange.isProperHom_snd hf₁) (BaseChange.isProperHom_snd hf₂) h.1 h.2,
    isCohenMacaulay_and_isEquidimensional_iff_of_isEquivalenceOn (hk := s.contained)
      (σ := s.toBase) (BaseChange.isProperHom_snd hf₁) (BaseChange.isProperHom_snd hf₂) h.1 h.2⟩

/-- **Corollary 1.4** (`cor:intro_relative`), (3): Fourier–Mukai partners have relative dimension
$\leq d$ at the same time.

Source statement: "Let $S$ be a Noetherian algebraic space and $d\geq0$. Suppose
$f_i\colon Y_i\to S$ are proper flat morphisms of algebraic spaces. Assume that $Y_1$ and $Y_2$ are
Fourier–Mukai $S$-partners. [...] (3) $f_1$ has relative dimension $\leq d$ if, and only if, $f_2$
has relative dimension $\leq d$ (see [Stacks, Tag 04NH])."

Relative dimension $\leq d$ is AxiomMath's `AlgebraicGeometry.Space.HasRelativeDimensionLE`
(Stacks, Tag 06LR). -/
@[paper Lan26k "cor:intro_relative" "(3)"]
theorem hasRelativeDimensionLE_iff
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (d : ℕ) :
    HasRelativeDimensionLE d B S hS f₁.hom ↔ HasRelativeDimensionLE d B S hS f₂.hom := by
  rw [hasRelativeDimensionLE_iff_forall_dimension_fibre_le hf₁.2.1.1,
    hasRelativeDimensionLE_iff_forall_dimension_fibre_le hf₂.2.1.1]
  exact forall_congr' fun s ↦ by
    rw [dimension_fibre_eq hS' hf₁ hfl₁ hf₂ hfl₂ hE hΦ s]

end DCAG.Invariance
