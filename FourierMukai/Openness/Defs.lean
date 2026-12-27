/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Defs
public import FourierMukai.IntegralTransform.Defs

/-!
# The Fourier–Mukai loci of an integral transform, and Fourier–Mukai partners

The loci of the results of [GL26] stated in `Preprints/`: the points of the base at which the
integral transform of a kernel on `Y₁ ×_{S'} Y₂` is fully faithful, or an equivalence; and the
Fourier–Mukai partners.  It holds definitions only; their API is in `FourierMukai/Openness/` and in
`FourierMukai/Statements/Notions.lean`, which imports this file.

## Main definitions

* `FourierMukai.Openness.fmLocus`, `FourierMukai.Openness.FMLocus`: the loci `fm(K)`
  and `FM(K)`.
* `FourierMukai.Openness.AreFourierMukaiPartners`: Fourier–Mukai `S'`-partners.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **`fm(K)`** (Definition 12.1, `def:fm_locus`), for any morphisms `f_i : Y_i ⟶ S'` and any
`K ∈ D(Y₁ ×_{S'} Y₂)`: the points `p ∈ |S'|` at which `Φ_K` is fully faithful, i.e. for which
`Φ_{L(t')^*K}` is fully faithful on `D_qc` for *some* representative `t : Spec k ⟶ S'` of `p`.
GL26 defines the locus for `f₁`, `f₂` proper and `K ∈ D_qc` (`fmLocusOfIsProper`); the set
makes sense without these hypotheses, and every result about it assumes them.

The source statement is quoted at `fmLocusOfIsProper`. -/
@[paper GL26 "def:fm_locus" "(fm) for any morphisms f_i and any K"]
def fmLocus (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)}

/-- **`FM(K)`** (Definition 12.1, `def:fm_locus`), for any morphisms `f_i : Y_i ⟶ S'` and any
`K ∈ D(Y₁ ×_{S'} Y₂)`: the points at which `Φ_K` is an equivalence, i.e. `Φ_{L(t')^*K}` is an
equivalence on `D_qc` for some representative `t`.  As for `fmLocus`, GL26's hypotheses are
those of `FMLocusOfIsProper`.

The source statement is quoted at `FMLocusOfIsProper`. -/
@[paper GL26 "def:fm_locus" "(FM) for any morphisms f_i and any K"]
def FMLocus (K : D B S hS (pullback f₁ f₂)) : Set (Pts S') :=
  {p | ∃ x : Representative S', x.Represents p ∧
    IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K)}

variable {f₁ f₂}

end FourierMukai.Openness

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

open FourierMukai.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Fourier–Mukai `S'`-partners** (GL26 §1, before Theorem 1.2, `thm:fm_locus`): `Y₁` and `Y₂`
(over `S'` by `f₁`, `f₂`) are Fourier–Mukai `S'`-partners if there exists
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` such that `Φ_K : D_qc(Y₁) ⟶ D_qc(Y₂)` is an equivalence.  GL26 makes
the definition for `f₁`, `f₂` proper and flat. -/
def AreFourierMukaiPartners {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') :
    Prop :=
  ∃ K : D B S hS (pullback f₁ f₂), DbCoh _ K ∧
    IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)

end FourierMukai.Openness
