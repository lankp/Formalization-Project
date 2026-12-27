/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Openness.Defs

/-!
# Membership in the Fourier–Mukai loci

The conditions for a point of the base to lie in the loci `fm(K)` and `FM(K)` of a kernel `K`, and
for two morphisms of algebraic spaces to be Fourier–Mukai partners.

## Main results

* `FourierMukai.Openness.mem_fmLocus_iff`, `FourierMukai.Openness.mem_FMLocus_iff`: membership in
  the loci `fm(K)` and `FM(K)`.
* `FourierMukai.Openness.areFourierMukaiPartners_iff`: Fourier–Mukai `S'`-partners.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Openness

open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- A point lies in `fm(K)` if and only if some representative of it has a fully faithful fibre
transform on `D_qc`. -/
theorem mem_fmLocus_iff {K : D B S hS (pullback f₁ f₂)} {p : Pts S'} :
    p ∈ fmLocus f₁ f₂ K ↔ ∃ x : Representative S', x.Represents p ∧
      FullyFaithfulOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) :=
  Iff.rfl

/-- A point lies in `FM(K)` if and only if some representative of it has a fibre transform that is
an equivalence on `D_qc`. -/
theorem mem_FMLocus_iff {K : D B S hS (pullback f₁ f₂)} {p : Pts S'} :
    p ∈ FMLocus f₁ f₂ K ↔ ∃ x : Representative S', x.Represents p ∧
      IsEquivalenceOn (Dqc _) (Dqc _) (IntegralTransform.fibreTransform f₁ f₂ x.hom K) :=
  Iff.rfl

/-- `Y₁` and `Y₂` are Fourier–Mukai `S'`-partners if and only if some `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
induces an equivalence `D_qc(Y₁) ⟶ D_qc(Y₂)`. -/
theorem areFourierMukaiPartners_iff {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'}
    {f₂ : Y₂ ⟶ S'} :
    AreFourierMukaiPartners f₁ f₂ ↔ ∃ K : D B S hS (pullback f₁ f₂), DbCoh _ K ∧
      IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) :=
  Iff.rfl

end FourierMukai.Openness
