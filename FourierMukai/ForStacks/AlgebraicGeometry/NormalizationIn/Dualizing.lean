/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DualizingComplexScheme
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Basic

/-!
# Dualizing complexes on the normalization in an algebra over the function field

## Main results

* `AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_fromNormalizationIn`: for the
  normalization `g : V ⟶ W` in a finite algebra over the function field, `g^!` maps dualizing
  complexes to dualizing complexes.
* `AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_of_isProper`: the same for a
  proper morphism.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 9.16 (1) and
  9.17.
-/

public section

open CategoryTheory Stacks.Duality

universe u

namespace AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y : Scheme.{u}} [IsNoetherian W]

/-- **Lemma 9.17** (`lem:vanishing-finite-models`), the dualizing complex.

Source statement: "Moreover, $h^!\omega^\bullet_W$ is a dualizing complex on $Y$."

This holds for every proper morphism `h`; the scheme `Y` is then Noetherian. -/
@[paper Lan26m "lem:vanishing-finite-models" "(dualizing complex)"]
theorem exists_isDualizingComplex_properShriek_of_isProper (h : Y ⟶ W) [IsProper h] :
    ∃ _ : IsNoetherian Y, ∀ K : quasiCoherentDerivedCategory W,
      IsDualizingComplex K.obj → IsDualizingComplex ((properShriek h).obj K).obj := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian h
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian Y := ⟨⟩
  exact ⟨this, isDualizingComplex_properShriek h⟩

/-- **Lemma 9.16 (1)** (`lem:vanishing-hurwitz`), the dualizing complex.

Source statement: "Moreover, $g^!\omega^\bullet_W$ is a dualizing complex on $V$." -/
@[paper Lan26m "lem:vanishing-hurwitz" "(1, dualizing complex)"]
theorem exists_isDualizingComplex_properShriek_fromNormalizationIn [IsIntegral W]
    (hW : IsQuasiExcellentScheme W) {L : CommRingCat.{u}} [_root_.IsReduced L]
    (φ : W.functionField ⟶ L) (hφ : φ.hom.Finite) :
    ∃ _ : IsNoetherian (normalizationIn φ), ∀ K : quasiCoherentDerivedCategory W,
      IsDualizingComplex K.obj →
        IsDualizingComplex ((properShriek (fromNormalizationIn φ)).obj K).obj := by
  have := isFinite_fromNormalizationIn φ hφ hW
  exact exists_isDualizingComplex_properShriek_of_isProper (fromNormalizationIn φ)

end AlgebraicGeometry.Scheme
