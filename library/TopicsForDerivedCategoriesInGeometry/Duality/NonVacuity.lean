/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# The identity of a Noetherian algebraic space and its compactification

A proper morphism is its own Nagata compactification.  In particular the identity of a Noetherian
algebraic space satisfies the hypotheses under which the upper shriek functor is defined.

## Main definitions

* `Compactification.ofIsProper`: a proper morphism is its own Nagata compactification, with the
  identity as open immersion (AxiomMath's `isOpenImmersion_of_isIso`).

## Main results

* `isNoethSepFpHom_id`: the identity of a Noetherian algebraic space is a 1-morphism of
  `(Sp/S)_{Noeth,sep,fp}`, hence satisfies the hypotheses of Stacks 0E55 (`IsQcqsHom`).

The hypotheses of Lemma 2.22 of [GL26] (`lem:neeman187`) are satisfied by
`DCAG.Examples.nonempty_upperTimes_iso_upperShriek_hypotheses_satisfiable`.  That an
identity is separated, étale and quasi-compact, that étale morphisms are locally of finite
presentation (Stacks 0468) and that separated morphisms are quasi-separated (Stacks 03KK) are
AxiomMath
theorems.

## References

* [GL26] Lemma 2.22.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03KK, 0468, 0E55.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The trivial compactification `f = f ∘ 𝟙` of a proper morphism. -/
def Compactification.ofIsProper {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProper B S hS f.hom) : Compactification f where
  space := Y
  j := 𝟙 Y
  p := f
  isOpenImmersion_j := Space.isOpenImmersion_of_isIso B S hS (𝟙 Y.1)
  isProper_p := hf
  fac := Category.id_comp f

/-- The identity of a Noetherian algebraic space is a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`. -/
theorem isNoethSepFpHom_id
    {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) : IsNoethSepFpHom (𝟙 X) := by
  refine ⟨hX, hX, ?_, ?_⟩
  · rw [ObjectProperty.FullSubcategory.id_hom]
    exact isSeparated_of_isIso B S hS _
  · rw [ObjectProperty.FullSubcategory.id_hom]
    exact ⟨isLocallyOfFinitePresentation_of_isEtale B S hS (isEtale_of_isIso B S hS _),
      isQuasiCompact_of_isIso B S hS _,
      isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isIso B S hS _)⟩

end DCAG.Duality
