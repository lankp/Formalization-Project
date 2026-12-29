/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineChartwiseBaseChangeSheafHomPseudoCoherent
public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.Rho

/-!
# `f^!` preserves `D^+_qc`

`dplusQc_upperShriek`: for a compactification `c : f = p ∘ j` with Noetherian target, `p^×`
preserves `D^+_qc` (Stacks 0E56, AxiomMath's `quasicoherentDerivedRightAdjoint_boundedBelow`) and so
does `Lj^*` (`j` étale).  This is [GL26, Lemma 5.14] (`lem:upper_shriek_preserves_Dplusqc`), whose
tagged form is `RelativelyQuasiPerfect.exists_isGE_upperShriek_obj`; it is used for Lemma 5.15.

## Main results

* `dplusQc_upperShriek`: `f^!` preserves `D^+_qc`.

## References

* [GL26] Lemma 5.14.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0E56.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **`f^!` preserves `D^+_qc`**: for a compactification `c : f = p ∘ j` with Noetherian target,
`p^×` preserves `D^+_qc` (Stacks 0E56) and so does `Lj^*` (`j` étale). -/
theorem dplusQc_upperShriek {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (c : Compactification f)
    (hXN : IsNoetherian B S hS B.contains_terminal X.1) (E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hE : DplusQc X E.obj) : DplusQc Y ((upperShriek c hXN.1 hXN.2.1).obj E).obj := by
  have hN := BaseChange.isNoetherianSpace_of_isProperHom c.p hXN c.isProper_p
  have hb : DerivedCategoryB.IsBoundedBelow
      ((upperTimes c.p (c.isQcqsHom_p hXN.1 hXN.2.1)).obj E).obj :=
    (quasicoherentDerivedRightAdjoint_boundedBelow B.contains_terminal c.p hN.1 hN.2.1 hXN.2.1
      hXN.1).1 E hE.1
  rw [upperShriek_eq c hXN.1 hXN.2.1 (c.isQcqsHom_p hXN.1 hXN.2.1)]
  exact ⟨isBoundedBelow_smallEtaleDerivedModulePullback_of_isEtale c.j
    (isEtale_of_isOpenImmersion B S hS c.isOpenImmersion_j) _ hb,
    ObjectProperty.FullSubcategory.property _⟩

end DCAG.Duality

#print axioms DCAG.Duality.dplusQc_upperShriek
