/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/DerivedBaseChangeGlobal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.AffineScheme
import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic

/-!
# The induction principle for schemes with an open immersion

Let $Y$ be a quasi-compact and quasi-separated scheme. A property of the quasi-compact and
quasi-separated schemes with an open immersion into $Y$ holds for $Y$ if it holds for the affine
ones and for each one that is covered by two opens such that it holds for these and their
intersection ([Stacks, Tag 08DR]).

## Main results

* `DCAG.AlgebraicGeometry.InductionPrinciple.induction_isOpenImmersion`: the induction principle.

## References

* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.InductionPrinciple

/-- Let $Y$ be a quasi-compact and quasi-separated scheme and $P$ a property of schemes over $Y$.
Suppose that $P$ holds for the affine schemes with an open immersion into $Y$, and for a
quasi-compact and quasi-separated scheme $Z$ with an open immersion into $Y$ if it holds for two
open subschemes that cover $Z$ and for their intersection.  Then $P$ holds for $Y$. -/
theorem induction_isOpenImmersion {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (P : ∀ Z : Scheme.{u}, (Z ⟶ Y) → Prop)
    (affine : ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z] [IsAffine Z]
      (jZ : Z ⟶ Y) [AlgebraicGeometry.IsOpenImmersion jZ], P Z jZ)
    (cover : ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z]
      (jZ : Z ⟶ Y) [AlgebraicGeometry.IsOpenImmersion jZ] (U V : Z.Opens), U ⊔ V = ⊤ →
      P U.toScheme (U.ι ≫ jZ) → P V.toScheme (V.ι ≫ jZ) →
      P (U ⊓ V).toScheme ((U ⊓ V).ι ≫ jZ) → P Z jZ) :
    P Y (𝟙 Y) := by
  let Q (O : Y.Opens) : Prop := ∀ (Z : Scheme.{u}) [CompactSpace Z] [QuasiSeparatedSpace Z]
    (jZ : Z ⟶ Y) [IsOpenImmersion jZ], jZ.opensRange = O → P Z jZ
  suffices Q ⊤ from this Y (𝟙 Y) (by simp [Scheme.Hom.opensRange_of_isIso])
  refine induction_isCompact_open (X := Y) Q (fun O hO Z _ _ jZ _ hZ ↦ ?_)
    (fun O V hO hV hPO hPV hPOV Z _ _ jZ _ hZ ↦ ?_) ⊤ isCompact_univ
  · have : IsAffine (⊤ : Z.Opens).toScheme := jZ.isAffineOpen_iff_of_isOpenImmersion.mp
      (by rwa [Scheme.Hom.image_top_eq_opensRange, hZ])
    have : IsAffine Z := .of_isIso Z.topIso.inv
    exact affine Z jZ
  · have key (W : Y.Opens) (hW : W ≤ jZ.opensRange) (hc : IsCompact (jZ ⁻¹ᵁ W : Set Z))
        (hQ : Q W) : P (jZ ⁻¹ᵁ W).toScheme ((jZ ⁻¹ᵁ W).ι ≫ jZ) := by
      have : CompactSpace (jZ ⁻¹ᵁ W).toScheme := isCompact_iff_compactSpace.mp hc
      have : QuasiSeparatedSpace (jZ ⁻¹ᵁ W).toScheme :=
        quasiSeparatedSpace_of_quasiSeparated (jZ ⁻¹ᵁ W).ι
      refine hQ _ _ ?_
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hW]
    have hOZ : O ≤ jZ.opensRange := hZ ▸ le_sup_left
    have hVZ : (V : Y.Opens) ≤ jZ.opensRange := hZ ▸ le_sup_right
    have hc (W : Y.Opens) (hW : W ≤ jZ.opensRange) (h : IsCompact (W : Set Y)) :
        IsCompact (jZ ⁻¹ᵁ W : Set Z) :=
      jZ.isOpenEmbedding.isInducing.isCompact_preimage' h hW
    refine cover Z jZ (jZ ⁻¹ᵁ O) (jZ ⁻¹ᵁ V) ?_ (key O hOZ (hc O hOZ hO) hPO)
      (key V hVZ (hc V hVZ hV.isCompact) hPV) (key (O ⊓ V) (inf_le_left.trans hOZ) ?_ hPOV)
    · rw [← Scheme.Hom.preimage_sup, ← hZ, Scheme.Hom.preimage_opensRange]
    · exact QuasiSeparatedSpace.inter_isCompact _ _ (jZ ⁻¹ᵁ O).isOpen (hc O hOZ hO)
        (jZ ⁻¹ᵁ V).isOpen (hc V hVZ hV.isCompact)

end DCAG.AlgebraicGeometry.InductionPrinciple

end
