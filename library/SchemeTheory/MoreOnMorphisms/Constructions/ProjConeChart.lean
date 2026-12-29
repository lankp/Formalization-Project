/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjConeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective
public import SchemeTheory.Divisors.RelativeProj

/-!
# The cone projection on an affine chart

Let `A` and `B` be nonnegatively graded rings, `c : ConeData 𝒜 ℬ` cone data, and let
`π : L = Proj B ⟶ P = Proj A` be the cone projection, the morphism induced by the graded ring
homomorphism `ψ : A → B`. For `f` homogeneous of positive degree the standard open `D₊(ψ f)` is
the inverse image of `D₊(f)`, and both are affine: `D₊(f) = Spec A_{(f)}` and
`D₊(ψ f) = Spec B_{(ψ f)}` for the degree-zero localizations. This file shows that on those
charts `π` is `Spec` of the map `A_{(f)} ⟶ B_{(ψ f)}` of degree-zero localizations.

This is the analogue, for the cone projection, of Mathlib's
`AlgebraicGeometry.Proj.awayι_comp_map`, which does not apply here because `ψ` need not carry
the irrelevant ideal of `A` onto one generating that of `B` — only its radical, as the
implementation notes of `StacksFrontier/AlgebraicGeometry/Constructions/ProjAndSpec.lean` explain.

## Main results

* `DCAG.AlgebraicGeometry.ProjAndSpec.awayι_comp_pi`: **on the affine chart
  `Spec B_{(ψ f)}` of `L` the cone projection is `Spec` of
  `HomogeneousLocalization.Away.map ψ f`.**
* `DCAG.AlgebraicGeometry.ProjChartSections.awayToSection_comp_awayι_appLE`: the same
  bookkeeping for the chart of `Proj A` itself, which the previous statement is proved from:
  reading the sections of `𝒪_P` over `D₊(f)` on the chart `Spec A_{(f)}` inverts
  `AlgebraicGeometry.Proj.awayToSection`.

## Implementation notes

`appLE_congr_hom` transports `appLE` along an equality of morphisms: the equality cannot be
rewritten inside `appLE` directly, because the inequality of opens that `appLE` carries mentions
the morphism.

## References

* [Stacks Project, Tag 0EKG](https://stacks.math.columbia.edu/tag/0EKG)
* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjTwistChain DCAG.AlgebraicGeometry.RelativeProj

universe u w

namespace DCAG.AlgebraicGeometry.ProjChartSections

variable {A : Type u} {σ : Type w} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {f : A}

/-- The chart `Spec A_{(f)} ⟶ Proj A` has the standard open `D₊(f)` for inverse image of
`D₊(f)`: it is an isomorphism onto that open. -/
theorem awayι_preimage_basicOpen_self (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayι 𝒜 f hf hd ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤ := by
  rw [Proj.awayι, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
    Scheme.Hom.preimage_top]

/-- Restriction along the inclusion of an open, read as a map of sections over that open, is the
canonical identification of the sections of the open subscheme over `⊤`. -/
theorem ι_appLE_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

/-- Over the top open of both schemes, `appLE` is the map on global sections. -/
theorem appLE_top_top {X Y : Scheme.{u}} (g : X ⟶ Y) (e : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) :
    g.appLE ⊤ ⊤ e = g.appTop := by
  have h : X.presheaf.map (homOfLE e).op = CategoryStruct.id Γ(X, ⊤) := by
    change X.presheaf.map (CategoryStruct.id (Opposite.op (⊤ : X.Opens))) = _
    exact X.presheaf.map_id _
  rw [Scheme.Hom.appLE, h]
  exact Category.comp_id _

/-- On the chart `Spec A_{(f)}` the sections of `𝒪_P` over `D₊(f)` are read by the inverse of
the identification `AlgebraicGeometry.Proj.awayToSection` of `A_{(f)}` with those sections. -/
theorem awayToSection_comp_awayι_appLE (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayToSection 𝒜 f ≫ (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤
        (awayι_preimage_basicOpen_self 𝒜 hf hd).ge =
      (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv := by
  have hsplit : (Proj.awayι 𝒜 f hf hd).appLE (Proj.basicOpen 𝒜 f) ⊤
        (awayι_preimage_basicOpen_self 𝒜 hf hd).ge =
      (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ (by simp) ≫
        ((Proj.basicOpenIsoSpec 𝒜 f hf hd).inv).appLE ⊤ ⊤ (by simp) :=
    (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  have hhom : ((Proj.basicOpenIsoSpec 𝒜 f hf hd).hom).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).hom ≫
        Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top 𝒜 f
  have hcancel : ((Proj.basicOpenIsoSpec 𝒜 f hf hd).hom).appTop ≫
      ((Proj.basicOpenIsoSpec 𝒜 f hf hd).inv).appTop = CategoryStruct.id _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop]
  have hinvapp : ((Proj.basicOpenIsoSpec 𝒜 f hf hd).inv).appLE ⊤ ⊤ (by simp) =
      ((Proj.basicOpenIsoSpec 𝒜 f hf hd).inv).appTop := appLE_top_top _ _
  rw [hsplit, hinvapp, ι_appLE_top, ← Category.assoc,
    show Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv =
      (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 f))).inv ≫
        ((Proj.basicOpenIsoSpec 𝒜 f hf hd).hom).appTop from by
      rw [hhom, Iso.inv_hom_id_assoc],
    Category.assoc, hcancel, Category.comp_id]

end DCAG.AlgebraicGeometry.ProjChartSections

end
