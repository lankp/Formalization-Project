/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjConeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Morphism.Nested
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Chart
public import SchemeTheory.ConstructionsOfSchemes.ProjPolynomialSections.GradedIso

/-!
# Sections on the standard charts of a homogeneous spectrum

## Main results

* `DCAG.AlgebraicGeometry.ProjChartSections.awayToSection_comp_awayι_appLE`: on the chart `Spec
  A_{(f)}`, the sections of `𝒪_{Proj A}` on `D₊(f)` are given by the inverse of
  `AlgebraicGeometry.Proj.awayToSection`.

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

/-- The inverse image of `D₊(f)` in the chart `Spec A_{(f)}` is the whole chart. -/
theorem awayι_preimage_basicOpen_self (hf : f ∈ 𝒜 d) (hd : 0 < d) :
    Proj.awayι 𝒜 f hf hd ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤ := by
  rw [Proj.awayι, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
    Scheme.Hom.preimage_top]

/-- The restriction of sections to an open `U` is the identification of `Γ(X, U)` with the global
sections of `U`. -/
theorem ι_appLE_top {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appLE U ⊤ (by simp) = U.topIso.inv :=
  (Scheme.Opens.ι_appLE ..).trans (Scheme.Opens.topIso_inv ..).symm

/-- For the top opens, `appLE` is the map on global sections. -/
theorem appLE_top_top {X Y : Scheme.{u}} (g : X ⟶ Y) (e : (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤) :
    g.appLE ⊤ ⊤ e = g.appTop := by
  have h : X.presheaf.map (homOfLE e).op = CategoryStruct.id Γ(X, ⊤) := by
    change X.presheaf.map (CategoryStruct.id (Opposite.op (⊤ : X.Opens))) = _
    exact X.presheaf.map_id _
  rw [Scheme.Hom.appLE, h]
  exact Category.comp_id _

/-- On the chart `Spec A_{(f)}`, the sections of `𝒪_{Proj A}` on `D₊(f)` are given by the inverse of
`AlgebraicGeometry.Proj.awayToSection`. -/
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
