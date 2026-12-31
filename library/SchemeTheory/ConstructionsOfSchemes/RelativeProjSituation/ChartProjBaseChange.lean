/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjSituation/ChartProjBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.ChartHypothesisBaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Base change of `Proj` over affine opens of the base

Let `𝒜` and `𝒜'` be quasi-coherent graded algebras on `S` and `S'`, and let `Φ : g^* 𝒜 ⟶ 𝒜'` be a
homomorphism for a morphism `g : S' ⟶ S` which is an isomorphism in each degree `n ≥ 0`. For affine
opens `W` and `W' ≤ g⁻¹ W`, `Proj 𝒜'(W')` is the pullback of `Proj 𝒜(W)` along `W' ⟶ W`.

## Main results

* `isoSpec_inv_resLE`: for affine opens `W' ≤ g⁻¹W`, the restriction `W' ⟶ W` of `g` is `Spec` of
  `Γ(X, W) ⟶ Γ(Y, W')`.
* `isPullback_toSpecZero_gradedBaseChange`: `Proj 𝒜'(W')` is the pullback of `Proj 𝒜(W)` along `Spec
  𝒜'₀(W') ⟶ Spec 𝒜₀(W)`.
* `isPullback_projInclusionToOpen_gradedBaseChange`: for affine opens `W` of `S` and `W' ≤ g⁻¹W` of
  `S'`, `Proj 𝒜'(W') ⟶ W'` is the base change of `Proj 𝒜(W) ⟶ W` along `W' ⟶ W`.

## References

* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal

universe u

namespace DCAG.RelativeProj

/-- For affine opens `W' ≤ g⁻¹W`, the restriction `W' ⟶ W` of `g` is `Spec` of `Γ(X, W) ⟶ Γ(Y, W')`.
-/
theorem isoSpec_inv_resLE {X Y : Scheme.{u}} (g : Y ⟶ X) {W : X.Opens} {W' : Y.Opens}
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (h : W' ≤ g ⁻¹ᵁ W) :
    hW'.isoSpec.inv ≫ g.resLE W W' h = Spec.map (g.appLE W W' h) ≫ hW.isoSpec.inv := by
  rw [← cancel_mono W.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
    ← Category.assoc, IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι,
    IsAffineOpen.SpecMap_appLE_fromSpec g hW hW' h]

namespace Situation

variable {s s' : Situation.{u}} (g : s'.base ⟶ s.base)
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom
    (DCAG.Conormal.gradedPullback g s.algebra) s'.algebra)

/-- `Proj 𝒜'(W')` is the pullback of `Proj 𝒜(W)` along `Spec 𝒜'₀(W') ⟶ Spec 𝒜₀(W)` [Stacks, Tag
01N2]. -/
theorem isPullback_toSpecZero_gradedBaseChange (W : s.base.affineOpens)
    (W' : s'.base.affineOpens) (h : W'.1 ≤ g ⁻¹ᵁ W.1)
    (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ))) :
    IsPullback (AlgebraicGeometry.Proj.toSpecZero (s'.chartGrading W'))
      (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.1 W'.1 h)
        (irrelevant_le_gradedBaseChange g Φ W W' h hΦ))
      (Spec.map (CommRingCat.ofHom (gradedBaseChange g Φ W.1 W'.1 h).gradedZeroRingHom))
      (AlgebraicGeometry.Proj.toSpecZero (s.chartGrading W)) :=
  AlgebraicGeometry.Proj.isPullback_toSpecZero_map
    (irrelevant_le_gradedBaseChange g Φ W W' h hΦ)
    (isBaseChangeOnCharts_gradedBaseChange g Φ (isAffineOpen W) (isAffineOpen W') h hΦ)

/-- For affine opens `W` of `S` and `W' ≤ g⁻¹W` of `S'`, `Proj 𝒜'(W') ⟶ W'` is the base change of
`Proj 𝒜(W) ⟶ W` along `W' ⟶ W`. -/
@[ega "II 3.1.1" "more general"]
theorem isPullback_projInclusionToOpen_gradedBaseChange (W : s.base.affineOpens)
    (W' : s'.base.affineOpens) (h : W'.1 ≤ g ⁻¹ᵁ W.1)
    (hΦ : ∀ m : ℕ, IsIso (Φ.app (m : ℤ))) :
    IsPullback
      (AlgebraicGeometry.Proj.map (gradedBaseChange g Φ W.1 W'.1 h)
        (irrelevant_le_gradedBaseChange g Φ W W' h hΦ))
      (projInclusionToOpen s' W'.1 W'.2) (projInclusionToOpen s W.1 W.2)
      (g.resLE W.1 W'.1 h) := by
  have sq1 := (isPullback_toSpecZero_gradedBaseChange g Φ W W' h hΦ).flip
  have sq2 := (isPullback_specMap_baseHom_baseChange g Φ W.1 W'.1 (isAffineOpen W)
    (isAffineOpen W') h (hΦ 0)).flip
  have sq3 : IsPullback (Spec.map (g.appLE W.1 W'.1 h)) (isAffineOpen W').isoSpec.inv
      (isAffineOpen W).isoSpec.inv (g.resLE W.1 W'.1 h) :=
    IsPullback.of_vert_isIso
      ⟨(isoSpec_inv_resLE g (isAffineOpen W) (isAffineOpen W') h).symm⟩
  have key := (sq1.paste_vert sq2).paste_vert sq3
  rwa [Category.assoc, Category.assoc] at key

end Situation

end DCAG.RelativeProj

end
