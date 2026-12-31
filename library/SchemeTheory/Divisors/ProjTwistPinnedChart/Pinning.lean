/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistPinnedChart/Pinning.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycleMatch
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistPinnedChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Basic

/-!
# Pullback of the twisting sheaf along a morphism given by global sections

Let `f : 𝒜 → Γ(Y, ⊤)` be a ring homomorphism that gives a morphism `g : Y ⟶ Proj 𝒜`, and let `r`
have positive degree `d` with `f r = 1`. Then the section of the pullback of `𝒪(d)` given by an
element `a` of degree `d` is `f a` times the one given by `r`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.appLE_awayToSection_fromOfGlobalSections`: pullback
  along `g` of a function on a basic open.
* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.resT_pullbackDegreeSection_eq_app_smul`

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartCocycleMatch
open DCAG.ProjGlobalSectionsAppTop
open DCAG.ProjectiveFromSections (resT)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistPinnedChart

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : Scheme.{u}} {d : ℕ} {t : A}

/-! ### Functions on a basic open -/

/-- The morphism given by `f` pulls back a function on the basic open of `t` to its image under
`projAwayHom 𝒜 f` on the basic open of `f t`. -/
theorem appLE_awayToSection_fromOfGlobalSections_basicOpen (f : A →+* Γ(Y, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) (h0d : 0 < d) (hd : t ∈ 𝒜 d)
    (z : Away 𝒜 t) :
    (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf).appLE
          (AlgebraicGeometry.Proj.basicOpen 𝒜 t) (Y.basicOpen (f t))
          (AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf h0d hd).ge
        ((AlgebraicGeometry.Proj.awayToSection 𝒜 t).hom z) = projAwayHom 𝒜 f z := by
  have h1 := topIso_inv_resLE_appTop (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf)
    (U := AlgebraicGeometry.Proj.basicOpen 𝒜 t) (V := Y.basicOpen (f t))
    (AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf h0d hd).ge
  rw [AlgebraicGeometry.Proj.fromOfGlobalSections_resLE 𝒜 f hf h0d hd] at h1
  have h2 := toBasicOpenOfGlobalSections_appTop 𝒜 f h0d hd
  have h3 := (congrArg (fun k ↦ (AlgebraicGeometry.Proj.basicOpenIsoAway 𝒜 t hd h0d).hom ≫ k)
    h1).symm.trans h2
  have h5 := (cancel_mono ((Y.basicOpen (f t)).topIso.inv)).mp ((Category.assoc _ _ _).trans h3)
  exact CategoryTheory.ConcreteCategory.congr_hom h5 z

/-- The statement of `appLE_awayToSection_fromOfGlobalSections_basicOpen` on a smaller open. -/
theorem appLE_awayToSection_fromOfGlobalSections (f : A →+* Γ(Y, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) (h0d : 0 < d) (hd : t ∈ 𝒜 d)
    {g : Y ⟶ AlgebraicGeometry.Proj 𝒜}
    (hgeq : g = AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf) {V : Y.Opens}
    (hle : V ≤ g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 t) (hV : V ≤ Y.basicOpen (f t))
    (z : Away 𝒜 t) :
    g.appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 t) V hle
        ((AlgebraicGeometry.Proj.awayToSection 𝒜 t).hom z)
      = (Y.presheaf.map (homOfLE hV).op).hom (projAwayHom 𝒜 f z) := by
  subst hgeq
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (Scheme.Hom.appLE_map (AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf)
      (AlgebraicGeometry.Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf h0d hd).ge
      (homOfLE hV).op) ((AlgebraicGeometry.Proj.awayToSection 𝒜 t).hom z)
  rw [CategoryTheory.comp_apply,
    appLE_awayToSection_fromOfGlobalSections_basicOpen 𝒜 f hf h0d hd z] at h
  exact h.symm

/-- If `f t = 1`, then `projAwayHom 𝒜 f` maps `p / t ^ k` to `f p`. -/
theorem projAwayHom_mk_of_app_eq_one (f : A →+* Γ(Y, ⊤)) (hd : t ∈ 𝒜 d) (h1 : f t = 1) (k : ℕ)
    (p : A) (hp : p ∈ 𝒜 (k • d)) :
    projAwayHom 𝒜 f (Away.mk 𝒜 hd k p hp) = resTop (Y.basicOpen (f t)) (f p) := by
  have hv : resTop (Y.basicOpen (f t)) (f t) * 1 = 1 := by
    rw [h1, map_one, mul_one]
  rw [projAwayHom_apply_mk_of_mul_eq_one 𝒜 f hd k p hp hv, one_pow, mul_one]

/-! ### Sections of the twisting sheaf -/

/-- Let `f r = 1`. On every open `V` of `Y`, the section of the pullback of `𝒪(d)` given by `a` is
`f a` times the one given by `r`. -/
theorem resT_pullbackDegreeSection_eq_app_smul (f : A →+* Γ(Y, ⊤))
    (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤) (h0d : 0 < d) (r a : 𝒜 d)
    (h1 : f (r : A) = 1) {g : Y ⟶ AlgebraicGeometry.Proj 𝒜}
    (hgeq : g = AlgebraicGeometry.Proj.fromOfGlobalSections 𝒜 f hf)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) (V : Y.Opens) :
    resT V (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) a)
      = resTop V (f (a : A)) •
        resT V (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r) := by
  have hbo : Y.basicOpen (f (r : A)) = ⊤ := by
    rw [h1]; exact Y.basicOpen_of_isUnit isUnit_one
  have hVb : V ≤ Y.basicOpen (f (r : A)) := le_top.trans hbo.ge
  have hV : V ≤ toProj 𝒜 (chartFactor 𝒜 r.2 g hg) ⁻¹ᵁ
      AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) := by
    rw [toProj_chartFactor]; exact le_top.trans hg.ge
  refine (resTop_pullbackDegreeSection_eq_smul 𝒜 (chartFactor 𝒜 r.2 g hg) a r hV).trans ?_
  refine congrArg
    (fun z ↦ z • resT V (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r)) ?_
  refine (appLE_awayToSection_fromOfGlobalSections 𝒜 f hf h0d r.2
    ((toProj_chartFactor 𝒜 r.2 g hg).trans hgeq) hV hVb _).trans ?_
  rw [projAwayHom_mk_of_app_eq_one 𝒜 f r.2 h1 1 (a : A) (by simp),
    resTop_resTop hVb]

end DCAG.AlgebraicGeometry.ProjTwistPinnedChart

end
