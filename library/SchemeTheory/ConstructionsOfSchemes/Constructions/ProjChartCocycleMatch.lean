/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjChartCocycleMatch.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.TwistSectionOn
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartAlphaInstance
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.ConstructionsOfSchemes.ProjDegreeOneTriv.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjInclusionDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Basic

/-!
# The transition functions of the pulled back twist and of the invertible module

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `X = Proj(A)`, `d > 0`, and let `U_d = ⋃_{f ∈ 𝒜 d} D₊(f) ⊆
X`. Let `Y` be a scheme, `L` an invertible `𝒪_Y`-module, `ψ : A^{(d)} → Γ_*(Y, L)` a graded map and
`φ : Y ⟶ U_d` the morphism glued from the charts of `ψ`. For `f ∈ 𝒜 d` let `m f` be the pullback of
the section of `f`. Then `m f / m g = ψ(f) / ψ(g)` where `ψ(g)` does not vanish, so there is an
isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L` with `α(m f) = ψ(f)` ([Stacks, Tag 01N8]).

## Main results

* `DCAG.AlgebraicGeometry.ProjChartCocycleMatch.resTop_degreeSection_eq_smul`: On `D₊(q)` the
  degree-`d` section of `p` is the fraction `p/q` times the degree-`d` section of `q`, for two
  homogeneous elements of one common degree `d`.
* `DCAG.AlgebraicGeometry.ProjChartCocycleMatch.resTop_pullbackDegreeSection_eq_smul`: Over an open
  that is mapped into `D₊(f_j)`, the pullback of the section of `f_i` is `φ^♯(f_i/f_j)` times that
  of the section of `f_j`.
* `DCAG.AlgebraicGeometry.ProjChartCocycleMatch.lift_mk_one_eq_ratio`: The value of the ring map of
  the chart on the fraction `f/g` is the ratio `ψ(f)/ψ(g)`.
* `DCAG.AlgebraicGeometry.ProjChartCocycleMatch.matching_pullbackDegreeSection`: The pullbacks `m f`
  of the sections of degree `d` and the sections `ψ(f)` have the same transition functions on the
  covering `W`.
* `DCAG.AlgebraicGeometry.ProjChartCocycleMatch.alphaGlued` and `…alphaGlued_hom_app_top`: the
  isomorphism `α` for the glued `φ`, with `α(m f) = ψ(f)`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.MorphismToProj (HomogeneousRatios)
open DCAG.TensorPowerTrivialize (resTop)
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u w

namespace DCAG.AlgebraicGeometry.ProjChartCocycleMatch

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### Pulling a section back commutes with shrinking the open downstairs -/

/-- The pullback of a section is compatible with restriction on the source. -/
theorem resTop_pullbackSectionHom {X Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (U : X.Opens) {V V' : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) (h' : V' ≤ f ⁻¹ᵁ U) (hV : V' ≤ V)
    (a : Γ(M, U)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hV).op
        (pullbackSectionHom f M U V h a)
      = pullbackSectionHom f M U V' h' a :=
  (PresheafOfModules.map_comp_apply (((Scheme.Modules.pullback f).obj M).val)
    (homOfLE h).op (homOfLE hV).op _).symm.trans
    (PresheafOfModules.congr_map_apply _ (Subsingleton.elim _ _) _)

/-! ### The ratio of two degree-`d` sections on a standard open -/

section Proj

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}}

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- `𝒪(d)` on `Proj 𝒜`, as a module on the scheme. -/
abbrev twistDeg : (AlgebraicGeometry.Proj 𝒜).Modules := twistingSheaf 𝒜 (d : ℤ)

/-- On `D₊(q)` the degree-`d` section of `p` is the fraction `p/q` times the degree-`d` section of
`q`, for two homogeneous elements of one common degree `d`. -/
theorem resTop_degreeSection_eq_smul {p q : A} (hp : p ∈ 𝒜 d) (hq : q ∈ 𝒜 d) :
    resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d ⟨p, hp⟩)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 q)
      = (AlgebraicGeometry.Proj.awayToSection 𝒜 q).hom
            (Away.mk 𝒜 hq 1 p (by simpa using hp)) •
        resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d ⟨q, hq⟩)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 q) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have hdeg : ∀ (r : A) (hr : r ∈ 𝒜 d),
      (resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d ⟨r, hr⟩)
        (AlgebraicGeometry.Proj.basicOpen 𝒜 q)).1 x = Localization.mk r 1 :=
    fun r hr ↦ degreeSection_apply 𝒜 d ⟨r, hr⟩ _
  have hR : ((AlgebraicGeometry.Proj.awayToSection 𝒜 q).hom
          (Away.mk 𝒜 hq 1 p (by simpa using hp)) •
        resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d ⟨q, hq⟩)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 q)).1 x =
      HomogeneousLocalization.val
          (((AlgebraicGeometry.Proj.awayToSection 𝒜 q).hom
            (Away.mk 𝒜 hq 1 p (by simpa using hp))).1 x) *
        (resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d ⟨q, hq⟩)
          (AlgebraicGeometry.Proj.basicOpen 𝒜 q)).1 x := rfl
  have hval : HomogeneousLocalization.val
      (((AlgebraicGeometry.Proj.awayToSection 𝒜 q).hom
        (Away.mk 𝒜 hq 1 p (by simpa using hp))).1 x) =
      Localization.mk p ⟨q ^ 1, _⟩ := rfl
  rw [hdeg p hp, hR, hval, hdeg q hq, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp; ring))

/-! ### The same identity, pulled back along a morphism through `U_d` -/

/-- The restriction to an open of `Y` of a pulled-back degree-`d` section is the pullback of that
section read over the open. -/
theorem resTop_pullbackDegreeSection (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (e : 𝒜 d)
    (V : Y.Opens) :
    resTop (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ e) V
      = pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ)) ⊤ V (by simp)
          (degreeSection 𝒜 d e) :=
  resTop_pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ)) ⊤ (by simp) (by simp)
    le_top (degreeSection 𝒜 d e)

/-- Over an open that is mapped into `D₊(f_j)`, the pullback of the section of `f_i` is
`φ^♯(f_i/f_j)` times that of the section of `f_j`. -/
theorem resTop_pullbackDegreeSection_eq_smul (φ : Y ⟶ (degreeOpen 𝒜 d).toScheme) (i j : 𝒜 d)
    {V : Y.Opens} (hV : V ≤ toProj 𝒜 φ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A)) :
    resTop (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ i) V
      = (toProj 𝒜 φ).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A)) V hV
          ((AlgebraicGeometry.Proj.awayToSection 𝒜 (j : A)).hom
            (Away.mk 𝒜 j.2 1 (i : A) (by simp)))
        • resTop (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ j) V := by
  have key : ∀ e : 𝒜 d, resTop (pullbackTwist 𝒜 φ (d : ℤ)) (pullbackDegreeSection 𝒜 φ e) V
      = pullbackSectionHom (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ))
          (AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A)) V hV
          (resTop (twistDeg 𝒜 (d := d)) (degreeSection 𝒜 d e)
            (AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A))) := fun e ↦ by
    rw [resTop_pullbackDegreeSection]
    exact (pullbackSectionHom_map (toProj 𝒜 φ) (twistingSheaf 𝒜 (d : ℤ)) ⊤
      (AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A)) le_top V hV (by simp)
      (degreeSection 𝒜 d e)).symm
  rw [key i, key j, resTop_degreeSection_eq_smul 𝒜 i.2 j.2]
  exact pullbackSectionHom_smul _ _ _ _ _ _ _

end Proj

/-! ### The matching condition -/

section Match

open DCAG.AlgebraicGeometry.ProjChartAlpha
open DCAG.AlgebraicGeometry.ProjChartFromRatios.VeroneseSections

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- The value of the ring map of the chart on the fraction `f/g` is the ratio `ψ(f)/ψ(g)`. -/
theorem lift_mk_one_eq_ratio (ψ : VeroneseSections 𝒜 d L) (hd : 0 < d) {f g : A} (hf : f ∈ 𝒜 d)
    (hg : g ∈ 𝒜 d) {V : Y.Opens}
    (hV : V ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow hg 1)) :
    (ψ.homogeneousRatios hg hV).lift hd (Away.mk 𝒜 hg 1 f (by simpa using hf))
      = ψ.ratio hg hV 1 (ψ.pow hf 1) := by
  have hfd : f ∈ 𝒜 (1 * d) := by simpa using hf
  rw [(ψ.homogeneousRatios hg hV).lift_mk hd 1 f (by simpa using hf) ⟨f, hfd⟩ rfl]
  change ψ.ratio hg hV 1 (ψ.toFun 1 ⟨f, hfd⟩) = _
  rw [ψ.toFun_eq_pow hf 1 ⟨f, hfd⟩ (pow_one f).symm]

variable (ψ : VeroneseSections 𝒜 d L) (hd : 0 < d)
  {φ : Y ⟶ (degreeOpen 𝒜 d).toScheme} {W : 𝒜 d → Y.Opens}
  (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
  (hcover : ⨆ g : 𝒜 d, W g = ⊤)
  (hglue : ∀ g : 𝒜 d, (W g).ι ≫ φ = ψ.toDegreeOpen g.2 (hWle g) hd)

include hglue

/-- Over `W g` the morphism into `Proj 𝒜` is the chart of `g`. -/
theorem ι_comp_toProj (g : 𝒜 d) :
    (W g).ι ≫ toProj 𝒜 φ = (ψ.homogeneousRatios g.2 (hWle g)).chartToProj hd := by
  rw [show (W g).ι ≫ toProj 𝒜 φ = ((W g).ι ≫ φ) ≫ (degreeOpen 𝒜 d).ι from
    (Category.assoc _ _ _).symm, hglue g]
  exact (ψ.homogeneousRatios g.2 (hWle g)).toProj_toDegreeOpen hd

include hcover

/-- `W g` maps into the standard open `D₊(g)`, since the pair is compatible with `ψ`
([Stacks, Tag 01N8], (a)). -/
theorem le_preimage_basicOpen (g : 𝒜 d) :
    W g ≤ toProj 𝒜 φ ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (g : A) :=
  (hWle g).trans
    (ProjChartGluing.preimage_basicOpen_eq_nonvanishingOpen 𝒜 hd ψ hWle hcover hglue g).ge

/-- `φ^♯` of the fraction `f_i/f_j`, over `W j`, is the ratio `ψ(f_i)/ψ(f_j)`. -/
theorem appLE_awayToSection_eq_ratio (i j : 𝒜 d) :
    (toProj 𝒜 φ).appLE (AlgebraicGeometry.Proj.basicOpen 𝒜 (j : A)) (W j)
        (le_preimage_basicOpen 𝒜 ψ hd hWle hcover hglue j)
        ((AlgebraicGeometry.Proj.awayToSection 𝒜 (j : A)).hom
          (Away.mk 𝒜 j.2 1 (i : A) (by simp)))
      = ψ.ratio j.2 (hWle j) 1 (ψ.pow i.2 1) := by
  rw [ProjChartGluing.appLE_awayToSection (ψ.homogeneousRatios j.2 (hWle j)) hd
    (ι_comp_toProj 𝒜 ψ hd hWle hglue j) (le_preimage_basicOpen 𝒜 ψ hd hWle hcover hglue j)]
  exact lift_mk_one_eq_ratio 𝒜 ψ hd i.2 j.2 (hWle j)

/-- The pullbacks `m f` of the sections of degree `d` and the sections `ψ(f)` have the same
transition functions on the covering `W`. -/
theorem matching_pullbackDegreeSection :
    Matching (pullbackDegreeSection 𝒜 φ) (fun g : 𝒜 d ↦ ψ.pow g.2 1) W := by
  intro i j
  refine ⟨ψ.ratio j.2 (hWle j) 1 (ψ.pow i.2 1), ?_, ?_⟩
  · rw [resTop_pullbackDegreeSection_eq_smul 𝒜 φ i j
      (le_preimage_basicOpen 𝒜 ψ hd hWle hcover hglue j),
      appLE_awayToSection_eq_ratio 𝒜 ψ hd hWle hcover hglue i j]
  · exact ψ.resTop_eq_ratio_smul j.2 (hWle j) 1 (ψ.pow i.2 1)

end Match

/-! ### The isomorphism `α` for the glued morphism -/

section Alpha

open DCAG.AlgebraicGeometry.ProjChartAlpha
open DCAG.AlgebraicGeometry.ProjChartCocycle

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- The isomorphism `α : φ⁎𝒪_{U_d}(d) ≅ L^{⊗ 1}` for the glued morphism `φ`, with every hypothesis
discharged: `DCAG.AlgebraicGeometry.ProjChartAlphaInstance.alpha` applied to
`DCAG.AlgebraicGeometry.ProjChartCocycle.glued`, whose `hglue` is `ι_glued` and whose `hmatch` is
`matching_pullbackDegreeSection`. -/
def alphaGlued (ψ : VeroneseSections 𝒜 d L) (hd : 0 < d) {W : 𝒜 d → Y.Opens}
    (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
    (hcover : ⨆ g : 𝒜 d, W g = ⊤) :
    pullbackTwist 𝒜 (glued 𝒜 ψ hd hWle hcover) (d : ℤ) ≅ tensorPow L 1 :=
  alpha 𝒜 hd ψ hWle hcover (ι_glued 𝒜 ψ hd hWle hcover)
    (matching_pullbackDegreeSection 𝒜 ψ hd hWle hcover (ι_glued 𝒜 ψ hd hWle hcover))

/-- The isomorphism `α` for the glued morphism sends the pullback of the section of `f` to `ψ(f)`,
for every `f ∈ 𝒜 d`. -/
theorem alphaGlued_hom_app_top (ψ : VeroneseSections 𝒜 d L) (hd : 0 < d) {W : 𝒜 d → Y.Opens}
    (hWle : ∀ g : 𝒜 d, W g ≤ nonvanishingOpen Y (tensorPow L 1) (ψ.pow g.2 1))
    (hcover : ⨆ g : 𝒜 d, W g = ⊤) (f : 𝒜 d) :
    (alphaGlued 𝒜 ψ hd hWle hcover).hom.app ⊤
        (pullbackDegreeSection 𝒜 (glued 𝒜 ψ hd hWle hcover) f) = ψ.pow f.2 1 :=
  alpha_hom_app_top 𝒜 hd ψ hWle hcover (ι_glued 𝒜 ψ hd hWle hcover) _ f

end Alpha

end DCAG.AlgebraicGeometry.ProjChartCocycleMatch
