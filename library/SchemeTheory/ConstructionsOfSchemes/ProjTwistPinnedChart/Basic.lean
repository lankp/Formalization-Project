/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistPinnedChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartAlphaInstance
public import SchemeTheory.ConstructionsOfSchemes.ProjF1DegreeOneChart.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio

/-!
# The twist on a morphism to a standard open

Let `𝒜` be a graded ring, `r` a homogeneous element of degree `d` and `g : Y ⟶ Proj 𝒜` a morphism
with image in `D₊(r)`. Then the inverse image of the section `r` of `𝒪(d)` is a basis of `g^*𝒪(d)`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.chartFactor`: the morphism `g` as a morphism to the
  open where `𝒪(d)` is invertible.
* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.pinnedFrameIso`: the isomorphism of `𝒪_Y` with
  `g^*𝒪(d)` that sends `1` to the inverse image of `r`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.nvOpen_pullbackDegreeSection_eq_top`: the inverse
  image of `r` vanishes nowhere.
* `DCAG.AlgebraicGeometry.ProjTwistPinnedChart.bijective_smul_pullbackDegreeSection`: over each open
  of `Y`, multiplication with it is bijective.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01MV](https://stacks.math.columbia.edu/tag/01MV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.MorphismsIntoProj
open DCAG.AlgebraicGeometry.ProjChartAlphaInstance
open DCAG.ProjectiveFromSections (nvOpen resT)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistPinnedChart

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {Y : Scheme.{u}} {d : ℕ}

/-! ### Reading the morphism as a morphism into `U_d` -/

/-- If `g` has image in `D₊(r)` with `r` homogeneous of degree `d`, then it has image in the union
of the opens `D₊(s)` with `s` of degree `d`. -/
theorem preimage_degreeOpen_eq_top {r : A} (hr : r ∈ 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 r = ⊤) :
    g ⁻¹ᵁ degreeOpen 𝒜 d = ⊤ :=
  top_le_iff.mp (hg.ge.trans ((Opens.map g.base).map
    (homOfLE (AlgebraicGeometry.Proj.basicOpen_le_degreeOpen 𝒜 hr))).le)

/-- The morphism `g` as a morphism to the union of the opens `D₊(s)` with `s` of degree `d`. -/
def chartFactor {r : A} (hr : r ∈ 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 r = ⊤) :
    Y ⟶ (degreeOpen 𝒜 d).toScheme :=
  ProjF1DegreeOneChart.opensHomEquiv (degreeOpen 𝒜 d)
    ⟨g, preimage_degreeOpen_eq_top 𝒜 hr g hg⟩

/-- The composite of `chartFactor` with the inclusion is `g`. -/
@[simp] theorem toProj_chartFactor {r : A} (hr : r ∈ 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 r = ⊤) :
    toProj 𝒜 (chartFactor 𝒜 hr g hg) = g :=
  congrArg Subtype.val
    ((ProjF1DegreeOneChart.opensHomEquiv (X := Y) (degreeOpen 𝒜 d)).symm_apply_apply
      ⟨g, preimage_degreeOpen_eq_top 𝒜 hr g hg⟩)

/-! ### Freeness of rank one, pinned on the pulled-back section -/

/-- The inverse image of the section `r` of `𝒪(d)` vanishes nowhere on `Y`. -/
theorem nvOpen_pullbackDegreeSection_eq_top (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) :
    nvOpen (pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ))
        (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r) = ⊤ :=
  top_le_iff.mp (le_nonvanishingOpen_pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r
    (by rw [toProj_chartFactor]; exact hg.ge))

/-- Over each open `W` of `Y`, the inverse image of the section `r` is a basis of the sections of
`g^*𝒪(d)`. -/
theorem bijective_smul_pullbackDegreeSection (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) (W : Y.Opens) :
    Function.Bijective fun a : Γ(Y, W) ↦
      a • resT W (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r) :=
  DCAG.NonvanishingSpelling.bijective_smul Y
    (pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ))
    (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r)
    (le_top.trans_eq (nvOpen_pullbackDegreeSection_eq_top 𝒜 r g hg).symm)

/-! ### The freeness as a named isomorphism, still pinned -/

/-- The morphism `𝒪_Y ⟶ g^*𝒪(d)` that sends `1` to the inverse image of the section `r`. -/
def pinnedFrameHom (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) :
    SheafOfModules.unit Y.ringCatSheaf ⟶ pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ) :=
  (DCAG.NonvanishingSpelling.toSheafOfModules Y
      (pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ))).unitHomEquiv.symm
    ((DCAG.NonvanishingSpelling.sectionsEquiv Y
        (pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ))).symm
      (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r))

/-- On sections this morphism is multiplication with the inverse image of `r`. -/
theorem pinnedFrameHom_app (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) (W : Y.Opens) (a : Γ(Y, W)) :
    Scheme.Modules.Hom.app (pinnedFrameHom 𝒜 r g hg) W a
      = a • resT W (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r) :=
  DCAG.NonvanishingSpelling.unitHom_app Y
    (pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ))
    (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r) W a

/-- This morphism is an isomorphism. -/
theorem isIso_pinnedFrameHom (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) :
    IsIso (pinnedFrameHom 𝒜 r g hg) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun W ↦
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr ?_
  have h := bijective_smul_pullbackDegreeSection 𝒜 r g hg W
  refine ⟨fun x y hxy ↦ h.1 ?_, fun z ↦ ?_⟩
  · exact ((pinnedFrameHom_app 𝒜 r g hg W x).symm.trans hxy).trans
      (pinnedFrameHom_app 𝒜 r g hg W y)
  · obtain ⟨a, ha⟩ := h.2 z
    exact ⟨a, (pinnedFrameHom_app 𝒜 r g hg W a).trans ha⟩

/-- The isomorphism `𝒪_Y ≅ g^*𝒪(d)` that sends `1` to the inverse image of the section `r`. -/
def pinnedFrameIso (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
      pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ) :=
  have := isIso_pinnedFrameHom 𝒜 r g hg
  asIso (pinnedFrameHom 𝒜 r g hg)

/-- The morphism of this isomorphism. -/
@[simp] theorem pinnedFrameIso_hom (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) :
    (pinnedFrameIso 𝒜 r g hg).hom = pinnedFrameHom 𝒜 r g hg := rfl

/-- The inverse of the isomorphism sends `a • r` to `a`, over each open `W` of `Y`. -/
theorem pinnedFrameIso_inv_smul_resT (r : 𝒜 d) (g : Y ⟶ AlgebraicGeometry.Proj 𝒜)
    (hg : g ⁻¹ᵁ AlgebraicGeometry.Proj.basicOpen 𝒜 (r : A) = ⊤) (W : Y.Opens) (a : Γ(Y, W)) :
    (pinnedFrameIso 𝒜 r g hg).inv.val.app (op W)
        (a • resT W (pullbackDegreeSection 𝒜 (chartFactor 𝒜 r.2 g hg) r)) = a :=
  (congrArg
      (fun z : Γ(pullbackTwist 𝒜 (chartFactor 𝒜 r.2 g hg) (d : ℤ), W) ↦
        (pinnedFrameIso 𝒜 r g hg).inv.val.app (op W) z)
      (pinnedFrameHom_app 𝒜 r g hg W a)).symm.trans
    (congrArg
      (fun φ : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
          SheafOfModules.unit Y.ringCatSheaf => φ.val.app (op W) a)
      (pinnedFrameIso 𝒜 r g hg).hom_inv_id)

end DCAG.AlgebraicGeometry.ProjTwistPinnedChart

end
