/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleAffineAvoidance/AmpleFiniteSet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.Powers
public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.PropertiesOfSchemes.AmpleCluster.Basic

/-!
# Finite sets in an affine open: schemes with an ample invertible module

## Main results

* `DCAG.AmpleAffineAvoidance.isQuasiAffine_nvOpen`: the nonvanishing locus of a homogeneous element
  of positive degree of the section ring of an ample module is quasi-affine.
* `DCAG.AmpleAffineAvoidance.exists_affineOpen_containing_finite_of_ample`: a finite set of points
  of a scheme with an ample invertible module lies in an affine open, part (3) of [Stacks, Tag
  01ZY].
* `DCAG.AmpleAffineAvoidance.exists_affine_nvOpen_containing_finite_le_of_ample`: if nonvanishing
  loci form a basis of the topology, then a finite set in an open `W` lies in an affine nonvanishing
  locus contained in `W`, as in [Stacks, Tag 09NV].

## References

* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
* [Stacks Project, Tag 01PV](https://stacks.math.columbia.edu/tag/01PV)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 09NV](https://stacks.math.columbia.edu/tag/09NV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.GradedSections DCAG.SectionProduct DCAG.AmpleFiniteAvoidance

universe u

namespace DCAG.AmpleAffineAvoidance

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- Two homogeneous elements with the same nonvanishing locus have the same nonvanishing open. -/
theorem nvOpen_eq_of_nvLocus_eq {n m : ℕ} {s : powSections L n} {t : powSections L m}
    (h : nvLocus L s = nvLocus L t) : nvOpen L s = nvOpen L t :=
  TopologicalSpace.Opens.ext (by rw [coe_nvOpen, coe_nvOpen, h])

/-- Let `L` be ample and `a` of positive degree in the section ring. Every point of `X_a` lies in an
affine basic open of a function on `X_a`. -/
theorem exists_affine_basicOpen_mem (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d)
    (a : powSections L d) {x : X} (hx : x ∈ nvOpen L a) :
    ∃ f : Γ(X, nvOpen L a), IsAffineOpen (X.basicOpen f) ∧ x ∈ X.basicOpen f := by
  obtain ⟨n, hn, s, haff, hxs⟩ :=
    DCAG.AmpleTheory.IsAmple.exists_affine_nonvanishingOpen X L hL x
  obtain ⟨b, hb⟩ := DCAG.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L n s
  have hbopen : nvOpen L b = DCAG.AmpleTheory.powNonvanishingOpen X L n s :=
    TopologicalSpace.Opens.ext (by rw [coe_nvOpen, hb]; rfl)
  obtain ⟨m, a', b', hm, ha', hb'⟩ := exists_common_degree L hd hn a b
  have hUa : nvOpen L a' = nvOpen L a := nvOpen_eq_of_nvLocus_eq L ha'
  have hUb : nvOpen L b' = nvOpen L b := nvOpen_eq_of_nvLocus_eq L hb'
  obtain ⟨f, hf⟩ := exists_basicOpen_eq_inf
    (M := tensorPow L m)
    (globalSection X _ a') (globalSection X _ b')
    (U := nvOpen L a) (le_of_eq hUa.symm)
  refine ⟨f, ?_, ?_⟩
  · rw [hf]
    have key : nvOpen L a ⊓ nvOpen L b' = nvOpen L b ⊓ nvOpen L a' := by
      rw [hUb, hUa, inf_comm]
    rw [show (nvOpen L a ⊓ DCAG.NonvanishingOpen.nonvanishingOpen X
        (tensorPow L m) (globalSection X _ b')) =
        nvOpen L b ⊓ nvOpen L a' from key]
    exact DCAG.NonvanishingAffineIntersection.isAffineOpen_inf_nvOpen L a'
      (hbopen ▸ haff)
  · rw [hf]
    refine ⟨hx, ?_⟩
    have : x ∈ nvOpen L b' := by rw [hUb, hbopen]; exact hxs
    exact this

/-- Let `L` be ample and `a` of positive degree in the section ring. The nonvanishing locus of `a`
is quasi-affine. -/
theorem isQuasiAffine_nvOpen (hL : IsAmple X L) {d : ℕ} (hd : 1 ≤ d) (a : powSections L d) :
    (nvOpen L a).toScheme.IsQuasiAffine := by
  have hX : CompactSpace X := hL.1
  have hcpt : IsCompact ((nvOpen L a : X.Opens) : Set X) :=
    DCAG.NonvanishingAffineIntersection.isCompact_nonvanishingOpen
      (tensorPow L d) (globalSection X _ a)
  have hc : CompactSpace (nvOpen L a).toScheme := isCompact_iff_compactSpace.mp hcpt
  refine AlgebraicGeometry.Scheme.IsQuasiAffine.of_forall_exists_mem_basicOpen _ fun x ↦ ?_
  obtain ⟨f, haff, hxf⟩ := exists_affine_basicOpen_mem L hL hd a x.2
  have h1 := Scheme.Opens.ι_image_basicOpen_topIso_inv (nvOpen L a) f
  refine ⟨(nvOpen L a).topIso.inv f, ?_, ?_⟩
  · rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (nvOpen L a).ι, h1]
  · rw [← Scheme.Hom.preimage_image_eq (nvOpen L a).ι
      ((nvOpen L a).toScheme.basicOpen ((nvOpen L a).topIso.inv f)), h1]
    exact hxf

/-- A finite set in an open `W` of a scheme with an ample invertible module lies in an affine open
contained in `W`. -/
theorem exists_affineOpen_containing_finite_le_of_ample (hL : IsAmple X L) {E : Set X}
    (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X) ∧ U ≤ W := by
  obtain ⟨d, a, hd, hEa⟩ := DCAG.AmpleFiniteAvoidance.exists_nvLocus_containing_finite L hL hE
  have hQA := isQuasiAffine_nvOpen L hL hd a
  have hEU : E ⊆ ((nvOpen L a : X.Opens) : Set X) := by rw [coe_nvOpen]; exact hEa
  have hfin : ((nvOpen L a).ι.base ⁻¹' E).Finite :=
    hE.preimage (nvOpen L a).ι.isOpenEmbedding.injective.injOn
  obtain ⟨g, hg, hEg, hgW⟩ :=
    DCAG.AmpleCluster.exists_affine_basicOpen_of_finite_of_isQuasiAffine hfin
      ((nvOpen L a).ι ⁻¹ᵁ W) fun y hy ↦ hEW hy
  refine ⟨(nvOpen L a).ι ''ᵁ (nvOpen L a).toScheme.basicOpen g,
    (Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion (nvOpen L a).ι).mpr hg, fun e he ↦ ?_,
    (Scheme.Hom.image_mono _ hgW).trans (Scheme.Hom.image_preimage_le _ W)⟩
  have heU : e ∈ (nvOpen L a : X.Opens) := hEU he
  exact ⟨⟨e, heU⟩, hEg (show (nvOpen L a).ι.base ⟨e, heU⟩ ∈ E from he), rfl⟩

/-- A finite set of points of a scheme with an ample invertible module lies in an affine open. -/
@[stacks 01ZY "part (3)"]
theorem exists_affineOpen_containing_finite_of_ample (hL : IsAmple X L) {E : Set X}
    (hE : E.Finite) : ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X) := by
  obtain ⟨U, hU, hEU, -⟩ :=
    exists_affineOpen_containing_finite_le_of_ample L hL hE ⊤ fun _ _ ↦ trivial
  exact ⟨U, hU, hEU⟩

/-- Let `L` be ample, and let the nonvanishing loci of sections of positive powers of `L` form a
basis of the topology. A finite set in an open `W` lies in an affine `X_a ⊆ W` for some `a` of
positive degree in the section ring ([Stacks, Tag 09NV]). -/
theorem exists_affine_nvOpen_containing_finite_le_of_ample
    (hb : DCAG.AmpleTheory.IsBasisNonvanishing X L) (hL : IsAmple X L) {E : Set X}
    (hE : E.Finite) (W : X.Opens) (hEW : E ⊆ (W : Set X)) :
    ∃ (d : ℕ) (a : powSections L d), 1 ≤ d ∧ E ⊆ (nvOpen L a : Set X) ∧ nvOpen L a ≤ W ∧
      IsAffineOpen (nvOpen L a) := by
  obtain ⟨U, hU, hEU, hUW⟩ := exists_affineOpen_containing_finite_le_of_ample L hL hE W hEW
  exact DCAG.NonvanishingAffineIntersection.exists_affine_nvOpen_containing_finite_le
    L hb hE hU hEU hUW

end DCAG.AmpleAffineAvoidance
