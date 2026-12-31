/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.AlgebraicGeometry.Blowup.Basic
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.Defs
public import SchemeTheory.PropertiesOfSchemes.Regular
import Preliminaries.CommutativeAlgebra.Blowup.SecondCentreFactorization
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
import Preliminaries.MoreOnAlgebra.AffineBlowup.RegularLocalRing
import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
import Preliminaries.MoreOnAlgebra.Projective.Invertible
import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
import Preliminaries.MoreOnAlgebra.TorResidueField
import SchemeTheory.ConstructionsOfSchemes.CompactOpenSuperset
import SchemeTheory.Divisors.AffineBlowUpComparison
import SchemeTheory.Divisors.AffineBlowupCharts
import SchemeTheory.Divisors.ChartSectionRing
import SchemeTheory.Divisors.FittingIdeals.Basic
import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
import SchemeTheory.Divisors.Transform.Birational
import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
import SchemeTheory.MorphismsOfSchemes.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# The blowup of a regular local ring in its closed point

The blowup of the spectrum of a domain in a nonzero ideal is an integral scheme, birational over the
base, and an isomorphism outside the centre.  The blowup of a regular local ring in its closed point
is regular.

## Main results

* `DCAG.Blowup.isIntegral_blowUpSpec` and `DCAG.Blowup.isBirational_toSpec`.
* `DCAG.Blowup.mem_isoOpen_toSpec`: the blowup is an isomorphism outside the centre.
* `DCAG.Blowup.isRegular_blowUpSpec_maximalIdeal`: the blowup of a regular local ring of positive
  dimension in its closed point is regular.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02ND, 02OS and 0BIQ.

## Tags

blowup, regular local ring, birational morphism
-/

public section

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace DCAG.Blowup

variable {R : Type u} [CommRing R]

/-- The centre is not zero if the ideal is not. -/
private theorem ofIdealTop_map_ne_bot {I : Ideal R} (hI : I ≠ ⊥) :
    Scheme.IdealSheafData.ofIdealTop
      (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) ≠ ⊥ := fun h ↦ by
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom := fun r r' h ↦ by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom h
  have h1 := congrArg (fun J : (Spec (CommRingCat.of R)).IdealSheafData ↦
    J.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩) h
  exact hI ((Ideal.map_eq_bot_iff_of_injective hinj).1
    (by simpa [Scheme.IdealSheafData.ofIdealTop_ideal] using h1))

/-- The blowup of $\operatorname{Spec} R$ as `Proj` of the Rees algebra is the blowup of the ideal
sheaf. -/
private theorem exists_iso_blowUp (I : Ideal R) :
    ∃ φ : blowUpSpec I ≅ AlgebraicGeometry.blowUp (Scheme.IdealSheafData.ofIdealTop
        (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)),
      φ.hom ≫ AlgebraicGeometry.blowUpToBase _ = toSpec I :=
  let ⟨φ⟩ := nonempty_over_iso_blowUpToBase R I
  ⟨(Over.forget _).mapIso φ, Over.w φ.hom⟩

/-- The blowup of the spectrum of a domain in a nonzero ideal is integral ([Stacks, Tag 02ND]). -/
theorem isIntegral_blowUpSpec [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    IsIntegral (blowUpSpec I) := by
  obtain ⟨φ, -⟩ := exists_iso_blowUp I
  have := isIntegral_blowUp _ (ofIdealTop_map_ne_bot hI)
  exact IsIntegral.of_isIso φ.inv

/-- The blowup of the spectrum of a domain in a nonzero ideal is birational. -/
theorem isBirational_toSpec [IsDomain R] {I : Ideal R} (hI : I ≠ ⊥) :
    IsBirational (toSpec I) := by
  obtain ⟨φ, hφ⟩ := exists_iso_blowUp I
  have h : IsBirational φ.hom := isBirational_of_isIso_morphismRestrict _ ⊤ inferInstance
    (fun _ _ ↦ trivial) fun _ _ ↦ trivial
  exact hφ ▸ h.comp (isBirational_blowUpToBase _ (ofIdealTop_map_ne_bot hI))

/-- Composition with an isomorphism does not change the open subsets over which a morphism is an
isomorphism. -/
private theorem isIso_iso_hom_comp_morphismRestrict {X Y Z : Scheme.{u}} (φ : X ≅ Y) {f : Y ⟶ Z}
    {U : Z.Opens} (hU : IsIso (f ∣_ U)) : IsIso ((φ.hom ≫ f) ∣_ U) := by
  have h : IsIso (φ.hom ∣_ f ⁻¹ᵁ U ≫ f ∣_ U) := inferInstance
  rw [morphismRestrict_comp]
  exact h

/-- The blowup of $\operatorname{Spec} R$ in `I` is an isomorphism over a neighbourhood of every
point outside $V(I)$ ([Stacks, Tag 02OS]). -/
theorem mem_isoOpen_toSpec {I : Ideal R} {x : Spec (CommRingCat.of R)} (hx : ¬I ≤ x.asIdeal) :
    x ∈ (toSpec I).isoOpen := by
  obtain ⟨φ, hφ⟩ := exists_iso_blowUp I
  refine (toSpec I).mem_isoOpen_iff.2 ⟨Closeds.compl (Scheme.IdealSheafData.ofIdealTop
    (I.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)).support, fun h ↦ hx fun r hr ↦ ?_, ?_⟩
  · rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Scheme.mem_zeroLocus_iff] at h
    have h1 := h _ (Ideal.mem_map_of_mem _ hr)
    rw [basicOpen_eq_of_affine', CommRingCat.hom_inv_apply] at h1
    exact not_not.1 h1
  · exact hφ ▸ isIso_iso_hom_comp_morphismRestrict φ (isIso_blowUp_restrict_compl_support _)

/-- The charts of the blowup of a regular local ring in its closed point are regular rings. -/
private theorem isRegularRing_affineBlowup_maximalIdeal [IsRegularLocalRing R] {n : ℕ}
    (hR : ringKrullDim R = n + 1) {x : Fin (n + 1) → R}
    (hx : Ideal.span (Set.range x) = maximalIdeal R) (j : Fin (n + 1)) :
    IsRegularRing (affineBlowup (maximalIdeal R) (x j)) := by
  have hf : Ideal.span (Set.range (x ∘ Equiv.swap 0 j)) = maximalIdeal R := by
    rw [(Equiv.swap 0 j).surjective.range_comp, hx]
  have := IsRegularLocalRing.isDomain R
  have : IsRegularRing R := ((IsLocalRing.isRegularRing_tfae (R := R)).out 1 3).1 ‹_›
  by_cases h0 : x j = 0
  · have : Subsingleton (Localization.Away (x j)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (x j)) ⟨1, by simp [h0]⟩
    exact ⟨fun q hq ↦ absurd (Subsingleton.elim _ _) hq.ne_top⟩
  have hreg := isH1Regular_of_span_range_eq_maximalIdeal (n := n + 1) (by exact_mod_cast hR) hf
  have : IsRegularRing (R ⧸ Ideal.span (Set.range (x ∘ Equiv.swap 0 j))) := by
    rw [hf]
    let := Ideal.Quotient.field (maximalIdeal R)
    infer_instance
  have h := isRegularRing_affineBlowup _ hreg (by simpa using h0)
  rwa [hf, Function.comp_apply, Equiv.swap_apply_left] at h

/-- The blowup of a regular local ring of dimension $n + 1$ in its closed point is regular. -/
theorem isRegular_blowUpSpec_maximalIdeal [IsRegularLocalRing R] {n : ℕ}
    (hR : ringKrullDim R = n + 1) : IsRegular (blowUpSpec (maximalIdeal R)) := by
  obtain ⟨x, hx, -⟩ :=
    IsRegularLocalRing.exists_isKoszulRegular_span_eq_maximalIdeal_of_ringKrullDim_eq
      (R := R) (c := n + 1) (by exact_mod_cast hR)
  have hm (i) : x i ∈ maximalIdeal R := hx ▸ Ideal.subset_span ⟨i, rfl⟩
  intro y
  obtain ⟨j, w, rfl⟩ := Opens.mem_iSup.1
    ((iSup_opensRange_specAffineBlowupι_range x hm hx).ge (Set.mem_univ y))
  have := isRegularRing_affineBlowup_maximalIdeal hR hx j
  let f := specAffineBlowupι (maximalIdeal R) (x j) (hm j)
  exact ⟨⟨f ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion f⟩, ⟨w, trivial, rfl⟩,
    IsRegularRing.of_ringEquiv ((Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.trans
      (f.appIso ⊤).commRingCatIsoToRingEquiv.symm)⟩

end DCAG.Blowup
