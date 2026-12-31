/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineQuasicoherentDerivedBaseChange

/-!
# Zero loci of ideals on an affine scheme as an algebraic space

Let `X` be an affine scheme with ring of global functions `A`, regarded as an algebraic space.  This
file has the preimage of `V(I)`, for an ideal `I ⊆ A`, under a morphism of affine schemes, the image
`D(s)` of the spectrum of `A_s`, and the dependence of `V(I)` on the generators of `I`.

## Main results

* `DCAG.AlgebraicSpace.Affine.preimage_zeroLocusPoints`: the preimage of `V(I)` is
  `V(I A')`.
* `DCAG.AlgebraicSpace.Affine.range_ptsMap_schemeSpaceMap_of_isLocalizationAway`: the image
  of the spectrum of `A_s` is `D(s)`.
* `DCAG.AlgebraicSpace.Affine.mem_zeroLocusPoints_span_iff`: the zero locus of an ideal is
  the intersection of those of its generators.

## References

* [Lan26m] P. Lank, Lemmas 2.6, 2.15 and 2.16.

## Tags

affine scheme, zero locus, basic open
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

namespace DCAG.AlgebraicSpace.Affine

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U' U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- The homeomorphism between the points of an affine scheme of the site and the spectrum of its
ring is natural. -/
theorem isoSpec_hom_schemePointsHomeomorph_ptsMap (p : Pts (space U')) :
    ((toScheme B S hS).obj U).isoSpec.hom (schemePointsHomeomorph B S hS U
      (ptsMap (schemeSpaceMap g) p)) = PrimeSpectrum.comap
        (representedAffineCommRingCatHom B S hS g).hom
          (((toScheme B S hS).obj U').isoSpec.hom (schemePointsHomeomorph B S hS U' p)) :=
  (congrArg _ (pointsToScheme_pointsMap_yoneda B S hS g p)).trans (congrArg
    (fun k ↦ k (schemePointsHomeomorph B S hS U' p))
    (Scheme.isoSpec_hom_naturality ((toScheme B S hS).map g))).symm

/-- The preimage of `V(I)` under a morphism of affine schemes is `V(I A')`. -/
theorem preimage_zeroLocusPoints (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    ptsMap (schemeSpaceMap g) ⁻¹' zeroLocusPoints U I =
      zeroLocusPoints U' (I.map (representedAffineCommRingCatHom B S hS g).hom) := by
  ext p
  refine (iff_of_eq (congrArg (· ∈ PrimeSpectrum.zeroLocus (I : Set _))
    (isoSpec_hom_schemePointsHomeomorph_ptsMap g p))).trans ?_
  exact Set.ext_iff.1 ((PrimeSpectrum.preimage_comap_zeroLocus _ _).trans
    (PrimeSpectrum.zeroLocus_span _).symm) _

/-- If the ring of `U'` is the localization of the ring of `U` at the powers of `s`, then the image
of `U'` in `U` is `D(s)`, the complement of `V(s)`. -/
theorem range_ptsMap_schemeSpaceMap_of_isLocalizationAway (s : Γ((toScheme B S hS).obj U, ⊤))
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away s Γ((toScheme B S hS).obj U', ⊤)) :
    Set.range (ptsMap (schemeSpaceMap g)) = (zeroLocusPoints U (Ideal.span {s}))ᶜ := by
  let := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
  have hr := PrimeSpectrum.localization_away_comap_range Γ((toScheme B S hS).obj U', ⊤) s
  let h' (V : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj V)] :=
    (schemePointsHomeomorph B S hS V).trans
      (Scheme.homeoOfIso ((toScheme B S hS).obj V).isoSpec)
  have hp (p) : p ∈ (zeroLocusPoints U (Ideal.span {s}))ᶜ ↔
      h' U p ∈ Set.range (PrimeSpectrum.comap
        (algebraMap Γ((toScheme B S hS).obj U, ⊤) Γ((toScheme B S hS).obj U', ⊤))) := by
    rw [hr, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span]
    exact Iff.rfl
  ext p
  refine Iff.trans ?_ (hp p).symm
  constructor
  · rintro ⟨p', rfl⟩
    exact ⟨_, (isoSpec_hom_schemePointsHomeomorph_ptsMap g p').symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨p', rfl⟩ := (h' U').surjective x
    exact ⟨p', (h' U).injective ((isoSpec_hom_schemePointsHomeomorph_ptsMap g p').trans hx)⟩

/-- An element whose zero locus is empty is a unit. -/
theorem isUnit_of_zeroLocusPoints_eq_empty {r : Γ((toScheme B S hS).obj U, ⊤)}
    (h : zeroLocusPoints U (Ideal.span {r}) = ∅) : IsUnit r := by
  rw [← Ideal.span_singleton_eq_top, ← PrimeSpectrum.zeroLocus_empty_iff_eq_top,
    Set.eq_empty_iff_forall_notMem]
  intro q hq
  obtain ⟨p, rfl⟩ := ((toScheme B S hS).obj U).isoSpec.hom.homeomorph.surjective q
  obtain ⟨p, rfl⟩ := (schemePointsHomeomorph B S hS U).surjective p
  exact Set.eq_empty_iff_forall_notMem.1 h p hq

/-- A point lies in the zero locus of an ideal if and only if it lies in the zero locus of each of
its generators. -/
theorem mem_zeroLocusPoints_span_iff (s : Set Γ((toScheme B S hS).obj U, ⊤)) (p : Pts (space U)) :
    p ∈ zeroLocusPoints U (Ideal.span s) ↔ ∀ r ∈ s, p ∈ zeroLocusPoints U (Ideal.span {r}) := by
  simp only [zeroLocusPoints, Set.mem_ofPred_eq, PrimeSpectrum.zeroLocus_span]
  exact ⟨fun h r hr ↦ Set.singleton_subset_iff.2 (h hr),
    fun h r hr ↦ Set.singleton_subset_iff.1 (h r hr)⟩

/-- The zero loci of `r` and of a positive power of `r` agree. -/
theorem zeroLocusPoints_span_pow (r : Γ((toScheme B S hS).obj U, ⊤)) {n : ℕ} (hn : 0 < n) :
    zeroLocusPoints U (Ideal.span {r ^ n}) = zeroLocusPoints U (Ideal.span {r}) := by
  simp only [zeroLocusPoints, PrimeSpectrum.zeroLocus_span,
    PrimeSpectrum.zeroLocus_singleton_pow _ n hn]

/-- The zero locus of an ideal is closed. -/
theorem isClosed_zeroLocusPoints (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosed (zeroLocusPoints U I) :=
  (PrimeSpectrum.isClosed_zeroLocus _).preimage
    (((toScheme B S hS).obj U).isoSpec.hom.continuous.comp
      (schemePointsHomeomorph B S hS U).continuous)

end DCAG.AlgebraicSpace.Affine
