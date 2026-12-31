/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/BasicOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.ProjAway

/-!
# The chart of the relative `Proj` over a basic open

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  For an affine
open `W'` and a function `g` on it, `𝒜(W') → 𝒜(D(g))` is a degreewise localization at `g`.  So
`Proj 𝒜(D(g)) ⟶ Proj 𝒜(W')` is an open immersion onto the inverse image of `D(g)`.

## Main results

* `DCAG.RelativeProj.Situation.isAwayDegreewise_basicOpen`: the degreewise localization.
* `DCAG.RelativeProj.Situation.isOpenImmersion_projInclusionMap_basicOpen`: the open immersion.
* `DCAG.RelativeProj.Situation.opensRange_projInclusionMap_basicOpen`: its image.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite DirectSum
open HomogeneousLocalization HomogeneousIdeal
open DCAG.GradedLocalization DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u}) {W' : s.base.Opens} (g₀ : Γ(s.base, W'))

/-- The image of `g` in `𝒜(D(g))` is a unit. -/
private theorem isUnit_restrict_baseMap :
    IsUnit (gradedSectionRestriction s (s.base.basicOpen g₀) W' (s.base.basicOpen_le g₀)
      (s.sectionRingBaseMap W' g₀)) := by
  have hres := gradedSectionRestriction_baseMap s _ W' (s.base.basicOpen_le g₀) g₀
  rw [hres]
  exact RingHom.isUnit_map _ (s.base.toRingedSpace.isUnit_res_basicOpen g₀)

/-- The product of a power of the image of a function `r` with a homogeneous section `a` is
`rᵏ • a`. -/
private theorem pow_sectionRingBaseMap_mul_of {U : s.base.Opens}
    (r : s.base.ringCatSheaf.obj.obj (op U)) (k n : ℕ) (a : s.sectionPieces U n) :
    s.sectionRingBaseMap U r ^ k * DirectSum.of (s.sectionPieces U) n a =
      DirectSum.of (s.sectionPieces U) n ((r ^ k) • a) := by
  rw [← map_pow, sectionRingBaseMap_mul_of]

/-- Every homogeneous section over `D(g)` is, up to a power of `g`, the restriction of one over
`W'`. -/
private theorem surj_restrict (hW' : IsAffineOpen W') (n : ℕ)
    (y : s.sectionRing (s.base.basicOpen g₀))
    (hy : y ∈ s.sectionRingGrading (s.base.basicOpen g₀) n) :
    ∃ (k : ℕ) (x : s.sectionRing W'), x ∈ s.sectionRingGrading W' n ∧
      gradedSectionRestriction s _ W' (s.base.basicOpen_le g₀) x =
        gradedSectionRestriction s _ W' (s.base.basicOpen_le g₀)
          (s.sectionRingBaseMap W' g₀) ^ k * y := by
  obtain ⟨a, rfl⟩ := hy
  let hle := s.base.basicOpen_le g₀
  let := moduleOfLE (s.algebra.piece (n : ℤ)) hle
  have hloc := isLocalizedModule_restrictₗ (s.algebra.piece (n : ℤ)) hW' g₀ rfl hle
  obtain ⟨⟨a', ⟨c, k, rfl⟩⟩, hac⟩ :=
    IsLocalizedModule.surj (Submonoid.powers g₀) (restrictₗ (s.algebra.piece (n : ℤ)) hle) a
  refine ⟨k, DirectSum.of (s.sectionPieces W') n a', ⟨a', rfl⟩, ?_⟩
  rw [gradedSectionRestriction_of s _ W' hle n a', gradedSectionRestriction_baseMap s _ W' hle g₀,
    pow_sectionRingBaseMap_mul_of]
  exact congrArg (DirectSum.of (s.sectionPieces (s.base.basicOpen g₀)) n) <|
    hac.symm.trans (congrArg (fun r ↦ r • a)
      (map_pow (ConcreteCategory.hom (s.base.ringCatSheaf.obj.map (homOfLE hle).op)) g₀ k))

/-- A section of a quasi-coherent module on an affine open that vanishes on `D(g)` is annihilated by
a power of `g`. -/
theorem exists_pow_smul_eq_zero {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (g : Γ(X, V)) (a : Γ(M, V))
    (h0 : M.presheaf.map (homOfLE (X.basicOpen_le g)).op a = 0) :
    ∃ k : ℕ, (g ^ k) • a = 0 := by
  let hle := X.basicOpen_le g
  let := moduleOfLE M hle
  have hloc := isLocalizedModule_restrictₗ M hV g rfl hle
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) _).mp
    (show restrictₗ M hle a = 0 from h0)
  exact ⟨k, hk⟩

/-- A homogeneous section over `W'` that vanishes on `D(g)` is annihilated by a power of the image
of `g`. -/
private theorem torsion_restrict (hW' : IsAffineOpen W') (n : ℕ)
    (x : s.sectionRing W') (hx : x ∈ s.sectionRingGrading W' n)
    (hzero : gradedSectionRestriction s _ W' (s.base.basicOpen_le g₀) x = 0) :
    ∃ k : ℕ, s.sectionRingBaseMap W' g₀ ^ k * x = 0 := by
  obtain ⟨a', rfl⟩ := hx
  let hle := s.base.basicOpen_le g₀
  rw [gradedSectionRestriction_of s _ W' hle n a'] at hzero
  obtain ⟨k, hk⟩ := exists_pow_smul_eq_zero (s.algebra.piece (n : ℤ)) hW' g₀ a'
    ((DFinsupp.single_eq_zero (β := s.sectionPieces (s.base.basicOpen g₀))).mp hzero)
  refine ⟨k, ?_⟩
  exact (pow_sectionRingBaseMap_mul_of s g₀ k n a').trans
    ((congrArg (DirectSum.of (s.sectionPieces W') n) hk).trans (map_zero _))

/-- The restriction map `𝒜(W') → 𝒜(D(g))` is a degreewise localization at the image of `g`. -/
theorem isAwayDegreewise_basicOpen (hW' : IsAffineOpen W') :
    IsAwayDegreewise (gradedSectionRestriction s (s.base.basicOpen g₀) W'
        (s.base.basicOpen_le g₀)) (s.sectionRingBaseMap W' g₀) where
  isUnit_map := isUnit_restrict_baseMap s g₀
  surj := surj_restrict s g₀ hW'
  torsion n x hx hzero := torsion_restrict s g₀ hW' n x hx hzero

/-- The inverse image of `D(g)` in `Proj 𝒜(W')` is `D₊(g)`, for the image of `g` in degree zero. -/
theorem projInclusionToOpen_preimage (hW' : IsAffineOpen W') :
    projInclusionToOpen s W' hW' ⁻¹ᵁ (s.base.homOfLE (s.base.basicOpen_le g₀)).opensRange =
      Proj.basicOpen (s.sectionRingGrading W') (s.sectionRingBaseMap W' g₀) := by
  have hcomp : projInclusionToOpen s W' hW' ≫ W'.ι =
      Proj.toSpecZero (s.sectionRingGrading W') ≫ Spec.map (sectionRingZeroMap s W') ≫
        hW'.fromSpec := by
    rw [projInclusionToOpen, Category.assoc, Category.assoc, hW'.isoSpec_inv_ι]
  rw [Scheme.opensRange_homOfLE, ← Scheme.Hom.comp_preimage, hcomp, Scheme.Hom.comp_preimage,
    Scheme.Hom.comp_preimage, hW'.fromSpec_preimage_basicOpen, SpecMap_preimage_basicOpen,
    Proj.toSpecZero_preimage_basicOpen]
  congr 1
  exact congrArg Subtype.val (GradedRing.projZeroRingHom'_apply_coe _
    ⟨_, sectionRingBaseMap_mem_zero s W' g₀⟩)

/-- The morphism `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W')` is an open immersion. -/
theorem isOpenImmersion_projInclusionMap_basicOpen (hW' : IsAffineOpen W')
    (hW : IsAffineOpen (s.base.basicOpen g₀)) :
    IsOpenImmersion
      (projInclusionMap s (s.base.basicOpen g₀) W' (s.base.basicOpen_le g₀) hW hW') :=
  DCAG.ProjAway.isOpenImmersion_map (isAwayDegreewise_basicOpen s g₀ hW')
    (sectionRingBaseMap_mem_zero s W' g₀) _

/-- The image of `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W')` is the inverse image of `D(g)`. -/
theorem opensRange_projInclusionMap_basicOpen (hW' : IsAffineOpen W')
    (hW : IsAffineOpen (s.base.basicOpen g₀)) :
    letI := isOpenImmersion_projInclusionMap_basicOpen s g₀ hW' hW
    projInclusionToOpen s W' hW' ⁻¹ᵁ (s.base.homOfLE (s.base.basicOpen_le g₀)).opensRange =
      (projInclusionMap s (s.base.basicOpen g₀) W' (s.base.basicOpen_le g₀) hW hW').opensRange := by
  have := isOpenImmersion_projInclusionMap_basicOpen s g₀ hW' hW
  rw [projInclusionToOpen_preimage s g₀ hW']
  exact (DCAG.ProjAway.opensRange_map (isAwayDegreewise_basicOpen s g₀ hW')
    (sectionRingBaseMap_mem_zero s W' g₀) _).symm

end DCAG.RelativeProj.Situation
