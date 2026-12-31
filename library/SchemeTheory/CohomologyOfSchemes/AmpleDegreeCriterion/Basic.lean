/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.AmpleH1Vanishing.Sections
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# Ampleness from vanishing of the first cohomology of ideals

Let `X` be a quasi-compact scheme and `𝓛` an invertible `𝒪_X`-module.  If every quasi-coherent sheaf
of ideals `𝒥` has an `n ≥ 1` with `H¹(X, 𝒥 ⊗ 𝓛^{⊗ n}) = 0`, then `𝓛` is ample.

For a closed point `y` in an affine open `U`, let `Z` be the reduced closed subscheme with points
`(X ∖ U) ∪ {y}`.  The point `y` is open in `Z`, so `𝓛^{⊗ n}|_Z` has a section that vanishes exactly
outside `y`.  By the vanishing for the ideal of `Z` it lifts to a section `s` of `𝓛^{⊗ n}`, and
`X_s` is affine, since `X_s ⊆ U`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_sections_mem_isAffineOpen_nonvanishingOpen`: the section
  `s`.
* `AlgebraicGeometry.Scheme.Modules.isAmple_of_forall_isClosed_singleton`: ampleness is a condition
  at the closed points.
* `AlgebraicGeometry.Scheme.Modules.isAmple_of_forall_isZero_h1_quasicoherentIdeal`: the criterion.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 005E, 01PV, 0B5P, 0H78

## Tags

ample, cohomological criterion
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.SheafOfModules DCAG.SheafOfModules.Invertible
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Let `i` be an injective continuous map with closed image `Uᶜ ∪ {y}`, for an open `U` and a
closed point `y ∈ U`.  Then the point over `y` is open and closed. -/
private theorem exists_isOpen_isClosed_singleton {X Z : TopCat} (i : Z ⟶ X)
    (hi : Function.Injective i) {U : Set X} (hU : IsOpen U) {y : X} (hyU : y ∈ U)
    (hy : IsClosed ({y} : Set X)) (hrange : Set.range i = Uᶜ ∪ {y}) :
    ∃ z, i z = y ∧ IsOpen ({z} : Set Z) ∧ IsClosed ({z} : Set Z) := by
  obtain ⟨z, hz⟩ : y ∈ Set.range i := hrange ▸ Or.inr rfl
  have h₁ : i ⁻¹' {y} = {z} := by
    rw [← hz, ← Set.image_singleton, Set.preimage_image_eq _ hi]
  have h₂ : i ⁻¹' U = {z} := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr (hz ▸ hyU : i z ∈ U))
    exact h₁.subset ((hrange.subset (Set.mem_range_self w)).resolve_left (not_not.mpr hw))
  exact ⟨z, hz, h₂ ▸ hU.preimage i.hom.continuous, h₁ ▸ hy.preimage i.hom.continuous⟩

/-- Let `𝒫` be an invertible `𝒪_X`-module, `U` an affine open with a closed point `y` of `X`, and
`i : Z ⟶ X` a closed immersion with image `(X ∖ U) ∪ {y}`.  If `H¹(X, ℐ ⊗ 𝒫) = 0` for the ideal `ℐ`
of `Z`, then `𝒫` has a section `s` with `y ∈ X_s` and `X_s` affine. -/
theorem exists_sections_mem_isAffineOpen_nonvanishingOpen
    {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (P : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    [hP' : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property P]
    (hzero : IsZero (((moduleGlobalSections X).rightDerived 1).obj
      ((((DCAG.SheafOfModules.Tensor.sheafTensor
        ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
          ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj (P)))))
    (U : X.Opens) (hUaff : IsAffineOpen U) (y : X) (hyU : y ∈ U)
    (hy : IsClosed ({y} : Set X))
    (hrange : Set.range i.base = (↑U : Set X)ᶜ ∪ {y}) :
    ∃ s : P.sections, y ∈ nonvanishingOpen (X := X.toRingedSpace) P s ∧
      IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace) P s) := by
  obtain ⟨y', hy', hy'open, hy'closed⟩ := exists_isOpen_isClosed_singleton i.base
    (IsClosedImmersion.isClosedEmbedding i).injective U.isOpen hyU hy hrange
  have hpull : DCAG.SheafOfModules.IsInvertible Z.toRingedSpace.presheaf
      (structureSheafRing Z.toRingedSpace).property
      ((modulePullback i.toLRSHom.toShHom).obj P) :=
    @DCAG.RingedSpace.modulePullback_isInvertible Z.toRingedSpace X.toRingedSpace
      i.toLRSHom.toShHom P hP'
  obtain ⟨t, ht⟩ := @DCAG.Cohomology.AmpleH1.exists_sections_nonvanishingLocus_eq_singleton
    Z ((modulePullback i.toLRSHom.toShHom).obj P) hpull y' hy'open hy'closed
  obtain ⟨s, hs⟩ := DCAG.Cohomology.AmpleH1.surjective_modulePullbackSection
    i P (DCAG.Cohomology.AmpleH1.epi_globalSections_map_unit_app i P hzero) t
  have hpre : i.base ⁻¹' (nonvanishingLocus (X := X.toRingedSpace) P s) = {y'} := by
    have h := DCAG.SheafOfModules.preimage_nonvanishingLocus i.toLRSHom P s
    rw [h, hs, ht]
  have hmem : ∀ w : Z, i.base w ∈ nonvanishingLocus (X := X.toRingedSpace) P s ↔ w = y' := by
    intro w
    rw [← Set.mem_preimage, hpre, Set.mem_singleton_iff]
  refine ⟨s, hy' ▸ (hmem y').2 rfl, ?_⟩
  · have hle : (nonvanishingOpen (X := X.toRingedSpace) P s : Set X) ⊆ (↑U : Set X) := by
      intro z hz
      by_contra hzU
      obtain ⟨w, hw⟩ : z ∈ Set.range i.base := by rw [hrange]; exact Or.inl hzU
      exact hzU (hw ▸ (hmem w).1 (hw ▸ hz) ▸ hy' ▸ hyU)
    have heq : U ⊓ nonvanishingOpen (X := X.toRingedSpace) P s
        = nonvanishingOpen (X := X.toRingedSpace) P s :=
      inf_eq_right.mpr hle
    exact heq ▸ isAffineOpen_inf_nonvanishingOpen P s U hUaff

/-- An invertible module `𝓛` on a quasi-compact scheme is ample if every closed point lies in an
affine nonvanishing locus of a section of a positive power of `𝓛`. -/
theorem isAmple_of_forall_isClosed_singleton {X : Scheme.{u}} [CompactSpace X]
    (L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (h : ∀ x : X, IsClosed ({x} : Set X) → ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        x ∈ nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)) :
    IsAmple X L := by
  refine ⟨‹_›, fun x ↦ ?_⟩
  by_contra hx
  have hopen : IsOpen {z : X | ∃ n : ℕ, 1 ≤ n ∧
      ∃ s : (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
          (structureSheafRing X.toRingedSpace).property L (n : ℤ)).sections,
        z ∈ nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s ∧
          IsAffineOpen (nonvanishingOpen (X := X.toRingedSpace)
            (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ)) s)} := by
    rw [isOpen_iff_forall_mem_open]
    rintro z ⟨n, hn, s, hzs, haff⟩
    exact ⟨(nonvanishingOpen (X := X.toRingedSpace) _ s : Set X),
      fun w hw ↦ ⟨n, hn, s, hw, haff⟩,
      (nonvanishingOpen (X := X.toRingedSpace) _ s).isOpen, hzs⟩
  obtain ⟨y, hy, hyclosed⟩ := hopen.isClosed_compl.exists_closed_singleton ⟨x, hx⟩
  exact hy (h y hyclosed)

/-- Let `X` be quasi-compact and `𝓛` invertible.  If every closed subscheme of `X` has an `n ≥ 1`
with `H¹(X, ℐ ⊗ 𝓛^{⊗ n}) = 0` for its ideal `ℐ`, then `𝓛` is ample. -/
theorem isAmple_of_forall_exists_isZero_h1_idealSheaf {X : Scheme.{u}} [CompactSpace X]
    (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hvan : ∀ {Z : Scheme.{u}} (i : Z ⟶ X), IsClosedImmersion i → ∃ n : ℕ, 1 ≤ n ∧
      IsZero (((moduleGlobalSections X).rightDerived 1).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj
            ((DCAG.ClosedImmersion.idealSheaf i.toLRSHom.toShHom))).obj
              ((DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
                (structureSheafRing X.toRingedSpace).property L (n : ℤ))))))) :
    IsAmple X L := by
  refine isAmple_of_forall_isClosed_singleton L fun y hy ↦ ?_
  obtain ⟨U, hUaff, hyU⟩ : ∃ U : X.Opens, IsAffineOpen U ∧ y ∈ U := by
    obtain ⟨U, hU, hyU, -⟩ :=
      Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens (Opens.mem_top y)
    exact ⟨U, hU, hyU⟩
  have hC : IsClosed ((↑U : Set X)ᶜ ∪ {y}) := (U.isOpen.isClosed_compl).union hy
  obtain ⟨n, hn, hzero⟩ :=
    hvan (Scheme.IdealSheafData.vanishingIdeal ⟨(↑U : Set X)ᶜ ∪ {y}, hC⟩).subschemeι
      inferInstance
  refine ⟨n, hn, ?_⟩
  exact @exists_sections_mem_isAffineOpen_nonvanishingOpen X _
    (Scheme.IdealSheafData.vanishingIdeal ⟨(↑U : Set X)ᶜ ∪ {y}, hC⟩).subschemeι inferInstance
    (DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ))
    (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L (n : ℤ))
    inferInstance hzero U hUaff y hyU hy
    (by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl)

/-- **Criterion for ampleness.**  Let `X` be a quasi-compact scheme and `𝓛` an invertible
`𝒪_X`-module. If every quasi-coherent sheaf of ideals `𝒥` has an `n ≥ 1` with
`H¹(X, 𝒥 ⊗ 𝓛^{⊗ n}) = 0`, then `𝓛` is ample. -/
@[stacks 0B5P]
theorem isAmple_of_forall_isZero_h1_quasicoherentIdeal {X : Scheme.{u}} [CompactSpace X]
    (L : X.Modules)
    [hL : DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property L]
    (hvan : ∀ (J : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ι : J ⟶ SheafOfModules.unit (structureSheafRing X.toRingedSpace)), Mono ι →
      J.IsQuasicoherent → ∃ n : ℕ, 1 ≤ n ∧
        IsZero (((moduleGlobalSections X).rightDerived 1).obj
          ((((DCAG.SheafOfModules.Tensor.sheafTensor
              ⟨((X.toRingedSpace)).presheaf, ((X.toRingedSpace)).IsSheaf⟩).obj (J)).obj
            ((DCAG.SheafOfModules.TensorPower.tensorPower X.toRingedSpace.presheaf
              (structureSheafRing X.toRingedSpace).property L (n : ℤ))))))) :
    IsAmple X L :=
  isAmple_of_forall_exists_isZero_h1_idealSheaf L
    (fun {Z} i hi ↦ hvan _ (kernel.ι _) inferInstance
      (@DCAG.Conormal.isQuasicoherent_idealSheaf Z X i hi))

end AlgebraicGeometry.Scheme.Modules
