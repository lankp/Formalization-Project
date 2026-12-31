/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CompactOpenLocalization/StageOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# Open immersions from a union of standard opens

If an open immersion `V ⟶ Spec R` has image in a union `U` of standard opens and `U ⟶ Spec R ⟶ Z` is
an open immersion, then so is `V ⟶ Spec R ⟶ Z`.

## Main results

* `AlgebraicGeometry.isOpenImmersion_comp_of_opensRange_le`: the statement for any open `U`.
* `AlgebraicGeometry.isOpenImmersion_toSpecΓ_comp'`: the case of a quasi-affine scheme in the
  spectrum of its global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- If the image of an open immersion lies in an open `U` and `U` followed by a morphism is an open
immersion, then so is the given one followed by it. -/
theorem isOpenImmersion_comp_of_opensRange_le {V Z Y : Scheme.{u}} (g : V ⟶ Z)
    [IsOpenImmersion g] (U : Z.Opens) (hU : g.opensRange ≤ U) (h : Z ⟶ Y)
    (hoi : IsOpenImmersion (U.ι ≫ h)) :
    IsOpenImmersion (g ≫ h) := by
  have hr : Set.range g.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hU
  have hfac : g ≫ h = IsOpenImmersion.lift U.ι g hr ≫ U.ι ≫ h := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac]
  rw [hfac]
  infer_instance

/-- If the preimages of the standard opens `D(r l)` under an open immersion `g` cover its source,
and `⨆ l, D(r l)` followed by a morphism is an open immersion, then so is `g` followed by it. -/
theorem isOpenImmersion_comp_of_iSup_preimage_basicOpen_eq_top {V Y : Scheme.{u}}
    {R : CommRingCat.{u}} (g : V ⟶ Spec R) [IsOpenImmersion g] {ι : Type*} (r : ι → R)
    (hcov : ⨆ l, g ⁻¹ᵁ (PrimeSpectrum.basicOpen (r l) : (Spec R).Opens) = ⊤)
    (h : Spec R ⟶ Y)
    (hoi : IsOpenImmersion
      ((⨆ l, PrimeSpectrum.basicOpen (r l) : (Spec R).Opens).ι ≫ h)) :
    IsOpenImmersion (g ≫ h) := by
  refine isOpenImmersion_comp_of_opensRange_le g _ ?_ h hoi
  rintro x ⟨y, rfl⟩
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show y ∈ ⨆ l, g ⁻¹ᵁ (PrimeSpectrum.basicOpen (r l) : (Spec R).Opens) from by
      rw [hcov]; trivial)
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨l, hl⟩

/-- If the basic opens of a family of global sections cover a quasi-affine scheme `V`, and the union
of the corresponding standard opens of `Spec Γ(V, ⊤)` followed by a morphism is an open immersion,
then so is `V ⟶ Spec Γ(V, ⊤)` followed by it. -/
theorem isOpenImmersion_toSpecΓ_comp' {V Y : Scheme.{u}} [V.IsQuasiAffine]
    {ι : Type*} (r : ι → Γ(V, ⊤)) (hcov : ⨆ l, V.basicOpen (r l) = ⊤)
    (h : Spec Γ(V, ⊤) ⟶ Y)
    (hoi : IsOpenImmersion
      ((⨆ l, PrimeSpectrum.basicOpen (r l) : (Spec Γ(V, ⊤)).Opens).ι ≫ h)) :
    IsOpenImmersion (V.toSpecΓ ≫ h) := by
  refine isOpenImmersion_comp_of_iSup_preimage_basicOpen_eq_top V.toSpecΓ r ?_ h hoi
  simpa only [Scheme.toSpecΓ_preimage_basicOpen] using hcov

end AlgebraicGeometry
