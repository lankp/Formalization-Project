/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjQuotientChartIdeal/AwayKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjQuotientChartIdeal.Basic
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.MoreOnMorphisms.Constructions.ProjConeChart

/-!
# The kernel of a morphism of `Proj` on a chart

Let `φ : 𝒜 → ℬ` be a homomorphism of graded rings that induces a quasi-compact morphism `Proj ℬ ⟶
Proj 𝒜`, and let `s` have positive degree. The inverse image of the kernel of this morphism on the
chart `Spec (A_s)₀` is the kernel of `(A_s)₀ → (B_{φ s})₀`.

## Main results

* `DCAG.ProjAwayKernel.map_ΓSpecIso_ideal_comap_awayι`
-/

@[expose] public noncomputable section

open CategoryTheory HomogeneousLocalization
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjChartSections

universe u

namespace DCAG.ProjAwayKernel

variable {A B σ τ : Type u} [CommRing A] [CommRing B]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- A homomorphism `χ` that is a left inverse of `Proj.awayToSection 𝒜 s` maps the kernel of
`Proj.map φ hφ` over the basic open of `s` onto the kernel of `Away.map φ s`. -/
theorem map_eq_ker_of_comp_eq_id (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) (hm : 0 < m)
    (χ : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s) ⟶ CommRingCat.of (Away 𝒜 s))
    (hχ : Proj.awayToSection 𝒜 s ≫ χ = 𝟙 _) :
    Ideal.map χ.hom (RingHom.ker ((Proj.map φ hφ).app (Proj.basicOpen 𝒜 s)).hom) =
      RingHom.ker (Away.map φ s) := by
  have hiso : IsIso (Proj.awayToSection 𝒜 s) := ProjQuotientChartIdeal.isIso_awayToSection hs hm
  have hχ' := IsIso.eq_inv_of_hom_inv_id hχ
  have hleft (z : Away 𝒜 s) : χ.hom ((Proj.awayToSection 𝒜 s).hom z) = z := by simp [hχ']
  have hright (y : Γ(Proj 𝒜, Proj.basicOpen 𝒜 s)) :
      (Proj.awayToSection 𝒜 s).hom (χ.hom y) = y := by simp [hχ']
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun y hy ↦ ?_) fun z hz ↦ ?_
  · refine Ideal.mem_comap.2 ?_
    refine (ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff φ hφ hs hm
      (χ.hom y)).1 ?_
    rw [hright y]
    exact hy
  · have hmem := Ideal.mem_map_of_mem χ.hom
      ((ProjQuotientChartIdeal.awayToSection_mem_ker_app_projMap_iff φ hφ hs hm z).2 hz)
    rwa [hleft z] at hmem

/-- The inverse image of the kernel of `Proj.map φ hφ` on the chart `Spec (A_s)₀` corresponds to the
kernel of `Away.map φ s`. -/
theorem map_ΓSpecIso_ideal_comap_awayι (φ : 𝒜 →+*ᵍ ℬ)
    (hφ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ)
    [QuasiCompact (Proj.map φ hφ)] {m : ℕ} {s : A} (hs : s ∈ 𝒜 m) (hm : 0 < m) :
    Ideal.map (Scheme.ΓSpecIso (CommRingCat.of (Away 𝒜 s))).hom.hom
        (((Proj.map φ hφ).ker.comap (Proj.awayι 𝒜 s hs hm)).ideal
          ⟨⊤, isAffineOpen_top _⟩) =
      RingHom.ker (Away.map φ s) := by
  have hle : (⊤ : (Spec (CommRingCat.of (Away 𝒜 s))).Opens) ≤
      Proj.awayι 𝒜 s hs hm ⁻¹ᵁ Proj.basicOpen 𝒜 s :=
    (awayι_preimage_basicOpen_self 𝒜 hs hm).ge
  rw [DCAG.IdealSheaf.ideal_comap_appLE (Proj.map φ hφ).ker (Proj.awayι 𝒜 s hs hm)
      ⟨Proj.basicOpen 𝒜 s, Proj.isAffineOpen_basicOpen 𝒜 s hs hm⟩
      ⟨⊤, isAffineOpen_top _⟩ hle,
    Scheme.Hom.ker_apply, Ideal.map_map, ← CommRingCat.hom_comp]
  refine map_eq_ker_of_comp_eq_id φ hφ hs hm _ ?_
  rw [← Category.assoc, awayToSection_comp_awayι_appLE 𝒜 hs hm, Iso.inv_hom_id]

end DCAG.ProjAwayKernel

end
