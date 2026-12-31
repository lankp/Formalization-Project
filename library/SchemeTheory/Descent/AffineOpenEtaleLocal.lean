/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineOpenEtaleLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FpqcAffine

/-!
# Opens that are basic opens on a finite étale cover

## Main results

* `DCAG.Descent.isAffineOpen_of_finite_etale_cover_preimage_eq_basicOpen`: an open of an affine
  scheme is affine if its preimage in each member of a finite étale covering by affine schemes is a
  basic open.

## References

* [Stacks Project, Tag 02L5](https://stacks.math.columbia.edu/tag/02L5)
* [Stacks Project, Tag 07ZT](https://stacks.math.columbia.edu/tag/07ZT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MorphismProperty

universe u

namespace DCAG.Descent

/-- Let `V` be an affine scheme and `cᵢ : Wᵢ ⟶ V` a finite, jointly surjective family of étale
morphisms from affine schemes. An open `O ⊆ V` whose preimage in each `Wᵢ` is the basic open of a
global function `aᵢ` is affine. -/
theorem isAffineOpen_of_finite_etale_cover_preimage_eq_basicOpen
    {V : Scheme.{u}} (hV : IsAffine V) {O : V.Opens} {ι : Type u} [Finite ι]
    {W : ι → Scheme.{u}} (c : ∀ i, W i ⟶ V) (hWaff : ∀ i, IsAffine (W i))
    (hce : ∀ i, Etale (c i)) (hcsurj : ⋃ i, Set.range (c i) = Set.univ)
    (a : ∀ i, Γ(W i, ⊤)) (ha : ∀ i, c i ⁻¹ᵁ O = (W i).basicOpen (a i)) :
    IsAffineOpen O := by
  have hcov : ∀ x, ∃ i, x ∈ Set.range (c i) := Set.iUnion_eq_univ_iff.mp hcsurj
  have hqc (i : ι) : QuasiCompact (c i) :=
    have := hWaff i
    inferInstance
  let 𝒰 : PreZeroHypercover V := ⟨ι, W, c⟩
  have : QuasiCompactCover 𝒰 := ⟨fun {U} hU ↦
    .of_finite_of_isSpectralMap (fun i ↦ (c i).isSpectralMap) (fun x _ ↦ hcov x) U.2 hU.isCompact⟩
  have h𝒰 : 𝒰.presieve₀ ∈ Scheme.fpqcPrecoverage V :=
    ⟨Scheme.presieve₀_mem_qcPrecoverage_iff.2 this,
      (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨hcov, fun _ ↦ inferInstance⟩⟩
  have h : IsAffineHom O.ι := by
    refine MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := @IsAffineHom)
      (⟨𝒰, h𝒰⟩ : Scheme.fpqcPrecoverage.ZeroHypercover V) fun i ↦ ?_
    have := hWaff i
    have : IsAffine (c i ⁻¹ᵁ O) :=
      (ha i).symm ▸ (isAffineOpen_top (W i)).basicOpen (a i)
    change IsAffineHom (pullback.snd O.ι (c i))
    rw [← (isPullback_morphismRestrict (c i) O).isoPullback_inv_snd]
    infer_instance
  exact isAffine_of_isAffineHom O.ι

end DCAG.Descent

end
