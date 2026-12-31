/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageQcoh/LocalityAndExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import SchemeTheory.Schemes.RelativeMayerVietoris.Qcoh
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.RestrictionOnSchemes
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic
public import SchemeTheory.Schemes.QcohShortExact.QcohExtension

/-!
# Quasi-coherence of higher direct images is local on the base

## Main results

* `AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_rightDerivedPlus_of_affineOpens`: `Rᵖ f_*
  F` is quasi-coherent if it is so over every affine open of the base.
* `DCAG.AlgebraicGeometry.HigherDirectImageQcoh.isQuasicoherent_of_exact₄`: the middle term of an
  exact sequence of five modules is quasi-coherent if the four others are.

## References

* [Stacks Project, Tag 01XJ](https://stacks.math.columbia.edu/tag/01XJ)
* [Stacks Project, Tag 01E5](https://stacks.math.columbia.edu/tag/01E5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.HigherDirectImageQcoh

/-! ### The five-term exactness step -/

variable {X : Scheme.{u}}

/-- Let `A ⟶ B ⟶ M ⟶ C ⟶ D` be exact at `B`, `M` and `C`.  If `A`, `B`, `C` and `D` are
quasi-coherent, then so is `M`. -/
theorem isQuasicoherent_of_exact₄ {A B M C D : X.Modules} (a : A ⟶ B) (b : B ⟶ M) (c : M ⟶ C)
    (d : C ⟶ D) (hab : a ≫ b = 0) (hbc : b ≫ c = 0) (hcd : c ≫ d = 0)
    (eB : (ShortComplex.mk a b hab).Exact) (eM : (ShortComplex.mk b c hbc).Exact)
    (eC : (ShortComplex.mk c d hcd).Exact)
    (hA : A.IsQuasicoherent) (hB : B.IsQuasicoherent) (hC : C.IsQuasicoherent)
    (hD : D.IsQuasicoherent) : M.IsQuasicoherent := by
  have := hA; have := hB; have := hC; have := hD
  set φ : cokernel a ⟶ M := cokernel.desc a b hab with hφ
  set ψ : M ⟶ kernel d := kernel.lift d c hcd with hψ
  have hπφ : cokernel.π a ≫ φ = b := by rw [hφ]; exact cokernel.π_desc a b hab
  have hψι : ψ ≫ kernel.ι d = c := by rw [hψ]; exact kernel.lift_ι d c hcd
  -- the two outer maps are a monomorphism and an epimorphism, by exactness at `B` and at `C`
  have hmono : Mono φ := (ShortComplex.exact_iff_mono_cokernel_desc _).1 eB
  have hepi : Epi ψ := (ShortComplex.exact_iff_epi_kernel_lift _).1 eC
  -- the composite vanishes
  have hzero : φ ≫ ψ = 0 := by
    have h₁ : cokernel.π a ≫ φ ≫ ψ = 0 := by
      rw [← Category.assoc, hπφ]
      have : b ≫ ψ ≫ kernel.ι d = 0 := by rw [← Category.assoc, Category.assoc, hψι]; exact hbc
      exact (cancel_mono (kernel.ι d)).1 (by simpa using this)
    exact (cancel_epi (cokernel.π a)).1 (by simpa using h₁)
  -- exactness in the middle, transported from exactness at `M` in two steps
  have eQMC : (ShortComplex.mk φ c (by rw [← hψι, ← Category.assoc, hzero, zero_comp])).Exact := by
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk b c hbc) (S₂ := ShortComplex.mk φ c _)
      { τ₁ := cokernel.π a, τ₂ := 𝟙 M, τ₃ := 𝟙 C
        comm₁₂ := by simpa using hπφ
        comm₂₃ := by simp }).1 eM
  have eQMK : (ShortComplex.mk φ ψ hzero).Exact := by
    refine (ShortComplex.exact_iff_of_epi_of_isIso_of_mono
      (S₁ := ShortComplex.mk φ ψ hzero) (S₂ := ShortComplex.mk φ c _)
      { τ₁ := 𝟙 (cokernel a), τ₂ := 𝟙 M, τ₃ := kernel.ι d
        comm₁₂ := by simp
        comm₂₃ := by simpa using hψι.symm }).2 eQMC
  exact QcohExtension.isQuasicoherent_X₂_of_shortExact (ShortComplex.mk φ ψ hzero)
    (ShortComplex.ShortExact.mk' eQMK hmono hepi) inferInstance inferInstance

/-! ### Locality on the base -/

variable {S : Scheme.{u}}

/-- If `Rᵖ (f ∣_ V)_*` of the restriction of `F` is quasi-coherent for every affine open `V` of `S`,
then `Rᵖ f_* F` is quasi-coherent. -/
theorem isQuasicoherent_rightDerivedPlus_of_affineOpens (f : X ⟶ S) (F : X.Modules) (p : ℤ)
    (h : ∀ V : S.affineOpens,
      (((Scheme.Modules.pushforward (f ∣_ (V : S.Opens))).rightDerivedPlus p).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ (V : S.Opens)).ι).obj F)).IsQuasicoherent) :
    (((Scheme.Modules.pushforward f).rightDerivedPlus p).obj F).IsQuasicoherent := by
  rcases lt_or_ge p 0 with hp | hp
  · exact HigherDirectImage.isQuasicoherent_higherDirectImage_of_neg f F p hp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp).symm⟩
    refine QuasicoherentColimits.isQuasicoherent_of_restrict_affineOpens _ fun V => ?_
    exact (SheafOfModules.isQuasicoherent (V : S.Opens).toScheme.ringCatSheaf).prop_of_iso
      ((AlgebraicGeometry.Scheme.Modules.higherDirectImagePlusRestrictIso f (V : S.Opens) n).app F)
      (h V)

end DCAG.AlgebraicGeometry.HigherDirectImageQcoh

end
