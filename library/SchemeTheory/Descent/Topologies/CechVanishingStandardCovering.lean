/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/CechVanishingStandardCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Cech.ComplexMapOfARefinement
public import SchemeTheory.EtaleCohomology.CechComparison.AssociatedModuleOnCoarserTopologies
public import SchemeTheory.TopologiesOnSchemes.AffineSliceCoveringObject
public import SchemeTheory.TopologiesOnSchemes.AssociatedModuleSlicePowerSections
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import SchemeTheory.TopologiesOnSchemes.CechVanishingOnAffineSlice
public import SchemeTheory.TopologiesOnSchemes.StandardCoveringSingletonReduction

/-!
# Čech cohomology of quasi-coherent modules for standard coverings

`τ` is one of the Zariski, étale, smooth, syntomic and fppf topologies.

## Main results

* `AlgebraicGeometry.isSheaf_over_quasiCoherentPresheafFunctor`: `T ↦ Γ(T, F_T)` is a sheaf on the
  big `τ`-site of `S`.
* `AlgebraicGeometry.isZero_cechCohomology_succ_quasiCoherentPresheaf`: its higher Čech cohomology
  vanishes for a standard `τ`-covering of an affine scheme over `S`.

## References

* [Stacks Project, Tag 03DS](https://stacks.math.columbia.edu/tag/03DS)
* [Stacks Project, Tag 03FJ](https://stacks.math.columbia.edu/tag/03FJ)
* [Stacks Project, Tag 03OZ](https://stacks.math.columbia.edu/tag/03OZ)
* [Stacks Project, Tag 03P2](https://stacks.math.columbia.edu/tag/03P2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology DCAG.CechSite
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-! ### Sheaves on the big `τ`-site -/

/-- Each of the five topologies is coarser than the fpqc topology. See also [SGA, 4 VII 4.2]. -/
theorem grothendieckTopology_coveringMorphismProperty_le_fpqcTopology
    (τ : CoveringTopology) :
    Scheme.grothendieckTopology (coveringMorphismProperty τ) ≤ Scheme.fpqcTopology.{u} :=
  le_trans (Scheme.grothendieckTopology_monotone
      (coveringMorphismProperty_le_flat_inf_locallyOfFinitePresentation τ))
    Scheme.fppfTopology_le_fpqcTopology

/-- For a quasi-coherent module `F` on `S`, the presheaf `T ↦ Γ(T, F_T)` is a sheaf on the big
`τ`-site of `S`. -/
theorem isSheaf_over_quasiCoherentPresheafFunctor (τ : CoveringTopology) (S : Scheme.{u})
    (F : S.Modules) [F.IsQuasicoherent] :
    Presheaf.IsSheaf ((Scheme.grothendieckTopology (coveringMorphismProperty τ)).over S)
      (quasiCoherentPresheafFunctor S F) :=
  DCAG.EtaleCohomology.isSheaf_associatedPresheaf_of_le S F
    (grothendieckTopology_coveringMorphismProperty_le_fpqcTopology τ)

/-! ### Coverings by one affine scheme -/

variable {S : Scheme.{u}} (U : Over S) [IsAffine U.left]

/-- The fibre powers over the affine scheme `U` of the spectrum of an algebra are affine. -/
theorem isAffine_cechNerveTerminalFrom_overAffineAlgSpec
    (a : CommAlgCat.{u} (ULift.{u} (Γ(U.left, ⊤) : Type u))) (n : SimplexCategory) :
    IsAffine ((cechNerveTerminalFrom ((overAffineAlgSpec U).obj (op a))).obj (op n)).left.left :=
  (essImage_overAffineAlgSpec U).mp
    ⟨∏ᶜ (fun _ : Fin (n.len + 1) ↦ (op a : (CommAlgCat.{u}
        (ULift.{u} (Γ(U.left, ⊤) : Type u)))ᵒᵖ)),
      ⟨PreservesProduct.iso (overAffineAlgSpec U)
        (fun _ : Fin (n.len + 1) ↦ (op a : (CommAlgCat.{u}
          (ULift.{u} (Γ(U.left, ⊤) : Type u)))ᵒᵖ))⟩⟩

/-- Let `f : W ⟶ U` be a faithfully flat morphism of affine schemes over `S`. The higher Čech
cohomology of `{f}` with coefficients in `F` vanishes if the sections of `F` on the fibre powers of
`W` are the tensor powers of the ring of `W` tensored with those on `U`. -/
theorem isZero_cechCohomology_singleton_succ_quasiCoherentPresheaf_of_powerSections
    (F : S.Modules) [F.IsQuasicoherent] {W : Over S} (f : W ⟶ U) [IsAffine W.left]
    (hff : letI := overAffineSliceAlgebra U f
      Module.FaithfullyFlat (Γ(U.left, ⊤) : Type u) (Γ(W.left, ⊤) : Type u))
    (hpow : letI := overAffineSliceAlgebra U f
      DCAG.CechSite.powerSections
          ((overAffineAlgSpec U).obj (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u))))
          (DCAG.Sites.sliceAssociatedModuleCat F U) ≅
        DCAG.CechSite.powerSections
            ((overAffineAlgSpec U).obj (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u))))
            (overAffineAlgΓ U).leftOp ⋙
          DCAG.Descent.amitsurCoefficients.{u, u, u} (Γ(U.left, ⊤) : Type u)
            (DCAG.Sites.coeffModule S F (𝟭 (Over S)) U))
    (p : ℕ) :
    IsZero (cechCohomology (PreZeroHypercover.singleton.{u} f)
      (quasiCoherentPresheafFunctor S F) (p + 1)) := by
  let _ := overAffineSliceAlgebra U f
  have := hff
  exact DCAG.CechSite.isZero_cechCohomology_singleton_of_iso.{u} f
    ((overAffineAlgSpec U).obj (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u)))).hom
    (mkIsoMkSpecOverAffineAlgObj U f) (quasiCoherentPresheafFunctor S F) (p + 1)
    (isZero_cechCohomology_singleton_succ_overAffine U (Γ(W.left, ⊤) : Type u)
      (DCAG.Sites.coeffModule S F (𝟭 (Over S)) U) (quasiCoherentPresheafFunctor S F)
      (DCAG.Sites.sliceAssociatedModuleCat F U)
      (DCAG.Sites.sliceAssociatedModuleCatForget₂Iso F U)
      (overAffineAlgObj U (Γ(W.left, ⊤) : Type u)) hpow
      (sectionsTerminalArrowIsoAlgebraMapArrow U (Γ(W.left, ⊤) : Type u)) p)

/-- Let `f : W ⟶ U` be a faithfully flat morphism of affine schemes over `S`. The higher Čech
cohomology of `{f}` with coefficients in a quasi-coherent module vanishes. -/
@[stacks 03FJ "vanishing, covering by one scheme"]
theorem isZero_cechCohomology_singleton_succ_quasiCoherentPresheaf
    (F : S.Modules) [F.IsQuasicoherent] {W : Over S} (f : W ⟶ U) [IsAffine W.left]
    (hff : letI := overAffineSliceAlgebra U f
      Module.FaithfullyFlat (Γ(U.left, ⊤) : Type u) (Γ(W.left, ⊤) : Type u))
    (p : ℕ) :
    IsZero (cechCohomology (PreZeroHypercover.singleton.{u} f)
      (quasiCoherentPresheafFunctor S F) (p + 1)) :=
  let _halg := overAffineSliceAlgebra U f
  isZero_cechCohomology_singleton_succ_quasiCoherentPresheaf_of_powerSections U F f hff
    (powerSectionsSliceAssociatedModuleIso S F U
      ((overAffineAlgSpec U).obj (op (overAffineAlgObj U (Γ(W.left, ⊤) : Type u))))
      (isAffine_cechNerveTerminalFrom_overAffineAlgSpec U
        (overAffineAlgObj U (Γ(W.left, ⊤) : Type u)))) p

/-! ### Standard coverings -/

/-- The higher Čech cohomology of a quasi-coherent module vanishes for a standard `τ`-covering if it
does for the covering by the disjoint union of its members. -/
theorem isZero_cechCohomology_succ_quasiCoherentPresheaf_of_singleton
    (τ : CoveringTopology) (F : S.Modules) [F.IsQuasicoherent] (𝒱 : PreZeroHypercover.{u} U)
    (h : IsStandardCovering τ (fun i ↦ (𝒱.X i).left) (fun i ↦ (𝒱.f i).left))
    (hone : letI : Finite 𝒱.I₀ := h.finite_index
      ∀ q : ℕ, IsZero (cechCohomology (PreZeroHypercover.singleton.{u} (Sigma.desc 𝒱.f))
        (quasiCoherentPresheafFunctor S F) (q + 1)))
    (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology 𝒱 (quasiCoherentPresheafFunctor S F) p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp).symm⟩
  have : Finite 𝒱.I₀ := h.finite_index
  exact IsStandardCovering.isZero_cechCohomology_of_isZero_singleton_bigSite τ S 𝒱 h
    (quasiCoherentPresheafFunctor S F) (isSheaf_over_quasiCoherentPresheafFunctor τ S F) (q + 1)
    (hone q)

/-- The higher Čech cohomology of a quasi-coherent module vanishes for a standard `τ`-covering of an
affine scheme over `S`. -/
@[stacks 03FJ "vanishing, standard covering"]
theorem isZero_cechCohomology_succ_quasiCoherentPresheaf (τ : CoveringTopology)
    (F : S.Modules) [F.IsQuasicoherent] (𝒱 : PreZeroHypercover.{u} U)
    (h : IsStandardCovering τ (fun i ↦ (𝒱.X i).left) (fun i ↦ (𝒱.f i).left))
    (p : ℕ) (hp : 0 < p) :
    IsZero (cechCohomology 𝒱 (quasiCoherentPresheafFunctor S F) p) := by
  have : Finite 𝒱.I₀ := h.finite_index
  have : IsAffine (∐ 𝒱.X).left := h.isAffine_left_sigmaObj τ S 𝒱
  exact isZero_cechCohomology_succ_quasiCoherentPresheaf_of_singleton U τ F 𝒱 h
    (isZero_cechCohomology_singleton_succ_quasiCoherentPresheaf U F (Sigma.desc 𝒱.f)
      (h.faithfullyFlat_left_sigmaDesc τ S 𝒱)) p hp

end AlgebraicGeometry
