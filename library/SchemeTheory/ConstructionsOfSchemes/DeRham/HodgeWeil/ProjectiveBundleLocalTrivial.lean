/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/HodgeWeil/ProjectiveBundleLocalTrivial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.FibreProjectiveSpace
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponentModuleIso
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.Tactic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.RingTheory.Flat.Domain
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Dimension
public import Preliminaries.CommutativeAlgebra.InvertibleRankOneModule.Basic
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier

/-!
# The projective bundle over an open where the module is free

Let `ℰ` be a module on a scheme `X`, finite locally free of constant rank `r + 1`, and
`p : P = 𝐏(ℰ) ⟶ X` its projective bundle (`DCAG.Chow.bundle`), with twist `𝒪_P(1)`
(`DCAG.Chow.bundleTwist`). Let `s : X ⟶ Spec k` be a morphism to the spectrum of a ring. If
`ℰ` is free on an open `U ⊆ X` and `V ⊆ U` is open, then `p⁻¹V = ℙʳ_k ×_{Spec k} V`, by a
cartesian square along which `𝒪(1)` on `ℙʳ_k = Proj k[T₀, …, T_r]` pulls back to the
restriction of `𝒪_P(1)` to `p⁻¹V`.

The affine opens contained in an open on which `ℰ` is free form a basis of the topology of `X`.

## Main results

* `DCAG.HodgeWeil.exists_isPullback_freeProjectiveBundle`: `𝐏(𝒪_V^{r+1}) = ℙʳ_k ×_k V` for
  any `V ⟶ Spec k`, with `𝒪(1)` pulling back to the tautological twist.
* `DCAG.HodgeWeil.isBasis_affine_le_restrict_free`: the affine opens contained in an open on
  which `ℰ` is free form a basis of the topology of `X`.

## References

* [Stacks Project, Tag 0FMT](https://stacks.math.columbia.edu/tag/0FMT)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.RelativeProj (projectiveBundle projectiveBundleToBase tautologicalDatumTwist
  isInvertible_tautologicalDatumTwist)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.HodgeWeil

open DCAG.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff polyGrading)
open DCAG.AlgebraicGeometry.ProjectiveSpaceHodge (projectiveSpace)
open DCAG.SheafOfModules (pullbackPicardHom)

/-! ### The projective bundle of a free module -/

section FreeModel

variable (k : Type u) [CommRing k] {V : Scheme.{u}} (t : V ⟶ Spec (CommRingCat.of k)) (r : ℕ)

/-- **The projective bundle of `𝒪_V^{r+1}` is `ℙʳ_k ×_{Spec k} V`** for any morphism
`t : V ⟶ Spec k`, with `𝒪(1)` on `ℙʳ_k` pulling back to the tautological twist. -/
theorem exists_isPullback_freeProjectiveBundle :
    ∃ pr : (DCAG.SymGraded.freeProjectiveBundle (X := V) r).scheme ⟶ projectiveSpace k r,
      IsPullback pr (DCAG.SymGraded.freeProjectiveBundle (X := V) r).toBase
          (projToSpecCoeff k r) t ∧
        Nonempty ((Scheme.Modules.pullback pr).obj
            (DCAG.ProjectiveBundleDeRham.projectiveTwistOne k r) ≅
          DCAG.ProjectiveBundleSplitting.tautologicalTwist
            (DCAG.SymGraded.freeModule (X := V) (DCAG.SymGraded.coordIndex.{u} r))
            (DCAG.SymGraded.isQuasicoherentPieces_free (X := V)
              (DCAG.SymGraded.coordIndex.{u} r))) := by
  have sqA := DCAG.ProjectiveCohomology.isPullback_terminal_from_projModel k r
  let pr := sqA.lift ((DCAG.SymGraded.freeProjectiveBundle (X := V) r).toBase ≫ t)
    (DCAG.SymGraded.projectiveBundleToIntegralModel (X := V) r) (terminal.hom_ext _ _)
  have hfst : pr ≫ DCAG.ProjectiveCohomology.projModelToSpec k r =
      (DCAG.SymGraded.freeProjectiveBundle (X := V) r).toBase ≫ t := sqA.lift_fst _ _ _
  have hsnd : pr ≫ DCAG.ProjectiveCohomology.projModelMap r
      (DCAG.AlgebraicGeometry.ProjPolyChart.integralCoeffHom k) =
      DCAG.SymGraded.projectiveBundleToIntegralModel (X := V) r := sqA.lift_snd _ _ _
  have hcoeff := DCAG.ProjectiveBundleFibre.projToSpecCoeff_eq_projModelToSpec k r
  refine ⟨pr, ?_, ?_⟩
  · refine IsPullback.of_right (h₁₂ := DCAG.ProjectiveCohomology.projModelMap r
      (DCAG.AlgebraicGeometry.ProjPolyChart.integralCoeffHom k))
      (v₁₃ := terminal.from (AlgebraicGeometry.projectiveSpaceAtUniverse.{u} r))
      (h₂₂ := terminal.from (Spec (CommRingCat.of k))) ?_ ?_ ?_
    · rw [hsnd, show t ≫ terminal.from (Spec (CommRingCat.of k)) = terminal.from V from
        terminal.hom_ext _ _]
      exact DCAG.Chow.FreeTower.isPullback_projectiveBundleToIntegralModel V r
    · rw [hcoeff, hfst]
    · rw [hcoeff]
      exact sqA.flip
  · obtain ⟨β, -⟩ := DCAG.Chow.FreeTower.exists_tautologicalTwist_iso_pullback V r
    obtain ⟨γ⟩ := DCAG.AlgebraicGeometry.TwistChartLocality.hasPolyTwistTransport k r 1
    exact ⟨(Scheme.Modules.pullback pr).mapIso γ.symm ≪≫
      (Scheme.Modules.pullbackComp pr _).app _ ≪≫ (Scheme.Modules.pullbackCongr hsnd).app _ ≪≫
      β.symm⟩

end FreeModel

/-! ### Opens on which the module is free -/

section Basis

variable {X : Scheme.{u}} (E : X.Modules)

/-- **The affine opens contained in an open on which `ℰ` is free form a basis of the topology
of `X`**, for `ℰ` finite locally free of rank `r`. -/
theorem isBasis_affine_le_restrict_free (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E r] :
    Opens.IsBasis {V : X.Opens | IsAffineOpen V ∧ ∃ U : X.Opens, V ≤ U ∧
      Nonempty (E.restrict U.ι ≅
        SheafOfModules.free.{u} (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r)))} := by
  rw [Opens.isBasis_iff_nbhd]
  intro W x hx
  obtain ⟨U, hxU, hU⟩ := DCAG.ProjectiveBundle.exists_restrict_free E r x
  obtain ⟨V, hV, hxV, hVW⟩ := Opens.isBasis_iff_nbhd.mp (Scheme.isBasis_affineOpens X)
    (show x ∈ W ⊓ U from ⟨hx, hxU⟩)
  exact ⟨V, ⟨hV, U, hVW.trans inf_le_right, hU⟩, hxV, hVW.trans inf_le_left⟩

end Basis

end DCAG.HodgeWeil
