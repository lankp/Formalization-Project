/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjModuleSheafDegreeZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjModuleSheaf

/-!
# Sections given by elements of degree zero, on the charts of a relative `Proj`

Let `ℳ` be a graded module over a quasi-coherent graded algebra `𝒜` on a scheme. An element `m` of
degree zero of `ℳ(W)`, for `W` an affine open, gives the global section `m / 1` of the sheaf of
`ℳ(W)` on `Proj 𝒜(W)`.

## Main results

* `DCAG.RelativeProj.Situation.modulePushforwardMap_degreeZeroToGlobalSections`: for affine opens
  `W ≤ W'`, the comparison of the charts sends `m / 1` to `m|_W / 1`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01M7](https://stacks.math.columbia.edu/tag/01M7)
* [Stacks Project, Tag 0AG1](https://stacks.math.columbia.edu/tag/0AG1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjModuleComparison DCAG.SheafOfModules DCAG.GradedLocalization
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] ProjectiveSpectrum.isPrime
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.ProjModuleComparison

variable {A B M N : Type u} {σ τ : Type u}
  [CommRing A] [CommRing B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

/-- The map on the fibres of the sheaves of graded modules given by `f` sends `m / 1` to `f m /
1`. -/
theorem fibreMap_mk_one (φ : 𝒜 →+*ᵍ ℬ) (hφ : ℬ₊ ≤ 𝒜₊.map φ)
    (f : M →ₛₗ[φ.toRingHom] N) (y : ProjectiveSpectrum ℬ) (m : M) :
    fibreMap φ hφ f y
        (LocalizedModule.mk m
          (1 : (ProjectiveSpectrum.comapFun φ hφ y).asHomogeneousIdeal.toIdeal.primeCompl))
      = LocalizedModule.mk (f m) (1 : y.asHomogeneousIdeal.toIdeal.primeCompl) := by
  rw [fibreMap_mk]
  exact congrArg (LocalizedModule.mk (f m)) (Subtype.ext (by simp))

end DCAG.ProjModuleComparison

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} {ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra}
  [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

omit [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent] in
/-- For affine opens `W ≤ W'` of the base and an element `m` of degree zero of `ℳ(W')`, the
comparison of the charts sends the section `m / 1` over `V` to `m|_W / 1`. -/
theorem modulePushforwardMap_degreeZeroToGlobalSections
    {W W' : s.base.affineOpens} (h : W ≤ W') {V : (relativeProj s).Opens}
    (m : sectionModuleGrading ℳ W'.1 0) :
    ((modulePushforwardMap ℳ h).val.app (op V)).hom
        ((moduleChart ℳ W').val.map (homOfLE (le_top)).op
          (degreeZeroToGlobalSections (s.sectionRingGrading W'.1)
            (sectionModuleGrading ℳ W'.1) m))
      = (moduleChart ℳ W).val.map (homOfLE (le_top)).op
          (degreeZeroToGlobalSections (s.sectionRingGrading W.1) (sectionModuleGrading ℳ W.1)
            ⟨sectionModuleRestrictₛₗ ℳ h m.1,
              sectionModuleRestrictₛₗ_mem_grading ℳ h 0 m.2⟩) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  exact fibreMap_mk_one (gradedSectionRestriction s W.1 W'.1 h)
    (irrelevant_le_map_gradedSectionRestriction s W.1 W'.1 h W.2 W'.2)
    (sectionModuleRestrictₛₗ ℳ h) x.1 m.1

end DCAG.RelativeProj.Situation

end
