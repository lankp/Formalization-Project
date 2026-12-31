/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleUnitSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleStructureMorphism

/-!
# The generation condition of a triple implies the unit axiom

Let `A = ⨁_{n ≥ 0} 𝒜 n` be a graded ring, `Y` a scheme, `L` an invertible `𝒪_Y`-module and `ψ :
A^{(d)} ⟶ Γ_*(Y, L)` a multiplicative family of additive maps. If the nonvanishing opens of the
values of `ψ` in degree `d` cover `Y`, then `ψ(1) = 1`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTripleUnitSection.toFun_zero_eq_unitGlobal`: The unit axiom of a
  graded ring map holds for every `ψ` satisfying the generation condition: the degree-zero value of
  `ψ` at `1` is the unit section of `L^{⊗ 0} = 𝒪_Y`.

## References

* [Stacks Project, Tag 01N8](https://stacks.math.columbia.edu/tag/01N8)
* [Stacks Project, Tag 01NB](https://stacks.math.columbia.edu/tag/01NB)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.MorphismToProjUniversal
open DCAG.AlgebraicGeometry.ProjChartFromRatios
open DCAG.AlgebraicGeometry.ProjSectionsUnique (eq_of_smul_restrict_eq)
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.SectionProduct (globalSection)
open DCAG.SectionRingProjMorphism.ToSpecZero (unitSec)
open DCAG.TensorPowerTrivialize (resTop)

universe u w

namespace DCAG.AlgebraicGeometry.ProjTripleUnitSection

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {σ : Type w} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {d : ℕ} {Y : Scheme.{u}} {L : Y.Modules}
  [DCAG.Ample.IsInvertibleModule Y L]

/-- `ψ(1)` restricts to the unit section over the nonvanishing open of any `ψ(f)`, `f ∈ A_d`. -/
theorem resTop_toFun_zero (ψ : VeroneseSections 𝒜 d L) (a : 𝒜 (0 * d)) (ha : (a : A) = 1)
    (f : 𝒜 d) :
    resTop (tensorPow L 0) (ψ.toFun 0 a) (nonvanishingOpen Y L (psiSection 𝒜 ψ f))
      = resTop (tensorPow L 0) (unitGlobal L)
          (nonvanishingOpen Y L (psiSection 𝒜 ψ f)) := by
  set W := nonvanishingOpen Y L (psiSection 𝒜 ψ f) with hWdef
  have h2 := congrArg
    (fun z ↦ (tensorPow L 0).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op z)
    (divUnit_resTop_top (ψ.toFun 0 a))
  simp only at h2
  rw [DCAG.TensorPowerTrivialize.res_resTop,
    DCAG.TensorPowerTrivialize.map_smul_resTop] at h2
  have hf1 : (f : A) ∈ 𝒜 (1 * d) := by simp
  have hmul := ψ.map_mul 1 0 ⟨(f : A), hf1⟩ a ⟨(f : A), hf1⟩ (by rw [ha, mul_one])
  have h3 := resTop_mulSections_smul_right L (ψ.toFun 1 ⟨(f : A), hf1⟩) h2
  rw [← hmul, mulSections_unitGlobal_right] at h3
  have hpow : ψ.toFun 1 ⟨(f : A), hf1⟩ = ψ.pow f.2 1 :=
    ψ.toFun_eq_pow f.2 1 _ (pow_one _).symm
  rw [hpow] at h3
  have hone := eq_of_smul_restrict_eq (tensorPow L 1) (ψ.pow f.2 1)
    (nonvanishingOpen_psiSection 𝒜 ψ f).le (by rw [one_smul]) h3
  rw [h2, ← hone, one_smul]

/-- The unit axiom of a graded ring map holds for every `ψ` satisfying the generation condition:
the degree-zero value of `ψ` at `1` is the unit section of `L^{⊗ 0} = 𝒪_Y`. -/
theorem toFun_zero_eq_unitGlobal (ψ : VeroneseSections 𝒜 d L)
    (hgen : ⨆ f : 𝒜 d, nonvanishingOpen Y L (psiSection 𝒜 ψ f) = ⊤)
    (a : 𝒜 (0 * d)) (ha : (a : A) = 1) :
    ψ.toFun 0 a = unitGlobal L := by
  refine sub_eq_zero.mp (DCAG.Algebraization.eq_zero_of_affine_cover _
    (fun f : 𝒜 d ↦ nonvanishingOpen Y L (psiSection 𝒜 ψ f)) hgen fun B f hBV hBU ↦ ?_)
  have e1 := fun x : Γ(tensorPow L 0, ⊤) ↦
    DCAG.TensorPowerTrivialize.res_resTop (tensorPow L 0) x (homOfLE hBU)
  have e3 : ∀ x : Γ(tensorPow L 0, ⊤),
      (tensorPow L 0).val.map (homOfLE hBV).op x
        = resTop (tensorPow L 0) x (B : Y.Opens) := fun _ ↦ rfl
  rw [e3, ← resTopHom_apply, map_sub]
  refine sub_eq_zero_of_eq ?_
  rw [resTopHom_apply, resTopHom_apply, ← e1, ← e1, resTop_toFun_zero 𝒜 ψ a ha f]

end DCAG.AlgebraicGeometry.ProjTripleUnitSection
