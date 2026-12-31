/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistPullbackRatio/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection

/-!
# The ratio of two sections of degree one of `𝒪(1)`

Let `p` and `q` be elements of degree one of a graded ring `𝒮`. On `D₊(q)` the section `p` of `𝒪(1)`
is the function `p / q` times the section `q`. Pullback of sections along a morphism is compatible
with multiplication by functions.

## Main definitions

* `O1`: the sheaf `𝒪(1)` on `Proj S`, as a module on the scheme.

## Main results

* `degreeSection_res_eq`: for `p` and `q` of degree one, the section `p` of `𝒪(1)` is on `D₊(q)` the
  fraction `p / q` times the section `q`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01MN](https://stacks.math.columbia.edu/tag/01MN)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MS](https://stacks.math.columbia.edu/tag/01MS)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjTwistSections
open HomogeneousLocalization

namespace DCAG.TwistPullbackRatio

universe u w

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
  DCAG.SheafOfModules.TensorSheafification.structureSheaf
attribute [local instance_reducible] ProjectiveSpectrum.top

/-- The sheaf `𝒪(1)` on `Proj S`, as a module on the scheme. -/
noncomputable abbrev O1 : (AlgebraicGeometry.Proj 𝒮).Modules := twistingSheaf 𝒮 (1 : ℤ)

/-- For `p` and `q` of degree one, the section `p` of `𝒪(1)` is on `D₊(q)` the fraction `p / q`
times the section `q`. -/
theorem degreeSection_res_eq {p q : S} (hp : p ∈ 𝒮 1) (hq : q ∈ 𝒮 1) :
    (O1 𝒮).presheaf.map
        (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
        (degreeSection 𝒮 1 ⟨p, hp⟩) =
      (AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
          (Away.mk 𝒮 hq 1 p (by simpa using hp)) •
        (O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩) := by
  refine Subtype.ext (funext fun x ↦ ?_)
  have key : ∀ (a : S) (ha : a ∈ 𝒮 1), ((O1 𝒮).presheaf.map
        (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
        (degreeSection 𝒮 1 ⟨a, ha⟩)).1 x =
      Localization.mk a (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl) :=
    fun a ha ↦ degreeSection_apply 𝒮 1 ⟨a, ha⟩ _
  have hR : ((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
          (Away.mk 𝒮 hq 1 p (by simpa using hp)) •
        (O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩)).1 x =
      HomogeneousLocalization.val
          (((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
            (Away.mk 𝒮 hq 1 p (by simpa using hp))).1 x) *
        ((O1 𝒮).presheaf.map
          (homOfLE (le_top (a := AlgebraicGeometry.Proj.basicOpen 𝒮 q))).op
          (degreeSection 𝒮 1 ⟨q, hq⟩)).1 x := rfl
  have hval : HomogeneousLocalization.val
      (((AlgebraicGeometry.Proj.awayToSection 𝒮 q).hom
        (Away.mk 𝒮 hq 1 p (by simpa using hp))).1 x) =
      Localization.mk p ⟨q ^ 1, _⟩ := rfl
  rw [key p hp, hR, hval, key q hq, Localization.mk_mul]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp; ring))

end DCAG.TwistPullbackRatio

end
