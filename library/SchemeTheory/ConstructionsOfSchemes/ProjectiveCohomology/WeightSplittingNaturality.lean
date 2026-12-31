/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveCohomology/WeightSplittingNaturality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveCohomology.TwistSections

/-!
# The restriction maps of a twist on `Proj` are the localization maps

Let `A = ⨁_{d ≥ 0} 𝒜 d` be a graded ring and let `f`, `g` be homogeneous of positive degrees with
`D₊(g) ⊆ D₊(f)`. The restriction map of the twist `𝒪(d)` from `D₊(f)` to `D₊(g)` is the localization
map between the parts of degree `d` of `A[1/f]` and `A[1/g]`. For the polynomial ring and
intersections of standard charts it preserves the weights of the Laurent monomials.

## Main results

* `DCAG.ProjectiveCohomology.standardOpenEquivTwist_map_homOfLE`: The restriction map of `𝒪(d)` from
  `D₊(f)` to a smaller standard open `D₊(g)` is the localization map from the elements of degree `d`
  of `A[1/f]` to those of `A[1/g]`, as degree-zero parts of the localizations of the shifted module
  ([Stacks, Tag 01M4]).
* `DCAG.ProjectiveCohomology.coe_sectionsTwistEquivAwayGrading_map_homOfLE`: The restriction map of
  `𝒪(d)` from `D₊(f)` to a smaller standard open `D₊(g)` is, on the parts of degree `d`, the map of
  localizations `A[1/f] → A[1/g]`.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj CategoryTheory
open TopologicalSpace Opposite

universe u

namespace DCAG.ProjectiveCohomology

/-! ### Clearing the denominator of a single fraction -/

section Fraction

variable {A : Type u} [CommRing A] (F : A)

/-- In `A[1/F]`, `F ^ m • (a / F ^ m) = a / 1`. -/
theorem pow_smul_mk_pow (a : A) (m : ℕ) :
    (F ^ m) • (LocalizedModule.mk a ⟨F ^ m, by exact ⟨m, rfl⟩⟩ : LocalizedModule.Away F A) =
      LocalizedModule.mk a 1 := by
  rw [LocalizedModule.smul'_mk,
    show (F ^ m) • a = (⟨F ^ m, by exact ⟨m, rfl⟩⟩ : Submonoid.powers F) • a from rfl,
    LocalizedModule.mk_cancel]

end Fraction

/-! ### Naturality of the standard-open identification, for a general graded ring -/

section Graded

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] {f g : A} {k l : ℕ}

/-- The restriction map of `𝒪(d)` from `D₊(f)` to a smaller standard open `D₊(g)` is the restriction
map of the degree-zero localizations ([Stacks, Tag 01M4]). -/
theorem standardOpenEquivTwist_map_homOfLE
    (hf : f ∈ 𝒜 k) (hk : 0 < k) (hg : g ∈ 𝒜 l) (hl : 0 < l)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) (d : ℤ)
    (x : (twistingSheaf 𝒜 d).val.obj (op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hg hl
        (((twistingSheaf 𝒜 d).val.map (homOfLE hfg).op).hom x) =
      (ProjectiveSpectrum.moduleRestrictionMaps 𝒜 (twistGrading (S := A) 𝒜 d) f g
          ⟨k, hk, hf⟩ ⟨l, hl, hg⟩ hfg).degreeZeroMap
        (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk x) := by
  obtain ⟨a, rfl⟩ :=
    (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk).symm.surjective x
  have key : ((twistingSheaf 𝒜 d).val.map (homOfLE hfg).op).hom
        ((associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hf hk).symm a) =
      (associatedModuleSheafStandardOpenEquiv 𝒜 (twistGrading (S := A) 𝒜 d) hg hl).symm
        ((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 (twistGrading (S := A) 𝒜 d) f g
          ⟨k, hk, hf⟩ ⟨l, hl, hg⟩ hfg).degreeZeroMap a) :=
    ProjectiveSpectrum.Proj.degreeZeroToSection_restriction 𝒜 (twistGrading (S := A) 𝒜 d) f g
      ⟨k, hk, hf⟩ ⟨l, hl, hg⟩ hfg a
  rw [key, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- The restriction map of `𝒪(d)` from `D₊(f)` to a smaller standard open `D₊(g)` is, on the parts
of degree `d`, the map of localizations `A[1/f] → A[1/g]`. -/
theorem coe_sectionsTwistEquivAwayGrading_map_homOfLE
    (hf : f ∈ 𝒜 k) (hk : 0 < k) (hg : g ∈ 𝒜 l) (hl : 0 < l)
    (hfg : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 f) (d : ℤ)
    (x : (twistingSheaf 𝒜 d).val.obj (op (ProjectiveSpectrum.basicOpen 𝒜 f))) :
    ((sectionsTwistEquivAwayGrading 𝒜 hg hl d
          (((twistingSheaf 𝒜 d).val.map (homOfLE hfg).op).hom x) : LocalizedModule.Away g A)) =
      (ProjectiveSpectrum.moduleRestrictionMaps 𝒜 (twistGrading (S := A) 𝒜 d) f g
          ⟨k, hk, hf⟩ ⟨l, hl, hg⟩ hfg).localizedMap
        ((sectionsTwistEquivAwayGrading 𝒜 hf hk d x : LocalizedModule.Away f A)) :=
  ((coe_sectionsTwistEquivAwayGrading 𝒜 hg hl d
          (((twistingSheaf 𝒜 d).val.map (homOfLE hfg).op).hom x)).trans
      (congrArg Subtype.val
        (standardOpenEquivTwist_map_homOfLE 𝒜 hf hk hg hl hfg d x))).trans
    (((ProjectiveSpectrum.moduleRestrictionMaps 𝒜 (twistGrading (S := A) 𝒜 d) f g
          ⟨k, hk, hf⟩ ⟨l, hl, hg⟩ hfg).degreeZeroMap_val _).trans
      (congrArg _ (coe_sectionsTwistEquivAwayGrading 𝒜 hf hk d x).symm))

end Graded

end DCAG.ProjectiveCohomology
