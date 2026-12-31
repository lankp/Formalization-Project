/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ProjectiveSpaceEmbeddingTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjTwistQuotient.Basic
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjMapTwistDegreeSection.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistDegreeOneCover.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.ProjClosedSubschemeKernel
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.Divisors.TwistOneIdealSheaf
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.ResolutionOfSurfaces.Blowup.ProjectiveSpaceEmbedding

/-!
# The twisting sheaves on the blowup of an affine scheme

Let `I` be an ideal of a ring `R` with generators `x₀, …, x_{m-1}`, and `X` the blowup of `Spec R`
in `I`, a closed subscheme of the projective space over `R`. The sheaf `𝒪_X(d)` is the restriction
of `𝒪(d)`, its class in the Picard group is additive in `d`, and `𝒪_X(E) ≅ 𝒪_X(-1)` for the
exceptional divisor `E`.

## Main definitions

* `DCAG.Blowup.blowUpSpecToProjSpacePullbackTwistIso`: the restriction of `𝒪(d)` to the blowup.
* `DCAG.Blowup.twistPicardClass`: the class of `𝒪_X(d)`.

## Main results

* `DCAG.Blowup.twistPicardClass_add`
* `DCAG.Blowup.nonempty_invertibleSheaf_comap_toSpec_iso_twistingSheaf_neg_one`

## References

* [Stacks Project, Tag 0AGQ](https://stacks.math.columbia.edu/tag/0AGQ)
* [Stacks Project, Tag 01N1](https://stacks.math.columbia.edu/tag/01N1)
* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0B3P](https://stacks.math.columbia.edu/tag/0B3P)
* [Stacks Project, Tag 01MO](https://stacks.math.columbia.edu/tag/01MO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheaf)
open DCAG.RingedSpace (structureIsSheaf)

universe u

namespace DCAG.Blowup

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (I : Ideal R)

/-- The pullback of `𝒪(d)` from the projective space over `R` to the blowup is `𝒪(d)`. -/
def blowUpSpecToProjSpacePullbackTwistIso {m : ℕ} (x : Fin m → R) (hx : ∀ i, x i ∈ I)
    (hspan : I = Ideal.span (Set.range x)) (d : ℤ) :
    (Scheme.Modules.pullback (blowUpSpecToProjSpace I x hx hspan)).obj
        (twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin m) R) d) ≅
      twistingSheaf (reesGrading I) d :=
  DCAG.AlgebraicGeometry.ProjMapTwistDegreeSection.pullbackTwistIso
    (reesPresentation I x hx) _ (surjective_reesPresentation I x hx hspan)
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin m) R) d

/-! ### Classes in the Picard group -/

/-- The class of `𝒪(m)` on an affine blowup in the Picard group. -/
abbrev twistPicardClass (m : ℤ) : DCAG.Picard.ofScheme (blowUpSpec I) :=
  DCAG.SheafOfModules.picardClass (blowUpSpec I).presheaf
    (structureIsSheaf (blowUpSpec I).toRingedSpace)
    (twistingSheaf (reesGrading I) m) (isInvertible_blowUpTwist I m)

/-- The class of `𝒪(m)` on an affine blowup is additive in `m`. -/
theorem twistPicardClass_add (m m' : ℤ) :
    twistPicardClass I (m + m') = twistPicardClass I m + twistPicardClass I m' := by
  have hm : DCAG.SheafOfModules.IsInvertible (blowUpSpec I).presheaf
      (structureIsSheaf (blowUpSpec I).toRingedSpace) (twistingSheaf (reesGrading I) m) :=
    isInvertible_blowUpTwist I m
  have hm' : DCAG.SheafOfModules.IsInvertible (blowUpSpec I).presheaf
      (structureIsSheaf (blowUpSpec I).toRingedSpace) (twistingSheaf (reesGrading I) m') :=
    isInvertible_blowUpTwist I m'
  have htens := DCAG.SheafOfModules.tensorProduct_isInvertible (blowUpSpec I).presheaf
    (structureIsSheaf (blowUpSpec I).toRingedSpace)
    (twistingSheaf (reesGrading I) m) (twistingSheaf (reesGrading I) m')
  refine Eq.trans ?_ (DCAG.SheafOfModules.picardClass_tensorSheaf (blowUpSpec I).presheaf
    (structureIsSheaf (blowUpSpec I).toRingedSpace) (twistingSheaf (reesGrading I) m)
    (twistingSheaf (reesGrading I) m') hm hm' htens).symm
  refine (DCAG.SheafOfModules.picardClass_eq_iff (blowUpSpec I).presheaf
    (structureIsSheaf (blowUpSpec I).toRingedSpace) _ _
    (isInvertible_blowUpTwist I (m + m')) htens).2 ⟨?_⟩
  exact (DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (reesGrading I)
    (iSup_basicOpen_reesGrading_one_eq_top I) m m').symm

/-- The class of `𝒪(0)` is zero. -/
theorem twistPicardClass_zero : twistPicardClass I 0 = 0 := by
  have h := twistPicardClass_add I 0 0
  rw [add_zero] at h
  exact left_eq_add.mp h

/-- The class of `𝒪(-1)` is the negative of that of `𝒪(1)`. -/
theorem twistPicardClass_neg_one :
    twistPicardClass I (-1) = -twistPicardClass I 1 := by
  have h := twistPicardClass_add I 1 (-1)
  rw [add_neg_cancel, twistPicardClass_zero] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- The invertible sheaf of the exceptional divisor of an affine blowup is `𝒪(-1)`. -/
theorem nonempty_invertibleSheaf_comap_toSpec_iso_twistingSheaf_neg_one :
    Nonempty (DCAG.Divisors.invertibleSheaf'
        ((Scheme.IdealSheafData.ofIdealTop
            (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I)) ≅
      twistingSheaf (reesGrading I) (-1)) := by
  have := isEffectiveCartierDivisor_comap_toSpec_ofIdealTop I
  have hneg : DCAG.Divisors.negativeTwistPicardClass
      ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I)) =
      twistPicardClass I 1 :=
    (DCAG.SheafOfModules.picardClass_eq_iff (blowUpSpec I).presheaf
      (structureIsSheaf (blowUpSpec I).toRingedSpace) _
      (twistingSheaf (reesGrading I) 1)
      (DCAG.Divisors.isInvertible_negativeTwist_picard _)
      (isInvertible_blowUpTwist I 1)).2
      ⟨(twistOneIsoExceptionalIdealSheafOfIdealTop I).symm⟩
  have hpos : DCAG.Divisors.picardClass
      ((Scheme.IdealSheafData.ofIdealTop
        (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I)).comap (toSpec I)) =
      twistPicardClass I (-1) := by
    rw [twistPicardClass_neg_one, ← hneg, DCAG.Divisors.negativeTwistPicardClass_eq_neg, neg_neg]
  exact (DCAG.SheafOfModules.picardClass_eq_iff (blowUpSpec I).presheaf
    (structureIsSheaf (blowUpSpec I).toRingedSpace) _ _
    (DCAG.Divisors.isInvertible_invertibleSheaf_picard _)
    (isInvertible_blowUpTwist I (-1))).1 hpos

end DCAG.Blowup

end
