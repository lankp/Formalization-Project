/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/IteratedCentreFlatness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CommutativeAlgebra.Blowup.SecondCentreFactorization
public import SchemeTheory.Divisors.AdmissibleComposition
public import SchemeTheory.Divisors.AffineBlowupCharts
public import SchemeTheory.Divisors.ChartSectionRing
public import SchemeTheory.Divisors.SuccessiveCentre
public import SchemeTheory.MoreOnFlatness.Flattening.StrictTransformFlatnessTransport
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture

/-!
# Flatness of iterated strict transforms

## Main results

* `AlgebraicGeometry.isFlatOver_strictTransformSheaf_of_iterated`: let the blowup in `K` be the
  composite of the blowups in `I` and `J`. If the strict transform with respect to `J` of the strict
  transform with respect to `I` of a module is flat, then so is the strict transform with respect to
  `K`.
* `AlgebraicGeometry.exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_successive`: for
  admissible blowups in `I` and `J` there is such a `K`.

## References

* [Stacks Project, Tag 080B](https://stacks.math.columbia.edu/tag/080B)
* [Stacks Project, Tag 080I](https://stacks.math.columbia.edu/tag/080I)
* [Stacks Project, Tag 080L](https://stacks.math.columbia.edu/tag/080L)
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- Let the blowup of `S` in `K` be the composite of the blowups in `I` and `J`.  If the strict
transform with respect to `J` of the strict transform of `F` with respect to `I` is flat, then so is
the strict transform of `F` with respect to `K`. -/
theorem isFlatOver_strictTransformSheaf_of_iterated (f : X ⟶ S) (I K : S.IdealSheafData)
    (J : (blowUp I).IdealSheafData)
    (hK : K.supportSet = I.supportSet ∪ (blowUpToBase I).base '' J.supportSet)
    (e : Over.mk (blowUpToBase J ≫ blowUpToBase I) ≅ Over.mk (blowUpToBase K))
    (F : X.Modules) [F.IsQuasicoherent]
    (hflat : IsFlatOver
        (pullback.snd (pullback.snd f (blowUpToBase I)) (blowUpToBase J)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf (pullback.snd f (blowUpToBase I)) (blowUpToBase J)
        (exceptionalIdeal J)
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F))) :
    IsFlatOver (pullback.snd f (blowUpToBase K)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf f (blowUpToBase K) (exceptionalIdeal K) F) := by
  let f₁ := pullback.snd f (blowUpToBase I)
  obtain ⟨g, hg, hq, e', -⟩ := DCAG.StrictTransform.strictTransformSheaf_comp_blowUp f I K J hK e F
  exact (isFlatOver_iff_of_schemeIsos (pullback.snd f₁ (blowUpToBase J))
    (pullback.snd f (blowUpToBase K)) g ((Over.forget S).mapIso e) hq.symm _ _ e'.symm).mp hflat

/-- Let `I` be a centre on `S` and `J` a centre on the blowup in `I`, both of finite presentation
with support outside `U`.  If the strict transform with respect to `J` of the strict transform of
`F` with respect to `I` is flat, then there is a centre on `S` of finite presentation with support
outside `U` for which the strict transform of `F` is flat. -/
theorem exists_isAdmissibleBlowup_isFlatOver_strictTransformSheaf_of_successive
    [CompactSpace S] [QuasiSeparatedSpace S]
    (f : X ⟶ S) (F : X.Modules) [F.IsQuasicoherent] (U : S.Opens) (I : S.IdealSheafData)
    (hI : FinitePresentation I.subschemeι) (hUI : Disjoint (U : Set S) (I.support : Set S))
    (J : (blowUp I).IdealSheafData) (hJ : FinitePresentation J.subschemeι)
    (hUJ : Disjoint ((blowUpToBase I ⁻¹ᵁ U : (blowUp I).Opens) : Set (blowUp I))
      (J.support : Set (blowUp I)))
    (hflat : IsFlatOver
        (pullback.snd (pullback.snd f (blowUpToBase I)) (blowUpToBase J)).toLRSHom.toShHom
      (DCAG.StrictTransform.sheaf (pullback.snd f (blowUpToBase I)) (blowUpToBase J)
        (exceptionalIdeal J)
        (DCAG.StrictTransform.sheaf f (blowUpToBase I) (exceptionalIdeal I) F))) :
    ∃ K : S.IdealSheafData, FinitePresentation K.subschemeι ∧
      Disjoint (U : Set S) (K.support : Set S) ∧
      DCAG.Blowup.IsAdmissibleBlowup U (blowUpToBase K) ∧
      IsFlatOver (pullback.snd f (blowUpToBase K)).toLRSHom.toShHom
        (DCAG.StrictTransform.sheaf f (blowUpToBase K) (exceptionalIdeal K) F) := by
  obtain ⟨K, hfp, hUK, hsupp, ⟨e⟩⟩ :=
    DCAG.Blowup.exists_centre_of_successive U I hI hUI J hJ hUJ
  exact ⟨K, hfp, hUK,
    (DCAG.Blowup.isAdmissibleBlowup_iff U (blowUpToBase K)).mpr
      ⟨K, hfp, hUK, Iso.refl _, Category.id_comp _⟩,
    isFlatOver_strictTransformSheaf_of_iterated f I K J hsupp e F hflat⟩

end AlgebraicGeometry
