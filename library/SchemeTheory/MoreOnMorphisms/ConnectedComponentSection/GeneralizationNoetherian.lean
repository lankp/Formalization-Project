/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/
GeneralizationNoetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
import Mathlib.Algebra.Colimit.Ring
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Diagonal
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.BaseChange
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationOverDvr
public import SchemeTheory.MoreOnMorphisms.Reduced
public import SchemeTheory.PropertiesOfSchemes.DiscreteValuation
import SchemeTheory.LimitsOfSchemes.OverPullback

/-!
# Generalizations of points of `X⁰` for a locally Noetherian source

Let `f : X ⟶ Y` be flat and of finite presentation with a section, let `X⁰` be the union of the
connected components of the fibres that meet the section, and let `X` be locally Noetherian. If a
point of `X⁰` lies in a geometrically reduced fibre, then every generalization of it lies in `X⁰`.
A specialization in `X` is the image of the specialization in the spectrum of a discrete valuation
ring (Tag 054F), and the formation of `X⁰` commutes with base change (Tag 055M).

## Main results

* `AlgebraicGeometry.ConnectedAlongSection.mem_locus_of_specializes_of_isLocallyNoetherian`

## References

* [Stacks Project, Lemma 28.5.10 (Tag 054F)](https://stacks.math.columbia.edu/tag/054F)
* [Stacks Project, Situation 37.29.1 (Tag 055L)](https://stacks.math.columbia.edu/tag/055L)
* [Stacks Project, Lemma 37.29.2 (Tag 055M)](https://stacks.math.columbia.edu/tag/055M)
* [Stacks Project, Lemma 37.26.2 (Tag 0576)](https://stacks.math.columbia.edu/tag/0576)
* [Stacks Project, Lemma 37.29.5 (Tag 055Q)](https://stacks.math.columbia.edu/tag/055Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

namespace ConnectedAlongSection

/-- The generic point of the spectrum of a domain is the zero ideal. -/
private theorem genericPoint_spec_eq_bot (R : Type u) [CommRing R] [IsDomain R] :
    genericPoint (Spec (CommRingCat.of R)) = (⟨⊥, inferInstance⟩ : PrimeSpectrum R) := by
  refine (genericPoint_spec (Spec (CommRingCat.of R))).eq ?_
  change closure {(⟨⊥, inferInstance⟩ : PrimeSpectrum R)} = Set.univ
  rw [PrimeSpectrum.closure_singleton]
  simp

/-- Let `f : X ⟶ Y` be flat and of finite presentation with a section `s`, and let `X` be locally
Noetherian. If `x` lies in the locus `X⁰` and the fibre through `x` is geometrically reduced, then
every point specializing to `x` lies in `X⁰`. -/
theorem mem_locus_of_specializes_of_isLocallyNoetherian (D : ConnectedAlongSection.{u})
    (hfp : FinitePresentation D.f) [Flat D.f] [IsLocallyNoetherian D.X] {x x' : D.X}
    (hgr : GeometricallyReduced (D.f.fiberToSpecResidueField (D.f x)))
    (hx : x ∈ D.locus) (hspec : x' ⤳ x) : x' ∈ D.locus := by
  obtain ⟨R, hR, hDom, hDVR, g, hgη, hgc⟩ := exists_dvr_morphism_of_specializes D.X hspec
  let h : Spec (.of R) ⟶ D.Y := g ≫ D.f
  let D' := D.baseChange h
  -- The morphism `g` lifts to the base change.
  let t : Spec (.of R) ⟶ D'.X := pullback.lift g (𝟙 _) (Category.id_comp h).symm
  have ht (p) : t p ∈ D'.locus ↔ g p ∈ D.locus := by
    rw [D.locus_baseChange]
    exact Iff.of_eq (congrArg (· ∈ D.locus)
      congr($(show t ≫ pullback.fst D.f h = g from pullback.lift_fst _ _ _) p))
  have htf (p) : D'.f (t p) = p :=
    congr($(show t ≫ D'.f = 𝟙 _ from pullback.lift_snd _ _ _) p)
  have : Flat (Y := Spec (.of R)) D'.f := inferInstanceAs (Flat (pullback.snd D.f h))
  have hred : IsReduced (D'.f.fiber (IsLocalRing.closedPoint R)) := by
    refine isReduced_fiber_of_geometricallyReduced_fiberToSpecResidueField D'.f _ ?_
    refine (Set.ext_iff.1 (geometricallyReduced_fiber_set_eq_preimage_of_isPullback D.f D'.f _ h
      (.of_hasPullback D.f h)) _).2 ?_
    change GeometricallyReduced (D.f.fiberToSpecResidueField (D.f (g _)))
    rwa [hgc]
  rw [← hgη, ← ht]
  exact mem_locus_of_specializes_over_dvr D'.f D'.s D'.section_fac
    (finitePresentation_pullback_snd _ _ hfp) rfl (genericPoint_spec_eq_bot R) hred (htf _) (htf _)
    ((ht _).2 (hgc ▸ hx)) (((genericPoint_spec _).specializes trivial).map t.continuous)

end ConnectedAlongSection

end AlgebraicGeometry
