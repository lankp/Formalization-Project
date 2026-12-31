/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SerreAffinenessCriterion/LongExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic

/-!
# The long exact sequence of the cohomology of an open

Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be an exact sequence of modules on a scheme and `U` an open.  If
`H¹(U, ℱ₁) = 0`, then `ℱ₂(U) ⟶ ℱ₃(U)` is surjective.  If `Hⁿ(U, ℱ₁)` and `Hⁿ(U, ℱ₃)` are zero, then
so is `Hⁿ(U, ℱ₂)`.

## Main definitions

* `DCAG.SerreAffinenessCriterion.cohomologyDeltaFunctor`: the cohomology of `U` as a `δ`-functor.

## Main results

* `DCAG.SerreAffinenessCriterion.surjective_app_of_isZero_hgroup_one`,
  `DCAG.SerreAffinenessCriterion.isZero_hgroup_of_shortExact`: these statements.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 010Q, 01E3
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.CohomologyVanishing

universe u

namespace DCAG.SerreAffinenessCriterion

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u}) (U : X.Opens) {S : ShortComplex (SheafOfModules.{u} X.ringCatSheaf)}

/-- The cohomology groups of an open `U` as a `δ`-functor on modules. -/
noncomputable abbrev cohomologyDeltaFunctor :=
  DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF X.ringCatSheaf U)

/-- If `H¹(U, ℱ₁) = 0` in a short exact sequence, then `ℱ₂(U) ⟶ ℱ₃(U)` is an epimorphism. -/
theorem epi_secF_map_g_of_isZero_hgroup_one (hS : S.ShortExact)
    (h : IsZero (Hgroup X.ringCatSheaf U 1 S.X₁)) :
    Epi ((secF X.ringCatSheaf U).map S.g) := by
  have hD := DCAG.CohomologyVanishing.isCohomologyDeltaFunctorRightDerived X.ringCatSheaf U
  have hδ : (cohomologyDeltaFunctor X U).δ hS 0 = 0 := h.eq_of_tgt _ _
  have hepi : Epi (((cohomologyDeltaFunctor X U).functor 0).map S.g) :=
    (ShortComplex.exact_iff_epi ((cohomologyDeltaFunctor X U).scδ₁ hS 0) hδ).1
      ((cohomologyDeltaFunctor X U).exact_δ₁ hS 0)
  have hnat := hD.isoZero.hom.naturality S.g
  have : IsIso (hD.isoZero.hom.app S.X₃) :=
    inferInstanceAs (IsIso (hD.isoZero.app S.X₃).hom)
  have hcomp : Epi (((cohomologyDeltaFunctor X U).functor 0).map S.g ≫
      hD.isoZero.hom.app S.X₃) := epi_comp _ _
  rw [hnat] at hcomp
  exact epi_of_epi (hD.isoZero.hom.app S.X₂) _

/-- If `H¹(U, ℱ₁) = 0` in a short exact sequence, then every section of `ℱ₃` over `U` lifts to `ℱ₂`.
-/
theorem surjective_app_of_isZero_hgroup_one (hS : S.ShortExact)
    (h : IsZero (Hgroup X.ringCatSheaf U 1 S.X₁)) :
    Function.Surjective (S.g.val.app (op U)) :=
  (AddCommGrpCat.epi_iff_surjective _).1 (epi_secF_map_g_of_isZero_hgroup_one X U hS h)

/-- If `Hⁿ(U, ℱ₁) = 0` and `Hⁿ(U, ℱ₃) = 0` in a short exact sequence, then `Hⁿ(U, ℱ₂) = 0`. -/
theorem isZero_hgroup_of_shortExact (hS : S.ShortExact) (n : ℕ)
    (h₁ : IsZero (Hgroup X.ringCatSheaf U n S.X₁))
    (h₃ : IsZero (Hgroup X.ringCatSheaf U n S.X₃)) :
    IsZero (Hgroup X.ringCatSheaf U n S.X₂) := by
  have hadd : ((cohomologyDeltaFunctor X U).functor n).Additive :=
    CategoryTheory.DeltaFunctor.additive (cohomologyDeltaFunctor X U) n
  have hpz : ((cohomologyDeltaFunctor X U).functor n).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  have hf : ((cohomologyDeltaFunctor X U).functor n).map S.f = 0 := h₁.eq_of_src _ _
  have hmono : Mono (((cohomologyDeltaFunctor X U).functor n).map S.g) :=
    (ShortComplex.exact_iff_mono (S.map ((cohomologyDeltaFunctor X U).functor n)) hf).1
      ((cohomologyDeltaFunctor X U).exact_map hS n)
  have hg : ((cohomologyDeltaFunctor X U).functor n).map S.g = 0 := h₃.eq_of_tgt _ _
  have key : IsZero (((cohomologyDeltaFunctor X U).functor n).obj S.X₂) := by
    refine (IsZero.iff_id_eq_zero _).2 ?_
    have h0 : 𝟙 (((cohomologyDeltaFunctor X U).functor n).obj S.X₂) ≫
        ((cohomologyDeltaFunctor X U).functor n).map S.g =
        0 ≫ ((cohomologyDeltaFunctor X U).functor n).map S.g := by
      rw [hg, comp_zero, zero_comp]
    exact (cancel_mono _).1 h0
  exact key


end DCAG.SerreAffinenessCriterion
