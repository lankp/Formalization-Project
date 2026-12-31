/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Morphisms from objects placed in one degree that are surjective in cohomology

For an object `E` of the derived category of an abelian category and an integer `n` there is a
morphism to `E` from an object placed in degree `n` that is an epimorphism on `Hⁿ`: the inclusion of
the `n`-cycles of a complex that represents `E`.

## Main results

* `DerivedCategory.exists_single_hom_epi_homology`: the statement above.

## Tags

derived category, cohomology, cycles
-/

public section

open CategoryTheory

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C]

/-- For a complex `K` the inclusion of the `n`-cycles, placed in degree `n`, is an epimorphism on
`Hⁿ`. -/
private theorem epi_homologyMap_mkHomFromSingle_iCycles (K : CochainComplex C ℤ) (n : ℤ) :
    Epi (HomologicalComplex.homologyMap (HomologicalComplex.mkHomFromSingle (K.iCycles n)
      (fun _ _ ↦ K.iCycles_d _ _)) n) := by
  let f := HomologicalComplex.mkHomFromSingle (K.iCycles n) (fun _ _ ↦ K.iCycles_d n _)
  let s := HomologicalComplex.liftCycles _
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (K.cycles n)).inv (n + 1) (by simp)
    (by simp)
  have h : s ≫ HomologicalComplex.cyclesMap f n = 𝟙 _ := by
    rw [← cancel_mono (K.iCycles n)]
    simp [s, f]
  have : IsSplitEpi (HomologicalComplex.cyclesMap f n) := ⟨⟨⟨s, h⟩⟩⟩
  exact epi_of_epi_fac (HomologicalComplex.homologyπ_naturality f n)

variable [HasDerivedCategory C]

/-- There is a morphism to `E` from an object placed in degree `n` that is an epimorphism on
`Hⁿ`. -/
theorem exists_single_hom_epi_homology (E : DerivedCategory C) (n : ℤ) :
    ∃ (Z : C) (φ : (singleFunctor C n).obj Z ⟶ E), Epi ((homologyFunctor C n).map φ) := by
  let K := Q.objPreimage E
  let f := HomologicalComplex.mkHomFromSingle (K.iCycles n) (fun _ _ ↦ K.iCycles_d n _)
  have hf : Epi ((homologyFunctor C n).map (Q.map f)) := by
    have := epi_homologyMap_mkHomFromSingle_iCycles K n
    have h : Epi ((HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).map f) := this
    exact ((MorphismProperty.epimorphisms C).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso (homologyFunctorFactors C n)).app (Arrow.mk f))).mpr h
  refine ⟨K.cycles n, (singleFunctorIsoCompQ C n).hom.app _ ≫ Q.map f ≫
    (Q.objObjPreimageIso E).hom, ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

end DerivedCategory
