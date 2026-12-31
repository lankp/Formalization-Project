/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.WeakApproximability.ModuleDerivedCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.MoreOnAlgebra.Resolution.LeftResolution
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import TriangulatedCategories.WeakApproximability.AisleClosure
public import TriangulatedCategories.WeakApproximability.AisleVanishing
public import TriangulatedCategories.WeakApproximability.CoprodOfComplexes

/-!
# Generation of the standard aisle of `D(A)` by the regular module

For a commutative ring `A`, the aisle `D^{≤ 0}` of the standard `t`-structure of `D(A)` is the
closure under coproducts and extensions of the shifts `A[n]`, `n ≥ 0`, of the regular module:
every object of `D^{≤ 0}` is represented by a complex of projective modules strictly in degrees
`≤ 0` (AxiomMath's `DCAG.TorAmplitude.exists_projective_representative_of_isLE`,
StacksFrontier, `Homology/TorAmplitude/FlatResolution.lean`), which is filtered by its brutal
truncations, whose terms are resolved by free modules.

## Main results

* `DCAG.WeakApproximability.Affine.coprod_Q_single_free`: free modules in degree `i` lie in
  a closure under coproducts and extensions which contains the regular module in degree `i`.
* `DCAG.WeakApproximability.Affine.coprod_shiftTail_Q_single_zero`: every module in degree
  zero lies in the closure of the shifts `A[n]`, `n ≥ 0`.
* `DCAG.WeakApproximability.Affine.le_zero_eq_coprod_shiftTail_regularModule`.

## Implementation notes

The statement holds at every model of `D(ModuleCat.{u} A)` with morphisms in `Type u`, the
universe of the coproducts of the closure `Coprod` (see
`library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/ModuleDerivedCategory.lean`).
-/

public section

namespace DCAG.WeakApproximability.Affine

open CategoryTheory Limits Pretriangulated

universe u

variable (A : Type u) [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Let `S` be a class of objects of `D(A)` and `i` an integer.  If the regular module in degree `i`
lies in the closure of `S` under coproducts and extensions, so does every free module in
degree `i`. -/
theorem coprod_Q_single_free {S : ObjectProperty (DerivedCategory (ModuleCat.{u} A))} {i : ℤ}
    (h : Coprod.{u} S (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) i).obj (ModuleCat.of A A))))
    (I : Type u) :
    Coprod.{u} S (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) i).obj
        ((ModuleCat.free A).obj I))) := by
  let F := HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) i
  let K : I → CochainComplex (ModuleCat.{u} A) ℤ := fun _ ↦ F.obj (ModuleCat.of A A)
  have : CochainComplex.IsKProjective (F.obj (ModuleCat.of A A)) :=
    CochainComplex.isKProjective_of_projective _ i
  let pres : ColimitPresentation (Discrete I) (F.obj ((ModuleCat.free A).obj I)) :=
    { diag := Discrete.functor (fun _ : I ↦ ModuleCat.of A A) ⋙ F
      ι := (F.mapCocone (ModuleCat.finsuppCocone A A I)).ι
      isColimit := isColimitOfPreserves F (ModuleCat.finsuppCoconeIsColimit A A I) }
  let e : (CochainComplex.coproductCocone K).pt ≅ F.obj ((ModuleCat.free A).obj I) :=
    IsColimit.coconePointUniqueUpToIso (CochainComplex.isColimitCoproductCocone K)
      (pres.changeDiag (Discrete.natIsoFunctor (F := pres.diag)).symm).isColimit
  exact (Coprod.{u} S).prop_of_iso (DerivedCategory.Q.mapIso e)
    (coprod_Q_coproductComplex S (fun _ : I ↦ F.obj (ModuleCat.of A A)) fun _ ↦ h)

/-- A module in degree zero lies in the closure under coproducts and extensions of the shifts
`A[n]`, `n ≥ 0`, of the regular module, by a resolution by free modules. -/
theorem coprod_shiftTail_Q_single_zero (M : ModuleCat.{u} A) :
    Coprod.{u} (shiftTail
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) 0)
      (DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj M)) := by
  let G := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let R := ModuleCat.freeResolution A M
  have hterm (i : ℤ) (hi : i ≤ 0) : Coprod.{u} (shiftTail G 0) (DerivedCategory.Q.obj
      ((HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) i).obj
        (R.cochainComplex.X i))) := by
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hi
    obtain ⟨I, ⟨eI⟩⟩ := ModuleCat.exists_freeResolutionComplex_X_iso_free A M k
    let e := (HomologicalComplex.single (ModuleCat.{u} A)
      (ComplexShape.up ℤ) (-(k : ℤ))).mapIso (R.cochainComplexXIso (-(k : ℤ)) k ≪≫ eI)
    refine (Coprod.{u} (shiftTail G 0)).prop_of_iso (DerivedCategory.Q.mapIso e).symm
      (coprod_Q_single_free A (.of_mem _ (shiftTail_iff.mpr ⟨k, by lia, ⟨?_⟩⟩)) I)
    exact (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
      (k : ℤ) (-k) 0 (by lia)).app (ModuleCat.of A A)).symm
  have hR := coprod_Q_obj_projective_of_isStrictlyLE_zero
    R.cochainComplex (shiftTail G 0) hterm (fun {_} h ↦ coprod_shiftTail_shift (by lia) h)
  exact (Coprod.{u} (shiftTail G 0)).prop_of_iso (asIso (DerivedCategory.Q.map R.π')) hR

/-- **The standard aisle of `D(A)` is generated by the regular module**: `D^{≤ 0}` is the closure
under coproducts and extensions of the shifts `A[n]`, `n ≥ 0`. -/
theorem le_zero_eq_coprod_shiftTail_regularModule :
    DerivedCategory.TStructure.t.le 0 =
      Coprod.{u} (shiftTail
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) 0) := by
  let G := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  apply le_antisymm
  · intro X hX
    have : X.IsLE 0 := (DerivedCategory.TStructure.t.le_iff_isLE X 0).mp hX
    obtain ⟨P, _, _, ⟨e⟩⟩ := DCAG.TorAmplitude.exists_projective_representative_of_isLE X 0
      ((DerivedCategory.isLE_iff X 0).1 this)
    refine (Coprod.{u} (shiftTail G 0)).prop_of_iso e.symm
      (coprod_Q_obj_projective_of_isStrictlyLE_zero P (shiftTail G 0) (fun i hi ↦ ?_)
        (fun {_} h ↦ coprod_shiftTail_shift (by lia) h))
    exact (Coprod.{u} (shiftTail G 0)).prop_of_iso
      (((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
        (-i) i 0 (by lia)).app (P.X i))
      (coprod_shiftTail_shift (G := G) (n := -i) (by lia)
        (coprod_shiftTail_Q_single_zero A (P.X i)))
  · exact DCAG.WeakApproximability.coprod_shiftTail_le _ _ 0
      (singleFunctor_regularModule_mem_le_zero A)

end DCAG.WeakApproximability.Affine
