/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/SequentialColimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Preliminaries.CohomologyOfSheaves.KFlat.Defs
import Preliminaries.CohomologyOfSheaves.KFlat.TensorProduct
import Preliminaries.MoreOnAlgebra.KFlat.Flat
import Preliminaries.Tags.StacksAttribute

/-!
# A sequential colimit of K-flat complexes is K-flat

Let `R` be a sheaf of commutative rings on a site. A cochain complex of `R`-modules is K-flat when
tensoring it with any acyclic complex gives an acyclic complex. A sequential colimit of K-flat
complexes is again K-flat.

## Main results

* `DCAG.SheafOfModules.kFlat_colimit`: a sequential colimit of K-flat complexes of sheaves of
  modules is K-flat.

## References

* [Stacks Project, Tag 06YE](https://stacks.math.columbia.edu/tag/06YE)
-/

@[expose] public section

attribute [local implicit_reducible] CategoryTheory.sheafCompose

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).Additive]
  [∀ M, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R) (ComplexShape.up ℤ)]

/-- The sections of `DCAG.SheafOfModules.Tensor.ringSheaf R` over `X` form a commutative ring. -/
noncomputable local instance (X : Cᵒᵖ) :
    CommRing ((DCAG.SheafOfModules.Tensor.ringSheaf R).obj.obj X) :=
  inferInstanceAs (CommRing (R.obj.obj X))

/-- Presheaves of modules over `DCAG.SheafOfModules.Tensor.ringSheaf R` have `w`-small
colimits. -/
noncomputable local instance :
    HasColimitsOfSize.{w, w}
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
  ⟨fun K _ ↦ PresheafOfModules.hasColimitsOfShape _ K⟩

/-- Coproducts of presheaves of modules over `DCAG.SheafOfModules.Tensor.ringSheaf R`. -/
noncomputable local instance (K : Type w) :
    HasColimitsOfShape (Discrete K)
      (PresheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R).obj) :=
  PresheafOfModules.hasColimitsOfShape _ _

/-- Coproducts of sheaves of modules over `DCAG.SheafOfModules.Tensor.ringSheaf R`. -/
noncomputable local instance (K : Type w) :
    HasColimitsOfShape (Discrete K)
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :=
  SheafOfModules.instHasColimitsOfShapeOfPresheafOfModulesObjFunctorOppositeRingCatIsSheaf _ _

/-- A sequential colimit of K-flat complexes of sheaves of modules is K-flat. -/
@[stacks 06YE]
theorem kFlat_colimit
    (K : ℕ ⥤ CochainComplex (SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)) ℤ)
    (hK : ∀ n : ℕ, IsKFlat R (K.obj n)) :
    IsKFlat R (colimit K) := by
  intro F hF
  let A := SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)
  let B :=
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).mapBifunctorHomologicalComplex
      (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  let T := B.obj F ⋙ HomologicalComplex₂.totalFunctor A
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)
  have (M : A) : PreservesColimitsOfShape ℕ
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R).obj M) :=
    have := sheafTensor_obj_preservesSmallestColimits R M
    inferInstance
  let : PreservesColimit K (B.obj F) :=
    CochainComplex.KFlat.preservesColimit_mapBifunctorObj K F
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} R)
  let : PreservesColimit (K ⋙ B.obj F)
      (HomologicalComplex₂.totalFunctor A (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)) :=
    CochainComplex.KFlat.preservesColimit_totalFunctor (ComplexShape.up ℤ) (K ⋙ B.obj F)
  let : Abelian A :=
    AlgebraicGeometry.SheafOfModules.instAbelianSheafOfModules
      (DCAG.SheafOfModules.Tensor.ringSheaf R)
  let : AB5OfSize.{w, w} A :=
    AlgebraicGeometry.SheafOfModules.instAB5SheafOfModules (DCAG.SheafOfModules.Tensor.ringSheaf R)
  let : AB5OfSize.{0, 0} A := AB5OfSize_shrink A
  have hE : (colimit (K ⋙ T)).Acyclic :=
    CochainComplex.KFlat.acyclic_colimit (K ⋙ T) (fun n ↦ by
      simpa [T, B, DCAG.SheafOfModules.Tensor.tensorComplex] using hK n F hF)
  let e : T.obj (colimit K) ≅ colimit (K ⋙ T) :=
    (preservesColimitIso T K).trans (HasColimit.isoOfNatIso (Iso.refl _))
  exact fun i ↦ (hE i).of_iso e.symm

end DCAG.SheafOfModules
