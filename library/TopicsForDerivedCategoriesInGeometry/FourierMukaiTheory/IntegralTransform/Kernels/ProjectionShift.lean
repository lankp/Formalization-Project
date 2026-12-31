/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Preliminaries.Categories.Shift.DetectingCommShift
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackTensorCommShift
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalMonoidalStructure
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorComparisonOneVariable
public import Preliminaries.MoreOnAlgebra.MapHomologicalComplexMonoidal
public import Preliminaries.MoreOnAlgebra.TotalComplexTransportShift
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced

/-!
# The projection formula and the shift

For a morphism `f : X ⟶ Y` of algebraic spaces and `E` in `D(𝒪_X)`, the projection map
`A ⊗^𝐋 Rf_*E ⟶ Rf_*(Lf^*A ⊗^𝐋 E)` is a transformation between functors of `A` that commute with the
shifts. It is shown here that the map itself commutes with the shifts.

## Main definitions

* `DCAG.IntegralTransform.pullTensorFlipIso`: `Lf^*(A ⊗^𝐋 L) ≅ Lf^*A ⊗^𝐋 Lf^*L`, natural in
  `A`.
* `DCAG.IntegralTransform.projNatLeft`: the projection map, natural in `A`.

## Main results

* `DCAG.IntegralTransform.instCommShiftProjNatLeft`: it commutes with the shifts.

## References

* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped CategoryTheory.Prod

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y)

/-- `Lf^*(A ⊗^𝐋 L) ≅ Lf^*A ⊗^𝐋 Lf^*L`, natural in `A` ([Stacks, Tag 07A4]). -/
def pullTensorFlipIso (L : D B S hS Y) :
    (tensor Y).flip.obj L ⋙ pull f ≅ pull f ⋙ (tensor X).flip.obj ((pull f).obj L) :=
  Functor.flipObjIsoOfUncurryIso (smallEtaleDerivedPullbackTensorIso f) L

/-- The component at `A` of `pullTensorFlipIso` is that of `smallEtaleDerivedPullbackTensorIso` at
`(A, L)`. -/
theorem pullTensorFlipIso_hom_app (L A : D B S hS Y) :
    (pullTensorFlipIso f L).hom.app A = (smallEtaleDerivedPullbackTensorIso f).hom.app (A, L) :=
  rfl

/-- **`Lf^*(A ⊗^𝐋 L) ≅ Lf^*A ⊗^𝐋 Lf^*L` commutes with the shifts in `A`.** This is AxiomMath's
`DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorFlipObjIso_commShift` on the small
étale ringed topos. -/
instance instCommShiftPullTensorFlipIso (L : D B S hS Y) :
    NatTrans.CommShift (pullTensorFlipIso f L).hom ℤ :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackTensorFlipObjIso_commShift_of_eq
    (smallEtaleRingedToposHom B S hS f) (smallEtaleDerivedTensorProduct B S hS X)
    (smallEtaleDerivedTensorProduct B S hS Y) rfl rfl (smallEtaleDerivedPullbackTensorIso f) rfl L

/-- `- ⊗^𝐋 e` commutes with the shifts, for a morphism `e` in `D(𝒪_X)`. -/
instance instCommShiftTensorFlipMap {E E' : D B S hS X} (e : E ⟶ E') :
    NatTrans.CommShift ((tensor X).flip.map e) ℤ :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift₂.commShift_flip_map e

/-- **The projection map `A ⊗^𝐋 Rf_*E ⟶ Rf_*(Lf^*A ⊗^𝐋 E)`**, natural in `A` ([Stacks, Tag 08IN]):
the unit of `Lf^* ⊣ Rf_*`, followed by `Lf^*(A ⊗^𝐋 Rf_*E) ≅ Lf^*A ⊗^𝐋 Lf^*Rf_*E` and the counit.
It has the components of AxiomMath's
`AlgebraicGeometry.Space.smallEtaleProjectionFormulaSndNatTrans` (`projNatLeft_app`), written as a
composite of transformations that commute with the shifts. -/
def projNatLeft (E : D B S hS X) :
    (tensor Y).flip.obj ((push f).obj E) ⟶ pull f ⋙ (tensor X).flip.obj E ⋙ push f :=
  ((tensor Y).flip.obj ((push f).obj E)).rightUnitor.inv ≫
    Functor.whiskerLeft _ (pullPushAdj f).unit ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ((pullTensorFlipIso f ((push f).obj E)).hom ≫
        Functor.whiskerLeft (pull f) ((tensor X).flip.map ((pullPushAdj f).counit.app E)))
        (push f) ≫ (Functor.associator _ _ _).hom

/-- **The projection map commutes with the shifts.** -/
instance instCommShiftProjNatLeft (E : D B S hS X) : NatTrans.CommShift (projNatLeft f E) ℤ := by
  have := Mates.delta_adj f
  unfold projNatLeft
  infer_instance

/-- The projection map is AxiomMath's
`AlgebraicGeometry.Space.smallEtaleProjectionFormulaMapSnd`. -/
theorem projNatLeft_app (E : D B S hS X) (A : D B S hS Y) :
    (projNatLeft f E).app A = smallEtaleProjectionFormulaMapSnd f A E := by
  have h : ((tensor X).flip.map ((pullPushAdj f).counit.app E)).app ((pull f).obj A) =
      (Functor.uncurry.obj (tensor X)).map
        (𝟙 ((pull f).obj A) ×ₘ (pullPushAdj f).counit.app E) := by
    rw [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact (Category.id_comp _).symm
  have h' : smallEtaleProjectionFormulaMapSnd f A E = (pullPushAdj f).unit.app _ ≫
      (push f).map ((smallEtaleDerivedPullbackTensorIso f).hom.app (A, (push f).obj E) ≫
        (Functor.uncurry.obj (tensor X)).map
          (𝟙 ((pull f).obj A) ×ₘ (pullPushAdj f).counit.app E)) :=
    Adjunction.homEquiv_unit _ _ _ _
  simp only [projNatLeft, NatTrans.comp_app, Functor.rightUnitor_inv_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app]
  rw [h', ← h]
  exact (Category.id_comp _).trans
    (congr_arg _ ((Category.id_comp _).trans (Category.comp_id _)))

/-- **The projection formula** ([Stacks, Tag 08IN]): the projection map is invertible at objects of
`D_qc`, for `f` quasi-compact and quasi-separated. -/
theorem isIso_projNatLeft_app (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS X} (hE : Dqc X E) {A : D B S hS Y}
    (hA : Dqc Y A) : IsIso ((projNatLeft f E).app A) := by
  rw [projNatLeft_app]
  exact isIso_smallEtaleProjectionFormulaMapSnd B S hS f hqc hqs A hA E hE

end DCAG.IntegralTransform
