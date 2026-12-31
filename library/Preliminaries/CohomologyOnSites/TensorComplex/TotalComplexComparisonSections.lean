/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/TotalComplexComparisonSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalMorphism
public import Preliminaries.CohomologyOnSites.TensorComplex.LocalSections
public import Preliminaries.CohomologyOnSites.TensorComplex.TotalComplexComparison

/-!
# The isomorphism between the two total tensor products on sections `a ⊗ b`

Let `(C, O)` be a ringed site and let `A`, `B` be complexes of `O`-modules. The isomorphism
`AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex` between the two constructions of the
total tensor product of `A` and `B` sends `a ⊗ b` to `a ⊗ b`.

## Main results

* `AlgebraicGeometry.RingedSite.tensorTotalIsoTensorComplex_inv_tensorComplexSection`: the statement
  for the inverse of the isomorphism.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The isomorphism `sheafification_def` between the two sheafifications of a presheaf of modules is
compatible with their units. -/
private lemma unit_comp_map_eqToIso_sheafification_def_hom_app
    (M : PresheafOfModules.{u} (ringSheaf X.O).obj) :
    (sheafificationAdjunction X.O).unit.app M ≫
        (SheafOfModules.forget (ringSheaf X.O) ⋙ PresheafOfModules.restrictScalars (𝟙 _)).map
          ((eqToIso (sheafification_def X.O)).hom.app M) =
      (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf X.O).obj)).unit.app M := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationAdjunction, Adjunction.ofNatIsoLeft,
    NatTrans.comp_app, Category.assoc, Functor.whiskerRight_app, ← Functor.map_comp,
    ← NatTrans.comp_app, eqToIso.hom, eqToIso.hom, eqToHom_trans, eqToHom_refl, NatTrans.id_app,
    CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- The isomorphism `sheafification_def` sends the image of a section `x` in the one sheafification
to its image in the other. -/
private lemma eqToIso_sheafification_def_hom_app_unit_apply
    (M : PresheafOfModules.{u} (ringSheaf X.O).obj) (U : X.Cᵒᵖ) (x : M.obj U) :
    ((eqToIso (sheafification_def X.O)).hom.app M).val.app U
        (((sheafificationAdjunction X.O).unit.app M).app U x) =
      ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf X.O).obj)).unit.app M).app U x :=
  PresheafOfModules.hom_congr_apply (unit_comp_map_eqToIso_sheafification_def_hom_app X M) U x

variable [(sheafTensor.{u, u, u} X.O).Additive] [∀ M, ((sheafTensor.{u, u, u} X.O).obj M).Additive]
  [∀ (K L : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K L (sheafTensor X.O) (ComplexShape.up ℤ)]
  (A B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The inverse of `tensorTotalIsoTensorComplex` sends the section `a ⊗ b` to `a ⊗ b`. -/
lemma tensorTotalIsoTensorComplex_inv_tensorComplexSection
    (W : X.C) (t r c : ℤ) (h : t + r = c)
    (a : (A.X t).val.obj (op W)) (b : (B.X r).val.obj (op W)) :
    ((tensorTotalIsoTensorComplex X A B).inv.f c).val.app (op W)
        (tensorComplexSection X t r c h a b) =
      tensorTotalSectionAt X A B W t r c h a b := by
  have e := HomologicalComplex₂.TotalMap.ι_totalMapf
    (DCAG.SheafOfModules.Tensor.sheafification X.O) (presheafTensorBicomplex X A B) c t r
    (show ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (t, r) = c
      by simpa using h)
  exact (congrArg (fun z ↦ ((eqToIso (sheafification_def X.O)).hom.app _).val.app (op W)
      (z.val.app (op W) (((sheafificationAdjunction X.O).unit.app _).app (op W)
        (a ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] b)))) e).trans <|
    (congrArg _ (unit_naturality_apply _ (op W) _)).trans
      (eqToIso_sheafification_def_hom_app_unit_apply X _ (op W) _)

end AlgebraicGeometry.RingedSite

end
