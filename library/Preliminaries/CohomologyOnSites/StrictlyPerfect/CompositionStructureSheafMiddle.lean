/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/CompositionStructureSheafMiddle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings; proofs.
-/
module

public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.CompositionFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DiagonalUnitality
public import Preliminaries.CohomologyOnSites.InternalHom.TensorHomInterchangeStrictlyPerfect
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The composition through the structure sheaf

Let `(C, O)` be a ringed site and `E`, `I` complexes of `O`-modules. The composition
`SheafHom(O, I) ⊗ SheafHom(E, O) ⟶ SheafHom(E, I)` is the interchange morphism
`I ⊗ SheafHom(E, O) ⟶ SheafHom(E, I ⊗ O)` up to isomorphisms. So it is a quasi-isomorphism if `E` is
bounded with terms that are direct summands of finite free modules.

## Main results

* `AlgebraicGeometry.RingedSite.compositionMap_structureSheafMiddle_comp_homMap`
* `AlgebraicGeometry.RingedSite.compositionMap_structureSheafMiddle_quasiIso_of_isFiniteFreeSummand`

## References

* [Stacks Project, Tag 0A91](https://stacks.math.columbia.edu/tag/0A91)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing presheafOfModulesMonoidalCategory
  curriedTensorPreservesZeroMorphisms curriedTensorObjPreservesZeroMorphisms
  curriedTensorAdditive curriedTensorObjAdditive hasFiniteBiproducts_sheafOfModules

variable (X : RingedSite.{u, u, u})
  (E I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The evaluation `SheafHom(O, I) ⟶ I` followed by the diagonal `I ⟶ SheafHom(O, I ⊗ O)` is induced
by `I ⟶ I ⊗ O`. -/
theorem structureSheafHomEvaluation_comp_diagonalMap :
    structureSheafHomEvaluation X I ≫ diagonalMap X I (structureSheafComplex X) =
      homMap X (𝟙 (structureSheafComplex X)) (diagonalTensorUnit X (A := I)) := by
  exact (cancel_mono (structureSheafHomEvaluation X
    (tensorTotal X I (structureSheafComplex X)))).1 ((Category.assoc _ _ _).trans
      (structureSheafHomEvaluation_naturality X _).symm)

/-- The composition `SheafHom(O, I) ⊗ SheafHom(E, O) ⟶ SheafHom(E, I)` is the interchange
`I ⊗ SheafHom(E, O) ⟶ SheafHom(E, I ⊗ O)` up to the isomorphisms `SheafHom(O, I) ≅ I` and
`I ≅ I ⊗ O`. -/
theorem compositionMap_structureSheafMiddle_comp_homMap :
    tensorTotalMap X (structureSheafHomEvaluation X I)
          (𝟙 (sheafHomComplex X E (structureSheafComplex X)).obj) ≫
        tensorHomInterchange X I (structureSheafComplex X) E =
      compositionMap X E (structureSheafComplex X) I ≫
        homMap X (𝟙 E) (diagonalTensorUnit X (A := I)) := by
  rw [← compositionMap_natural_target X E (structureSheafComplex X)
      (diagonalTensorUnit X (A := I)),
    tensorHomInterchange, ← Category.assoc, tensorTotalMap_comp, Category.comp_id,
    structureSheafHomEvaluation_comp_diagonalMap]

/-- Let `E` be a bounded complex whose terms are direct summands of finite free modules. Then the
composition `SheafHom(O, I) ⊗ SheafHom(E, O) ⟶ SheafHom(E, I)` is a quasi-isomorphism. -/
theorem compositionMap_structureSheafMiddle_quasiIso_of_isFiniteFreeSummand
    [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hbdd : {i : ℤ | ¬ IsZero (E.X i)}.Finite)
    (hterm : ∀ i, IsFiniteFreeSummand X (E.X i)) :
    QuasiIso (compositionMap X E (structureSheafComplex X) I) := by
  have hdu : IsIso (homMap X (𝟙 E) (diagonalTensorUnit X (A := I))) :=
    ⟨homMap X (𝟙 E) (inv (diagonalTensorUnit X (A := I))), by
      rw [homMap_comp, Category.comp_id, IsIso.hom_inv_id, homMap_id], by
      rw [homMap_comp, Category.comp_id, IsIso.inv_hom_id, homMap_id]⟩
  have hsrc : IsIso (tensorTotalMap X (structureSheafHomEvaluation X I)
      (𝟙 (sheafHomComplex X E (structureSheafComplex X)).obj)) :=
    isIso_tensorTotalMap X _ _
  have hint : QuasiIso (tensorHomInterchange X I (structureSheafComplex X) E) :=
    tensorHomInterchange_quasiIso_of_isFiniteFreeSummand X I (structureSheafComplex X) E hbdd
      hterm
  have hcomp : QuasiIso (compositionMap X E (structureSheafComplex X) I ≫
      homMap X (𝟙 E) (diagonalTensorUnit X (A := I))) := by
    rw [← compositionMap_structureSheafMiddle_comp_homMap]
    infer_instance
  exact quasiIso_of_comp_right _ (homMap X (𝟙 E) (diagonalTensorUnit X (A := I)))

end AlgebraicGeometry.RingedSite

end
