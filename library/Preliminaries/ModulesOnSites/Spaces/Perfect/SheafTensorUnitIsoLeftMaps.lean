/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SheafTensorUnitIsoLeftMaps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes

public import Preliminaries.MoreOnAlgebra.Spaces.Perfect.PerfectDirectImageChart
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ConeOfAMorphism
import Preliminaries.Tags.StacksAttribute

/-!
# Tensor maps against the left unit constraint of the sheaf tensor product

Compatibilities of the left unit constraint `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft`
of the sheaf tensor product with maps tensored in the left factor.

## Main results

* `DCAG.SheafOfModules.Tensor.sheafTensorUnitIsoLeft_unit`: at the structure sheaf `O` the left
  and right unit constraints agree.
* `DCAG.SheafOfModules.Tensor.sheafTensorMap_app_unit_comp_sheafTensorUnitIsoLeft`: for an
  endomorphism `e` of `O`, `(e ⊗ 1) ≫ λ_O = λ_O ≫ e`.
* `DCAG.SheafOfModules.Tensor.sheafTensorMap_app_comp_sheafTensorUnitIsoLeft_of_iso`: the same
  for an endomorphism of a module isomorphic to `O`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u v w

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

section LeftUnitor

/-- At the structure sheaf `O`, the left unit constraint `O ⊗ O ≅ O` of the sheaf tensor product
is the right unit constraint. -/
theorem sheafTensorUnitIsoLeft_unit :
    sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R)) =
      sheafTensorUnitIsoRight R (SheafOfModules.unit (ringSheaf R)) := by
  have h : (λ_ (SheafOfModules.unit (ringSheaf R)).val).hom =
      (ρ_ (SheafOfModules.unit (ringSheaf R)).val).hom :=
    MonoidalCategory.unitors_equal
  exact Iso.ext (congrArg (fun φ => (sheafification R).map φ ≫
    (sheafificationForgetAdjunction R).counit.app (SheafOfModules.unit (ringSheaf R))) h)

/-- **An endomorphism of the structure sheaf commutes with the left unit constraint at the
structure sheaf**, tensored in the left factor: `(e ⊗ 1) ≫ λ_O = λ_O ≫ e`. -/
theorem sheafTensorMap_app_unit_comp_sheafTensorUnitIsoLeft
    (e : SheafOfModules.unit (ringSheaf R) ⟶ SheafOfModules.unit (ringSheaf R)) :
    ((sheafTensor R).map e).app (SheafOfModules.unit (ringSheaf R)) ≫
        (sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R))).hom =
      (sheafTensorUnitIsoLeft R (SheafOfModules.unit (ringSheaf R))).hom ≫ e := by
  rw [sheafTensorUnitIsoLeft_unit]
  exact sheafTensorUnitIsoRight_naturality R e

/-- **An endomorphism of a copy of the structure sheaf commutes with multiplication**: for
`u : X ≅ O` and `f : X ⟶ X`, tensoring `f` in the left factor of `X ⊗ X ≅ O ⊗ X` and then
applying the left unit constraint is the unit constraint followed by `f`. -/
theorem sheafTensorMap_app_comp_sheafTensorUnitIsoLeft_of_iso
    {X : SheafOfModules.{w} (ringSheaf R)} (u : X ≅ SheafOfModules.unit (ringSheaf R))
    (f : X ⟶ X) :
    ((sheafTensor R).map f).app X ≫ ((sheafTensor R).map u.hom).app X ≫
        (sheafTensorUnitIsoLeft R X).hom =
      ((sheafTensor R).map u.hom).app X ≫ (sheafTensorUnitIsoLeft R X).hom ≫ f := by
  set e := u.inv ≫ f ≫ u.hom with he
  have heu : f ≫ u.hom = u.hom ≫ e := by simp [he]
  have h1 : ((sheafTensor R).map f).app X ≫ ((sheafTensor R).map u.hom).app X =
      ((sheafTensor R).map u.hom).app X ≫ ((sheafTensor R).map e).app X := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, heu]
  have hlu := sheafTensorUnitIsoLeft_naturality R u.hom
  have h2 : ((sheafTensor R).map e).app X ≫ (sheafTensorUnitIsoLeft R X).hom =
      (sheafTensorUnitIsoLeft R X).hom ≫ f := by
    rw [← cancel_mono u.hom, Category.assoc, Category.assoc, heu, ← hlu, ← Category.assoc,
      ← ((sheafTensor R).map e).naturality u.hom, Category.assoc,
      sheafTensorMap_app_unit_comp_sheafTensorUnitIsoLeft, ← Category.assoc, hlu, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, h2]

end LeftUnitor

end DCAG.SheafOfModules.Tensor

end
