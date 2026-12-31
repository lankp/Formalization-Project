/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/MonoidalSheafTensorBraiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.CohomologyOnSites.DerivedTensor.TensorSymmetry
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensor

/-!
# The braiding of the tensor product of sheaves of modules

## References

* [Stacks Project, Tag 06Y9](https://stacks.math.columbia.edu/tag/06Y9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal

universe v u

namespace CategoryTheory

namespace MonoidalCategory

/-- A lax braided functor takes the braiding of `P` and `Q` to that of `M ≅ F(P)` and `N ≅ F(Q)`. -/
theorem braiding_conj_of_laxBraided {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    (F : A ⥤ B) [F.LaxMonoidal] {M N : B} {P Q : A}
    (cM : F.obj P ≅ M) (cN : F.obj Q ≅ N)
    (h : μ F P Q ≫ F.map (β_ P Q).hom = (β_ (F.obj P) (F.obj Q)).hom ≫ μ F Q P) :
    (cM.inv ⊗ₘ cN.inv) ≫ μ F P Q ≫ F.map (β_ P Q).hom =
      (β_ M N).hom ≫ (cN.inv ⊗ₘ cM.inv) ≫ μ F Q P := by
  rw [h, BraidedCategory.braiding_naturality_assoc]

end MonoidalCategory

end CategoryTheory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  [HasWeakSheafify J AddCommGrpCat.{max u v}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{max u v}]

attribute [local instance] monoidalCategory
  symmetricCategory

/-- Sheafification of presheaves of modules is a braided monoidal functor. -/
@[instance_reducible]
def sheafifyModBraided : (PresheafOfModules.sheafification
    (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
    (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
    (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).Braided := by
  let : (J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)).IsMonoidal :=
    DCAG.SheafOfModules.isMonoidal_localIso (𝒪 := R.obj)
  exact (inferInstance : (Localization.Monoidal.toMonoidalCategory
    (L := PresheafOfModules.sheafification
      (R₀ := (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)
      (R := DCAG.SheafOfModules.Tensor.ringSheaf R)
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf R).obj))
    (W := J.W.inverseImage (PresheafOfModules.toPresheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf R).obj)) (Iso.refl _)).Braided)

end SheafOfModules
