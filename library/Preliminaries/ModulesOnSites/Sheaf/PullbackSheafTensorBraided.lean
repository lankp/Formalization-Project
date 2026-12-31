/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackSheafTensorBraided.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.ModulesOnSites.Sheaf.PullbackSheafTensorMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.MoreOnAlgebra.KFlat.Pullback
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pullback of modules is braided for the tensor product of sheaves

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace
open DCAG.RingedSpace

universe u

namespace DCAG.PullbackSheafTensor

attribute [local instance] monoidalSheafTensor

/-- The symmetric structure on sheaves of modules on a ringed space. -/
@[instance_reducible] local instance symmetricSheafTensor (Z : RingedSpace.{u, u}) :
    @SymmetricCategory (_root_.SheafOfModules.{u} (structureRingSheaf Z)) _
      (monoidalSheafTensor Z) :=
  _root_.SheafOfModules.symmetricCategorySheafTensor Z.sheaf

/-- The isomorphisms with the localized tensor product agree. -/
private theorem reseatIso_sheafTensorNatIso (Z : RingedSpace.{u, u})
    (A B : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    @reseatIso _ _ (_root_.SheafOfModules.monoidalCategory Z.sheaf) _
        (_root_.SheafOfModules.sheafTensorNatIso Z.sheaf) A B =
      DCAG.SheafOfModules.tensorObjIso Z.presheaf (structureSheafRing Z).property A B :=
  Iso.ext ((_root_.SheafOfModules.sheafTensorNatIso_hom_app_app Z.sheaf A B).trans
    (DCAG.SheafOfModules.tensorObjIso_hom_eq Z.presheaf (structureSheafRing Z).property A B).symm)

/-- The two monoidal structures on sheaves of modules have the same braiding. -/
theorem braiding_eq_strict (Z : RingedSpace.{u, u})
    (A B : _root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :
    (@BraidedCategory.braiding _ _ (_root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf)
        (_root_.SheafOfModules.symmetricCategorySheafTensor Z.sheaf).toBraidedCategory A B).hom =
      (@BraidedCategory.braiding _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory Z)
        (DCAG.PullbackTensorCoherence.braidedCategory Z) A B).hom := by
  rw [@CategoryTheory.MonoidalCategory.reseatSymmetric_braiding
    (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) _
    (_root_.SheafOfModules.monoidalCategory Z.sheaf) _ _
    (_root_.SheafOfModules.symmetricCategory Z.sheaf)
    (_root_.SheafOfModules.sheafTensorNatIso Z.sheaf) (_root_.SheafOfModules.unitIso Z.sheaf) A B,
    reseatIso_sheafTensorNatIso, reseatIso_sheafTensorNatIso]
  exact (congrArg Iso.hom
    (DCAG.SheafOfModules.Strict.braiding_eq Z.presheaf (structureSheafRing Z).property A B)).symm

/-- The two monoidal structures on sheaves of modules have the same braiding, as morphisms. -/
theorem braiding_hom_eq_strict (Z : RingedSpace.{u, u})
    (A B : _root_.SheafOfModules.{u} (structureRingSheaf Z)) :
    (β_ A B).hom =
      (@BraidedCategory.braiding _ _ (DCAG.PullbackGradedAlgebra.monoidalCategory Z)
        (DCAG.PullbackTensorCoherence.braidedCategory Z) A B).hom :=
  braiding_eq_strict Z A B

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism `f^*(A ⊗ B) ≅ f^* A ⊗ f^* B` respects the braidings. -/
theorem sheafTensorComparison_braiding
    (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    (pullbackFunctor f).map (β_ A B).hom ≫ sheafTensorComparison f B A =
      sheafTensorComparison f A B ≫
        (β_ ((pullbackFunctor f).obj A) ((pullbackFunctor f).obj B)).hom := by
  rw [braiding_hom_eq_strict, braiding_hom_eq_strict]
  exact DCAG.PullbackTensorCoherence.pullbackTensorComparison_braiding f A B

/-- The structure morphism of the monoidal functor `f^*` is the inverse of `sheafTensorComparison`.
-/
theorem monoidal_mu (A B : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    Functor.LaxMonoidal.μ (self := (monoidal f).toLaxMonoidal) (pullbackFunctor f) A B =
      inv (sheafTensorComparison f A B) :=
  rfl

/-- The functor `f^*` is braided. -/
@[instance_reducible]
noncomputable def laxBraided :
    letI := DCAG.PullbackSheafTensor.monoidal f
    (pullbackFunctor f).LaxBraided :=
  letI := DCAG.PullbackSheafTensor.monoidal f
  { toLaxMonoidal := (monoidal f).toLaxMonoidal
    braided := fun M N ↦ by
      rw [monoidal_mu, monoidal_mu, IsIso.eq_comp_inv, Category.assoc,
        sheafTensorComparison_braiding, IsIso.inv_hom_id_assoc] }

section Lift

/-- The monoidal structure on sheaves of modules, over `ringSheaf`. -/
@[instance_reducible] local instance monoidalTensorRingSheaf (Z : RingedSpace.{u, u}) :
    MonoidalCategory
      (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) :=
  _root_.SheafOfModules.monoidalCategorySheafTensor Z.sheaf

/-- The symmetry constraint at the same spelling; it is
`DCAG.Cohomology.DerivedPullbackTensor.symmetricModules`, the braiding the lift to complexes
uses. -/
@[instance_reducible] local instance symmetricTensorRingSheaf (Z : RingedSpace.{u, u}) :
    @SymmetricCategory
      (_root_.SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf)) _
      (monoidalTensorRingSheaf Z) :=
  _root_.SheafOfModules.symmetricCategorySheafTensor Z.sheaf

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

/-- The functor `f^*` is braided, over `ringSheaf`. -/
@[instance_reducible]
noncomputable def liftLaxBraided :
    letI : (DCAG.KFlat.modulePullback f).Monoidal := DCAG.PullbackSheafTensor.monoidal f
    (DCAG.KFlat.modulePullback f).LaxBraided :=
  DCAG.PullbackSheafTensor.laxBraided f

end Lift

end DCAG.PullbackSheafTensor
