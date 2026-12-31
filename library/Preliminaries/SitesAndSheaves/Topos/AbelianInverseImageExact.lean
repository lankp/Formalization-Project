/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/AbelianInverseImageExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.CommGrp_
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Commutative group objects and morphisms of topoi

## Main definitions

* `DCAG.Topos.AbelianInverseImage.commGrpInverseImage`,
  `DCAG.Topos.AbelianInverseImage.commGrpPushforward`: the functors between the commutative group
  objects of two topoi that a morphism of topoi induces.
* `DCAG.Topos.AbelianInverseImage.commGrpAdjunction`: they are adjoint.

## References

* [Stacks Project, Tag 04JC](https://stacks.math.columbia.edu/tag/04JC)
-/

@[expose] public section

namespace DCAG.Topos.AbelianInverseImage

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory

universe v u v' u' w w'

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- The cartesian monoidal structure of sheaves of sets given by finite products. -/
noncomputable local instance : CartesianMonoidalCategory (Sheaf J (Type w)) :=
  .ofHasFiniteProducts

/-- The braiding of the cartesian monoidal structure of sheaves of sets. -/
noncomputable local instance : BraidedCategory (Sheaf J (Type w)) :=
  .ofCartesianMonoidalCategory

variable {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}

/-- The direct image of commutative group objects along a morphism of topoi. -/
noncomputable def commGrpPushforward
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    CommGrp (Sheaf J (Type w)) ⥤ CommGrp (Sheaf K (Type w')) := by
  letI : PreservesLimitsOfSize.{0, 0} f.pushforward := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits f.pushforward := inferInstance
  letI : f.pushforward.Braided := .ofChosenFiniteProducts _
  exact f.pushforward.mapCommGrp

/-- The inverse image of commutative group objects along a morphism of topoi. -/
noncomputable def commGrpInverseImage
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    CommGrp (Sheaf K (Type w')) ⥤ CommGrp (Sheaf J (Type w)) := by
  letI : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  letI : f.inverseImage.Braided := .ofChosenFiniteProducts _
  exact f.inverseImage.mapCommGrp

/-- The inverse image of commutative group objects is left adjoint to the direct image. -/
noncomputable def commGrpAdjunction
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w'))) :
    commGrpInverseImage J f ⊣ commGrpPushforward J f := by
  letI : PreservesLimitsOfSize.{0, 0} f.pushforward := f.adj.rightAdjoint_preservesLimits
  letI : PreservesFiniteLimits f.pushforward := inferInstance
  letI : PreservesFiniteLimits f.inverseImage := f.preservesFiniteLimits
  letI : f.pushforward.Braided := .ofChosenFiniteProducts _
  letI : f.inverseImage.Braided := .ofChosenFiniteProducts _
  exact f.adj.mapCommGrp

end DCAG.Topos.AbelianInverseImage
