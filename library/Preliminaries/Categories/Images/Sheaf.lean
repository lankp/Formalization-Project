/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Images/Sheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.Topology.Sheaves.Limits
public import Preliminaries.Categories.Images.Reflective
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubalgebraJoin.UnderImages

/-!
# Images in a category of sheaves

A category of sheaves with sheafification has images if the category of presheaves has: the image of
a morphism is the sheafification of the image presheaf. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace DCAG.SheafImages

section Site

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  (A : Type u₂) [Category.{v₂} A]

/-- A category of sheaves has images if the category of presheaves has and sheafification exists. -/
instance hasImages [HasSheafify J A] [HasImages (Cᵒᵖ ⥤ A)] : HasImages (Sheaf J A) :=
  ReflectiveImages.hasImages_of_reflective (sheafificationAdjunction J A)

end Site

section Space

variable (A : Type u₂) [Category.{v₂} A] (X : TopCat.{u₁})

/-- `hasImages` for `TopCat.Sheaf`. -/
instance hasImagesTopCatSheaf [HasSheafify (Opens.grothendieckTopology X) A]
    [HasImages ((TopologicalSpace.Opens X)ᵒᵖ ⥤ A)] : HasImages (TopCat.Sheaf A X) :=
  show HasImages (Sheaf (Opens.grothendieckTopology X) A) from inferInstance

/-- Colimits of sheaves on a topological space, for `TopCat.Sheaf`. -/
instance hasColimitsOfShapeTopCatSheaf (K : Type*) [Category K]
    [HasColimitsOfShape K (Sheaf (Opens.grothendieckTopology X) A)] :
    HasColimitsOfShape K (TopCat.Sheaf A X) :=
  show HasColimitsOfShape K (Sheaf (Opens.grothendieckTopology X) A) from inferInstance

end Space

end DCAG.SheafImages
