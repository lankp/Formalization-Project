/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardCompIsoSheafTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart

/-!
# The direct image of modules along a composite, on sheaves of sets

Let $f : X → Y$ and $g : Y → Z$ be morphisms of algebraic spaces. The isomorphism $g_*(f_*F) ≅ (g ∘
f)_*F$ of $𝒪_Z$-modules is, on the underlying sheaves of sets, the isomorphism $g_*(f_*F) ≅ (g ∘
f)_*F$ of direct images of sheaves of sets.

## Main results

* `AlgebraicGeometry.Space.modulePushforwardCompIso_hom_app_val_app`: the two isomorphisms agree on
  sections.
* `AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardCompIso_hom_app`: they agree as
  morphisms of sheaves of sets.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-! ### On sections -/

/-- The isomorphisms $g_*(f_*F) ≅ (g ∘ f)_*F$ of modules and of sheaves of sets agree on sections.
-/
theorem modulePushforwardCompIso_hom_app_val_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) (W : (SmallEtale B S hS Z.1)ᵒᵖ)
    (z : ((modulePushforward B S hS g).obj ((modulePushforward B S hS f).obj F)).val.obj W) :
    ((modulePushforwardCompIso B S hS f g).hom.app F).val.app W z =
      ((smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)).hom.app W z :=
  (congrArg (fun m : (modulePushforward B S hS g).obj ((modulePushforward B S hS f).obj F) ⟶
      (modulePushforward B S hS (f ≫ g)).obj F ↦ m.val.app W z)
    (modulePushforwardCompIso_hom_app_eq B S hS f g F)).trans
    (Sheaf.hom_congr_app_apply (moduleSheafFunctor_map_compIsoCongr_hom_app B S hS f g F) W z)

/-! ### On sheaves of sets -/

/-- The isomorphism $g_*(f_*F) → (g ∘ f)_*F$ of $𝒪_Z$-modules is the isomorphism of direct images on
sheaves of sets. -/
theorem moduleSheafFunctor_map_modulePushforwardCompIso_hom_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((modulePushforwardCompIso B S hS f g).hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  Sheaf.hom_ext_sections fun W z ↦
    modulePushforwardCompIso_hom_app_val_app B S hS f g F W z

/-- The isomorphisms $g_*(f_*F) ≅ (g ∘ f)_*F$ of modules and of sheaves of sets are equal as
isomorphisms of sheaves of sets. -/
theorem moduleSheafFunctor_mapIso_modulePushforwardCompIso_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).mapIso
        ((modulePushforwardCompIso B S hS f g).app F) =
      (smallToposMorphismTypeUComp B S hS f g).app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  Iso.ext (moduleSheafFunctor_map_modulePushforwardCompIso_hom_app B S hS f g F)

/-- The inverse $(g ∘ f)_*F → g_*(f_*F)$ of $𝒪_Z$-modules is, on sheaves of sets, the inverse for
direct images of sheaves of sets. -/
theorem moduleSheafFunctor_map_modulePushforwardCompIso_inv_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((modulePushforwardCompIso B S hS f g).inv.app F) =
      (smallToposMorphismTypeUComp B S hS f g).inv.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  congrArg Iso.inv (moduleSheafFunctor_mapIso_modulePushforwardCompIso_app B S hS f g F)

end AlgebraicGeometry.Space

end
