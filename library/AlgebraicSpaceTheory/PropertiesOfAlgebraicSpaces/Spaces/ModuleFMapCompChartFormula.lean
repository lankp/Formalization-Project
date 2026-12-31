/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleFMapCompChartFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso

/-!
# Composites of linear maps of sections

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces. A linear map of sections along `g`
and one along `f` have a composite along `f ≫ g`, formed through the direct images. On a chart
diagram that factors through a chart of `Y` it is the composite of the components.

## Main definitions

* `AlgebraicGeometry.Space.ModuleFMap.compOfIso`: the composite, for an isomorphism of the composite
  of the direct images with the direct image along `f ≫ g`.
* `AlgebraicGeometry.Space.moduleFMapCompHom`: the corresponding morphism to the direct image.

## Main results

* `AlgebraicGeometry.Space.ModuleFMap.compOfIso_app`: the formula on charts.
* `AlgebraicGeometry.Space.toFMap_compOfIso`: the underlying map of sheaves of sets is the composite
  `FMap.comp`.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- Composites of equal morphisms are equal. -/
private theorem comp_congr {C : Type*} [Category C] {A A' A'' : C} {a a' : A ⟶ A'}
    {b b' : A' ⟶ A''} (ha : a = a') (hb : b = b') : a ≫ b = a' ≫ b' := by rw [ha, hb]

/-- A functor maps a composite to the composite. -/
private theorem map_comp' {C D : Type*} [Category C] [Category D] (Φ : C ⥤ D) {A A' A'' : C}
    (a : A ⟶ A') (b : A' ⟶ A'') : Φ.map (a ≫ b) = Φ.map a ≫ Φ.map b := Φ.map_comp a b

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The map of sheaves of sets of the morphism `G ⟶ f_* F` that corresponds to `ξ` is that of
`ξ`. -/
theorem moduleSheafFunctor_map_moduleFMapHom (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (ξ : ModuleFMap B S hS f F G) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        (moduleFMapHom B S hS f F G ξ) =
      moduleFMapSetHom B S hS f F G ξ :=
  (moduleFMapSetHom_modulePushforwardHomFMap B S hS f F G
      (moduleFMapHom B S hS f F G ξ)).symm.trans
    (congrArg (moduleFMapSetHom B S hS f F G)
      ((modulePushforwardHomEquiv B S hS f F G).apply_symm_apply ξ))

/-- The linear map of sections that corresponds to the identity of `f_* F` is the counit. -/
theorem modulePushforwardHomFMap_id (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) :
    modulePushforwardHomFMap B S hS f F ((modulePushforward B S hS f).obj F)
        (𝟙 ((modulePushforward B S hS f).obj F)) =
      modulePushforwardCounit B S hS f F :=
  ModuleFMap.ext B S hS (funext fun _ ↦ funext fun _ ↦ rfl)

/-- The morphism that corresponds to the counit is the identity of `f_* F`. -/
theorem moduleFMapHom_modulePushforwardCounit (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    moduleFMapHom B S hS f F ((modulePushforward B S hS f).obj F)
        (modulePushforwardCounit B S hS f F) =
      𝟙 ((modulePushforward B S hS f).obj F) :=
  (congrArg
      (moduleFMapHom B S hS f F ((modulePushforward B S hS f).obj F))
      (modulePushforwardHomFMap_id B S hS f F)).symm.trans
    ((modulePushforwardHomEquiv B S hS f F
      ((modulePushforward B S hS f).obj F)).symm_apply_apply _)

section Comp

variable (f : X ⟶ Y) (g : Y ⟶ Z) (F : Modules.{u, u} B S hS X.1 X.2)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (H : Modules.{u, u} B S hS Z.1 Z.2)
    (ξ : ModuleFMap B S hS g G H) (η : ModuleFMap B S hS f F G)
    (ι : modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅
      modulePushforward B S hS (f ≫ g))

/-- The morphism `H ⟶ (f ≫ g)_* F` that linear maps of sections `ξ` along `g` and `η` along `f`
give. -/
def moduleFMapCompHom : H ⟶ (modulePushforward B S hS (f ≫ g)).obj F :=
  moduleFMapHom B S hS g G H ξ ≫
    ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η) ≫ ι.hom.app F)

/-- The composite of linear maps of sections `ξ` along `g` and `η` along `f`, for an isomorphism `ι`
of the composite of the direct images with the direct image along `f ≫ g`. -/
def ModuleFMap.compOfIso : ModuleFMap B S hS (f ≫ g) F H :=
  modulePushforwardHomFMap B S hS (f ≫ g) F H
    (moduleFMapCompHom B S hS f g F G H ξ η ι)

/-- The definition of `moduleFMapCompHom`. -/
theorem moduleFMapCompHom_eq : moduleFMapCompHom B S hS f g F G H ξ η ι =
    moduleFMapHom B S hS g G H ξ ≫
      ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η) ≫ ι.hom.app F) := rfl

/-- The map of sheaves of sets of the composite is that of `moduleFMapCompHom`. -/
private theorem moduleFMapSetHom_compOfIso_eq :
    moduleFMapSetHom B S hS (f ≫ g) F H (ModuleFMap.compOfIso B S hS f g F G H ξ η ι) =
      (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        (moduleFMapHom B S hS g G H ξ ≫
          ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η) ≫ ι.hom.app F)) :=
  (moduleFMapSetHom_modulePushforwardHomFMap B S hS (f ≫ g) F H
      (moduleFMapCompHom B S hS f g F G H ξ η ι)).trans
    (congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
      (moduleFMapCompHom_eq B S hS f g F G H ξ η ι))

/-- The map of sheaves of sets of the direct image of the morphism of `η` is the direct image of
that of `η`. -/
private theorem moduleSheafFunctor_map_middle :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η)) =
      (smallEtaleDirectImage B S hS g).map (moduleFMapSetHom B S hS f F G η) :=
  (moduleSheafFunctor_map_modulePushforward_map B S hS g
      (moduleFMapHom B S hS f F G η)).trans
    (congrArg (smallEtaleDirectImage B S hS g).map
      (moduleSheafFunctor_map_moduleFMapHom B S hS f F G η))

/-- The map of sheaves of sets of the composite is the composite of those of `ξ` and `η`. -/
theorem moduleFMapSetHom_compOfIso
    (hι : (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map (ι.hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :
    moduleFMapSetHom B S hS (f ≫ g) F H (ModuleFMap.compOfIso B S hS f g F G H ξ η ι) =
      moduleFMapSetHom B S hS g G H ξ ≫
        (smallEtaleDirectImage B S hS g).map (moduleFMapSetHom B S hS f F G η) ≫
        (smallToposMorphismTypeUComp B S hS f g).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) :=
  (moduleFMapSetHom_compOfIso_eq B S hS f g F G H ξ η ι).trans
    ((map_comp' (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z))
        (moduleFMapHom B S hS g G H ξ)
        ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η) ≫
          ι.hom.app F)).trans
      (comp_congr (moduleSheafFunctor_map_moduleFMapHom B S hS g G H ξ)
        ((map_comp' (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z))
            ((modulePushforward B S hS g).map (moduleFMapHom B S hS f F G η))
            (ι.hom.app F)).trans
          (comp_congr (moduleSheafFunctor_map_middle B S hS f g F G η) hι))))

/-- The map along `f ≫ g` of sheaves of sets under the composite is the composite `FMap.comp`. -/
theorem toFMap_compOfIso
    (hι : (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map (ι.hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F)) :
    ModuleFMap.toFMap B S hS (ModuleFMap.compOfIso B S hS f g F G H ξ η ι) =
      FMap.comp B S hS f g (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
        (moduleSetSheaf B S hS Z H) (ModuleFMap.toFMap B S hS ξ)
        (ModuleFMap.toFMap B S hS η) :=
  FMap.comp_unique B S hS f g (moduleSetSheaf B S hS X F) (moduleSetSheaf B S hS Y G)
    (moduleSetSheaf B S hS Z H) (ModuleFMap.toFMap B S hS ξ) (ModuleFMap.toFMap B S hS η)
    (ModuleFMap.toFMap B S hS (ModuleFMap.compOfIso B S hS f g F G H ξ η ι))
    (moduleFMapSetHom_compOfIso B S hS f g F G H ξ η ι hι)

end Comp

section Factor

variable (f : X ⟶ Y) (g : Y ⟶ Z)
    {U : SmallEtale B S hS X.1} {V : SmallEtale B S hS Y.1} {W : SmallEtale B S hS Z.1}
    (a : (SmallEtale.toOver B S hS X.1).obj U ⟶ (SmallEtale.toOver B S hS Y.1).obj V)
    (b : (SmallEtale.toOver B S hS Y.1).obj V ⟶ (SmallEtale.toOver B S hS Z.1).obj W)
    (ha : U.1.hom ≫ f.hom = yoneda.map a ≫ V.1.hom)
    (hb : V.1.hom ≫ g.hom = yoneda.map b ≫ W.1.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (H : Modules.{u, u} B S hS Z.1 Z.2)
    (ξ : ModuleFMap B S hS g G H) (η : ModuleFMap B S hS f F G)
    (ι : modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅
      modulePushforward B S hS (f ≫ g))

/-- On a chart diagram over `f ≫ g` that factors through an étale chart of `Y`, the composite is the
component of `ξ` followed by that of `η`. -/
theorem ModuleFMap.compOfIso_app
    (hι : (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map (ι.hom.app F) =
      (smallToposMorphismTypeUComp B S hS f g).hom.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F))
    (s : H.val.obj (op W)) :
    (ModuleFMap.compOfIso B S hS f g F G H ξ η ι).app
        (ChartDiagram.comp B S hS f g a b ha hb) s =
      η.app ⟨U, V, a, ha⟩ (ξ.app ⟨V, W, b, hb⟩ s) :=
  (congrFun (congrFun (congrArg FMap.app
      (toFMap_compOfIso B S hS f g F G H ξ η ι hι))
    (ChartDiagram.comp B S hS f g a b ha hb)) s).trans
    (FMap.comp_app B S hS f g a b ha hb (moduleSetSheaf B S hS X F)
      (moduleSetSheaf B S hS Y G) (moduleSetSheaf B S hS Z H)
      (ModuleFMap.toFMap B S hS ξ) (ModuleFMap.toFMap B S hS η) s)

end Factor

end AlgebraicGeometry.Space
