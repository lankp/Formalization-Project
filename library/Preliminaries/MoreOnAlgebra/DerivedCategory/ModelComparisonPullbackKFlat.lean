/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonPullbackKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonQuotient

/-!
# The derived pullback at the two models, on K-flat complexes

For a morphism of ringed spaces `f : X ⟶ Y`, `DCAG.DerivedModel.derivedPullbackModelIso`
compares `Lf^*` at the standard model and at the locally small model of Tag 079Q through the
comparison equivalence `G`. On the class of a complex at which the comparison `Lf^* ⟶ f^*` is
invertible, in particular on a K-flat complex `K` ([Stacks, Tag 06YJ]), its component is the
canonical composite through `Q(f^* K)`: `G(Lf^*_std (Q K)) ≅ G(Q (f^* K)) = Q (f^* K) ≅
Lf^*_ls (Q K)`.

## Main results

* `DCAG.DerivedModel.derivedPullbackModelIso_hom_app_Q_comp` — at `Q K` for every complex
  `K`: the component followed by the comparison `Lf^*(Q K) ⟶ Q(f^* K)` at the locally small model
  is the image of that comparison at the standard model.

The comparison `Lf^*(Q K) ⟶ Q(f^* K)` at a model is written out as the composite of
`DerivedCategory.quotientCompQhIso`, the comparison of the left derived functor at the class of
`K`, and `Functor.mapHomotopyCategoryFactors`; at the standard model it is
`DCAG.DerivedPullback.Composition.derivedPullbackComparisonOnComplex f K` by definition.
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u w₁ w₂

namespace DCAG.DerivedModel

/-- The generic shape of `derivedPullbackModelIso_hom_app_Q_comp`. -/
private lemma hom_app_Q_comp_aux {D E E₁ : Type*} [Category D] [Category E] [Category E₁]
    (G : E₁ ⥤ E) (L : D ⥤ E) {a₁ b₁ c₁ d₁ e₁ : E₁} (u₁ : a₁ ⟶ b₁) (x₁ : b₁ ⟶ c₁)
    (y₁ : c₁ ⟶ d₁) (z₁ : d₁ ⟶ e₁) {A B B' : D} (q : A ⟶ B) (s : B ⟶ B') (r : A ⟶ B')
    (hr : q ≫ s = r) (φA : G.obj a₁ ⟶ L.obj A) (φB : G.obj b₁ ⟶ L.obj B)
    (hnat : G.map u₁ ≫ φB = φA ≫ L.map q) {P P' : E} (c : L.obj B' ⟶ P) (t : G.obj c₁ ⟶ P)
    (h₁ : φB ≫ L.map s ≫ c = G.map x₁ ≫ t) (y : P ⟶ P') (t' : G.obj d₁ ⟶ P')
    (h₂ : t ≫ y = G.map y₁ ≫ t') (z : P' ⟶ G.obj e₁) (h₃ : t' ≫ z = G.map z₁) :
    φA ≫ L.map r ≫ c ≫ y ≫ z = G.map (u₁ ≫ x₁ ≫ y₁ ≫ z₁) := by
  rw [← hr, L.map_comp, Category.assoc, ← Category.assoc φA, ← hnat, Category.assoc,
    reassoc_of% h₁, reassoc_of% h₂, h₃]
  simp

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- **`derivedPullbackModelIso` at `Q K`, for every complex `K`.** The component, followed by the
comparison `Lf^*(Q K) ⟶ Q(f^* K)` at the locally small model, is the image under the comparison
equivalence of the comparison `Lf^*(Q K) ⟶ Q(f^* K)` at the standard model. Each comparison is
written out as `quotientCompQhIso`, the comparison of the left derived functor at the class of
`K`, and `mapHomotopyCategoryFactors`. -/
theorem derivedPullbackModelIso_hom_app_Q_comp
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (derivedPullbackModelIso f).hom.app
        ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K) ≫
      (@derivedPullback X Y f (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance).map
        ((@DerivedCategory.quotientCompQhIso _ _ _
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).inv.app K) ≫
      (@derivedPullbackComparison X Y f
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
      (@DerivedCategory.Qh _ _ _
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).map
        (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K) ≫
      (@DerivedCategory.quotientCompQhIso _ _ _
          (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).hom.app
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing
        X))).functor.map
      ((@derivedPullback X Y f (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
          inferInstance).map
          ((@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).inv.app K) ≫
        (@derivedPullbackComparison X Y f (HasDerivedCategory.standard _)
            (HasDerivedCategory.standard _) inferInstance).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
        (@DerivedCategory.Qh _ _ _ (HasDerivedCategory.standard _)).map
          (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K) ≫
        (@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).hom.app
          (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
  hom_app_Q_comp_aux
    (DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing X))).functor
    (@derivedPullback X Y f (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
      (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance)
    ((@derivedPullback X Y f (HasDerivedCategory.standard _) (HasDerivedCategory.standard _)
        inferInstance).map
      ((@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).inv.app K))
    ((@derivedPullbackComparison X Y f (HasDerivedCategory.standard _)
        (HasDerivedCategory.standard _) inferInstance).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    ((@DerivedCategory.Qh _ _ _ (HasDerivedCategory.standard _)).map
      (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K))
    ((@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).hom.app
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    ((DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing
        Y))).functor.map
      ((@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).inv.app K))
    ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing Y))).inv.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    ((@DerivedCategory.quotientCompQhIso _ _ _
      (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).inv.app K)
    (map_quotientCompQhIso_inv_app_comp_shrinkComparisonQhIso_inv_app _ K)
    ((derivedPullbackModelIso f).hom.app
      ((@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _)).obj K))
    ((derivedPullbackModelIso f).hom.app
      ((@DerivedCategory.Qh _ _ _ (HasDerivedCategory.standard _)).obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)))
    ((derivedPullbackModelIso f).hom.naturality
      ((@DerivedCategory.quotientCompQhIso _ _ _ (HasDerivedCategory.standard _)).inv.app K))
    ((@derivedPullbackComparison X Y f
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K))
    ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).inv.app
      (((modulePullback f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)))
    (derivedPullbackModelIso_hom_app_comp f _)
    ((@DerivedCategory.Qh _ _ _
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).map
      (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K))
    ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).inv.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)))
    ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).inv.naturality
      (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K)).symm
    ((@DerivedCategory.quotientCompQhIso _ _ _
        (DCAG.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).hom.app
      (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    (shrinkComparisonQhIso_inv_app_quotient_comp _ _)

end DCAG.DerivedModel

end
