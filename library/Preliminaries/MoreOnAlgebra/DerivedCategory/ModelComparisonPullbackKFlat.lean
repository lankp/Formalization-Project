/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/ModelComparisonPullbackKFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonBaseChange
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonQuotient

/-!
# The derived pullback in the two models, on the class of a complex

Let `f : X ⟶ Y` be a morphism of ringed spaces.  The isomorphism `derivedPullbackModelIso` compares
$Lf^*$ in the standard model of the derived category with $Lf^*$ in the locally small one.  On the
class of a complex `K` it is compatible with the maps $Lf^*(QK) ⟶ Q(f^*K)$ of the two models; these
are isomorphisms if `K` is K-flat.

## Main results

* `DCAG.DerivedModel.derivedPullbackModelIso_hom_app_Q_comp`: the compatibility.

## References

* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 079Q](https://stacks.math.columbia.edu/tag/079Q)
-/

@[expose] public noncomputable section

open CategoryTheory
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u w₁ w₂

namespace DCAG.DerivedModel

/-- The derived category with morphisms in the universe `u`. -/
local notation "small" => DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian _

/-- The standard derived category. -/
local notation "std" => HasDerivedCategory.standard _

/-- Three commutative squares and a naturality square paste to the square of the composites. -/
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

/-- For every complex `K` the isomorphism `derivedPullbackModelIso` at `Q K`, followed by the map
$Lf^*(QK) ⟶ Q(f^*K)$ of the locally small model, is the image of this map of the standard model
under the equivalence of the two models. The map is written as the composite of `quotientCompQhIso`,
the map of the left derived functor at the class of `K`, and `mapHomotopyCategoryFactors`. -/
theorem derivedPullbackModelIso_hom_app_Q_comp
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ) :
    (derivedPullbackModelIso f).hom.app
        ((@DerivedCategory.Q _ _ _ std).obj K) ≫
      (@derivedPullback X Y f small small inferInstance).map
        ((@DerivedCategory.quotientCompQhIso _ _ _ small).inv.app K) ≫
      (@derivedPullbackComparison X Y f small small inferInstance).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
      (@DerivedCategory.Qh _ _ _ small).map
        (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K) ≫
      (@DerivedCategory.quotientCompQhIso _ _ _ small).hom.app
        (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    (DCAG.Injectives.grothendieckModelEquiv (SheafOfModules.{u} (structureSheafRing
        X))).functor.map
      ((@derivedPullback X Y f std std inferInstance).map
          ((@DerivedCategory.quotientCompQhIso _ _ _ std).inv.app K) ≫
        (@derivedPullbackComparison X Y f std std inferInstance).app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
        (@DerivedCategory.Qh _ _ _ std).map
          (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K) ≫
        (@DerivedCategory.quotientCompQhIso _ _ _ std).hom.app
          (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) := by
  have hr := map_quotientCompQhIso_inv_app_comp_shrinkComparisonQhIso_inv_app
    (SheafOfModules.{u} (structureSheafRing Y)) K
  have n := (derivedPullbackModelIso f).hom.naturality
    ((@DerivedCategory.quotientCompQhIso _ _ _ std).inv.app K)
  have h₁ := derivedPullbackModelIso_hom_app_comp f
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)
  have h₂ := ((shrinkComparisonQhIso (SheafOfModules.{u} (structureSheafRing X))).inv.naturality
    (((modulePullback f).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app K)).symm
  have h₃ := shrinkComparisonQhIso_inv_app_quotient_comp
    (SheafOfModules.{u} (structureSheafRing X))
    (((modulePullback f).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  simp only [Functor.comp_obj, Functor.comp_map] at n h₂
  exact hom_app_Q_comp_aux _ _ _ _ _ _ _ _ _ hr _ _ n _ _ h₁ _ _ h₂ _ h₃

end DCAG.DerivedModel
