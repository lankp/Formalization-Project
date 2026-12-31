/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionProduct/PullbackUnitSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import Preliminaries.SheavesOfModules.SectionRingGeometric.UnitScalar
public import Preliminaries.SheavesOnSpaces.PullbackTensor.StalkFormula
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic

/-!
# Pullback of global sections and morphisms from the monoidal unit

Let `j : Y' ⟶ Y` be a morphism of schemes and `M` a module on `Y`.

## Main definitions

* `DCAG.PullbackUnitSection.unitPullbackIso`: the isomorphism from the pullback of the monoidal unit
  to the monoidal unit.
* `DCAG.PullbackUnitSection.unitPullback`: its inverse, as a morphism.

## Main results

* `DCAG.PullbackUnitSection.pullbackSectionHom_app`: pullback of sections commutes with morphisms of
  modules.
* `DCAG.PullbackUnitSection.pullbackSectionHom_globalSection`: the pullback of the global section of
  `f : 𝟙_ Y.Modules ⟶ M` is the global section of `unitPullback j ≫ j^* f`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
-/

@[expose] public noncomputable section

open CategoryTheory Category MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.SectionProduct (globalSection)
open DCAG.SectionRingGeometric (unitComparison unitModule unitOne)

universe u

namespace DCAG.PullbackUnitSection

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable {Y Y' : Scheme.{u}} (j : Y' ⟶ Y)

/-- Pullback of sections commutes with morphisms of modules. -/
theorem pullbackSectionHom_app {M N : Y.Modules} (g : M ⟶ N) (U : Y.Opens) (V : Y'.Opens)
    (h : V ≤ j ⁻¹ᵁ U) (x : Γ(M, U)) :
    pullbackSectionHom j N U V h (g.app U x) =
      ((Scheme.Modules.pullback j).map g).app V (pullbackSectionHom j M U V h x) :=
  (Scheme.Modules.pullbackSection_naturality j g U V h x).symm

/-- The pullback of the structure sheaf is the structure sheaf. -/
@[ega "IV 8.5.1" "more general"]
def unitRingedIso :
    (Scheme.Modules.pullback j).obj (unitModule Y) ≅ unitModule Y' :=
  DCAG.PullbackAlgebra.pullbackUnitIso j.toLRSHom.toShHom

/-- The isomorphism `j^* (𝟙_ Y.Modules) ≅ 𝟙_ Y'.Modules`. -/
def unitPullbackIso : (Scheme.Modules.pullback j).obj (𝟙_ Y.Modules) ≅ 𝟙_ Y'.Modules :=
  (Scheme.Modules.pullback j).mapIso (unitComparison Y) ≪≫ unitRingedIso j ≪≫
    (unitComparison Y').symm

/-- The morphism `j^* (𝟙_ Y.Modules) ⟶ 𝟙_ Y'.Modules` of `unitPullbackIso`. -/
def unitPullbackHom :
    (Scheme.Modules.pullback j).obj (𝟙_ Y.Modules) ⟶ 𝟙_ Y'.Modules :=
  (unitPullbackIso j).hom

/-- The morphism `unitPullbackHom j` is an isomorphism. -/
instance isIso_unitPullbackHom : IsIso (unitPullbackHom j) :=
  ⟨(unitPullbackIso j).inv, (unitPullbackIso j).hom_inv_id, (unitPullbackIso j).inv_hom_id⟩

/-- The morphism `unitPullbackHom j` is the composite of the pullback of the isomorphism from the
monoidal unit to the structure sheaf, of `unitRingedIso j` and of the inverse isomorphism on
`Y'`. -/
theorem unitPullbackHom_eq :
    unitPullbackHom j =
      (Scheme.Modules.pullback j).map (unitComparison Y).hom ≫
        (unitRingedIso j).hom ≫ (unitComparison Y').inv :=
  rfl

/-- The morphism `𝟙_ Y'.Modules ⟶ j^* (𝟙_ Y.Modules)` inverse to `unitPullbackHom j`. -/
def unitPullback : 𝟙_ Y'.Modules ⟶ (Scheme.Modules.pullback j).obj (𝟙_ Y.Modules) :=
  (unitPullbackIso j).inv

/-- The composite of `unitPullback j` and `unitPullbackHom j` is the identity. -/
@[simp] theorem unitPullback_comp_unitPullbackHom :
    unitPullback j ≫ unitPullbackHom j = 𝟙 (𝟙_ Y'.Modules) :=
  (unitPullbackIso j).inv_hom_id

/-- The global section of a morphism `f` from the monoidal unit is the image under `f` of that of
the identity. -/
theorem globalSection_eq_app (M : Y.Modules) (f : 𝟙_ Y.Modules ⟶ M) :
    globalSection Y M f = f.app ⊤ (globalSection Y (𝟙_ Y.Modules) (𝟙 (𝟙_ Y.Modules))) :=
  rfl

/-- The global section of the identity of the monoidal unit corresponds to the section `1` of the
structure sheaf. -/
theorem globalSection_id (X : Scheme.{u}) :
    globalSection X (𝟙_ X.Modules) (𝟙 (𝟙_ X.Modules)) =
      (unitComparison X).inv.app ⊤ (unitOne X) := by
  change DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv X _ _ = _
  rw [DCAG.SectionRingGeometric.schemeGlobalSectionsAddEquiv_apply, Category.comp_id]

/-- The isomorphism from the monoidal unit to the structure sheaf sends the global section of the
identity to `1`. -/
theorem unitComparison_hom_app_globalSection :
    (unitComparison Y).hom.app ⊤ (globalSection Y (𝟙_ Y.Modules) (𝟙 (𝟙_ Y.Modules))) =
      unitOne Y :=
  (congrArg (fun z ↦ (unitComparison Y).hom.app ⊤ z) (globalSection_id Y)).trans
    (congrFun (congrArg (fun φ ↦ (ConcreteCategory.hom (Scheme.Modules.Hom.app φ ⊤) : _ → _))
      (unitComparison Y).inv_hom_id) (unitOne Y))

/-- The pullback of a global section is its image under the unit of the adjunction of pullback and
pushforward. -/
theorem pullbackSectionHom_top_eq (M : Y.Modules)
    (h : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ (⊤ : Y.Opens)) (x : Γ(M, ⊤)) :
    pullbackSectionHom j M ⊤ ⊤ h x =
      DCAG.RingedSpace.pullbackUnit j.toLRSHom.toShHom M (op ⊤) x := by
  exact congr($(((Scheme.Modules.pullback j).obj M).presheaf.map_id _) _)

/-- The isomorphism `unitRingedIso j` sends the pullback of `1` to `1`. -/
theorem unitRingedIso_hom_app_unitOne
    (h : (⊤ : Y'.Opens) ≤ j ⁻¹ᵁ (⊤ : Y.Opens)) :
    (unitRingedIso j).hom.app ⊤
        (pullbackSectionHom j (unitModule Y) ⊤ ⊤ h (unitOne Y)) = unitOne Y' := by
  refine Eq.trans (congrArg (fun z ↦ (unitRingedIso j).hom.app ⊤ z)
    (pullbackSectionHom_top_eq j (unitModule Y) h (unitOne Y))) ?_
  refine Eq.trans
    (DCAG.PullbackAlgebra.pullbackUnitIso_hom_pullbackUnit j.toLRSHom.toShHom (op ⊤) 1) ?_
  change DCAG.RingedSpace.sharp j.toLRSHom.toShHom (op ⊤) (1 : Γ(Y, ⊤)) = (1 : Γ(Y', ⊤))
  exact map_one _

/-- The global section of `unitPullback j` is the pullback of that of the identity. -/
theorem globalSection_unitPullback :
    globalSection Y' ((Scheme.Modules.pullback j).obj (𝟙_ Y.Modules)) (unitPullback j) =
      pullbackSectionHom j (𝟙_ Y.Modules) ⊤ ⊤ (by simp)
        (globalSection Y (𝟙_ Y.Modules) (𝟙 (𝟙_ Y.Modules))) := by
  have hinj : Function.Injective
      (ConcreteCategory.hom (Scheme.Modules.Hom.app (unitPullbackHom j) ⊤) : _ → _) :=
    (ConcreteCategory.bijective_of_isIso _).1
  refine hinj ?_
  change (unitPullbackHom j).app ⊤ _ = (unitPullbackHom j).app ⊤ _
  rw [← DCAG.SectionProduct.globalSection_comp _ _ (unitPullback j) (unitPullbackHom j),
    unitPullback_comp_unitPullbackHom, unitPullbackHom_eq]
  change globalSection Y' (𝟙_ Y'.Modules) (𝟙 (𝟙_ Y'.Modules)) =
    (unitComparison Y').inv.app ⊤
      ((unitRingedIso j).hom.app ⊤
        (((Scheme.Modules.pullback j).map (unitComparison Y).hom).app ⊤ _))
  rw [← pullbackSectionHom_app j (unitComparison Y).hom ⊤ ⊤ (by simp),
    unitComparison_hom_app_globalSection]
  exact (globalSection_id Y').trans
    (congrArg (fun z ↦ (unitComparison Y').inv.app ⊤ z)
      (unitRingedIso_hom_app_unitOne j _).symm)

/-- The pullback of the global section of a morphism `f` from the monoidal unit is the global
section of `unitPullback j ≫ j^* f`. -/
theorem pullbackSectionHom_globalSection (M : Y.Modules) (f : 𝟙_ Y.Modules ⟶ M) :
    pullbackSectionHom j M ⊤ ⊤ (by simp) (globalSection Y M f) =
      globalSection Y' ((Scheme.Modules.pullback j).obj M)
        (unitPullback j ≫ (Scheme.Modules.pullback j).map f) := by
  rw [DCAG.SectionProduct.globalSection_comp _ _ (unitPullback j)
      ((Scheme.Modules.pullback j).map f),
    globalSection_unitPullback j, globalSection_eq_app M f]
  exact pullbackSectionHom_app j f ⊤ ⊤ (by simp) _

end DCAG.PullbackUnitSection
