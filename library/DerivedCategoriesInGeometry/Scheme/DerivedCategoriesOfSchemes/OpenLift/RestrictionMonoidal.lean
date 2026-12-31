/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/PerfectLift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.KoszulDerivedSystem
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.Monoidal.RigidLift
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedRestrictionMonoidal
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.ModulesOnSites.Localization.FlatRestriction
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType

/-!
# Restriction to an open as a monoidal functor

## Main definitions

* `DCAG.SheafOfModules.sliceRestrictionMonoidal`: the restriction of `D(𝒪_X)` to an open is a
  monoidal functor for the derived tensor products.
* `DCAG.DerivedQCoh.OpenLift.derivedRestrictionIsoDerivedRestrictModules`: the two constructions of
  the restriction to an open of `Spec A` on derived categories are isomorphic.

## Main results

* `CategoryTheory.Functor.map_comp_eq_map_of_natIso`,
  `CategoryTheory.Functor.map_comp_eq_map_of_comp_preimage_eq`: for `F ⋙ Φ ≅ R` with `Φ` fully
  faithful, equations `F(b) ≫ a = F(c)` correspond to equations `R(b) ≫ α = R(c)`.

## References

* [Stacks, Tag 08EH](https://stacks.math.columbia.edu/tag/08EH)
* [Stacks, Tag 08DD](https://stacks.math.columbia.edu/tag/08DD)
* [Stacks, Tag 0A6H](https://stacks.math.columbia.edu/tag/0A6H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TopologicalSpace
  Opposite AlgebraicGeometry
open DCAG.DerivedTensor.ExtensionByZero (restriction)

universe u

namespace DCAG.SheafOfModules

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X) (U : Opens X)

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The restriction of `D(𝒪_X)` to the opens contained in `U` as a monoidal functor for the derived
tensor products. -/
@[instance_reducible]
def sliceRestrictionMonoidal :
    letI := DCAG.DerivedTensor.ExtensionByZero.additive_restriction (ringedSite Rc) U
    letI := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteLimits_restriction (ringedSite Rc) U
    letI := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteColimits_restriction
      (ringedSite Rc) U
    letI := derivedMonoidalStructure Rc
    letI := DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal ((ringedSite Rc).O.over U)
    (𝟭 (DerivedCategory (StructureSheafModules Rc)) ⋙
      (restriction (ringedSite Rc) U).mapDerivedCategory).Monoidal :=
  letI := DCAG.DerivedTensor.ExtensionByZero.additive_restriction (ringedSite Rc) U
  letI := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteLimits_restriction (ringedSite Rc) U
  letI := DCAG.DerivedTensor.ExtensionByZero.preservesFiniteColimits_restriction
    (ringedSite Rc) U
  Functor.monoidalCompOf (derivedMonoidalStructure Rc)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal Rc)
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal ((ringedSite Rc).O.over U))
    (𝟭 _) (restriction (ringedSite Rc) U).mapDerivedCategory
    (@reseatMonoidal _ _ (DerivedMonoidal.derivedMonoidal Rc) _ _ (derivedTensorMonoidalIso Rc)
      (DerivedMonoidal.canonicalUnitIso Rc))
    (DCAG.Cohomology.DerivedRestriction.mapDerivedCategoryMonoidal (ringedSite Rc) U)

end DCAG.SheafOfModules

namespace CategoryTheory.Functor

variable {C D D' : Type*} [Category C] [Category D] [Category D']

/-- For an isomorphism `F ⋙ Φ ≅ R` the morphism `Φ(F(g))` is the conjugate of `R(g)`. -/
theorem map_map_eq_of_natIso (F : C ⥤ D) (Φ : D ⥤ D') (R : C ⥤ D') (ri : F ⋙ Φ ≅ R) {P Q : C}
    (g : P ⟶ Q) : Φ.map (F.map g) = ri.hom.app P ≫ R.map g ≫ ri.inv.app Q := by
  rw [← ri.hom.naturality_assoc g, Iso.hom_inv_id_app, Category.comp_id,
    Functor.comp_map]

/-- Let `F ⋙ Φ ≅ R` with `Φ` faithful. If `R(b)` followed by the conjugate of `Φ(a)` is `R(c)`, then
`F(b) ≫ a = F(c)`. -/
theorem map_comp_eq_map_of_natIso (F : C ⥤ D) (Φ : D ⥤ D') (hΦ : Φ.Faithful) (R : C ⥤ D')
    (ri : F ⋙ Φ ≅ R) {X Y Z : C} (b : X ⟶ Y) (a : F.obj Y ⟶ F.obj Z) (c : X ⟶ Z)
    (h : R.map b ≫ (ri.inv.app Y ≫ Φ.map a ≫ ri.hom.app Z) = R.map c) :
    F.map b ≫ a = F.map c := by
  apply Φ.map_injective
  rw [Φ.map_comp, map_map_eq_of_natIso F Φ R ri b, map_map_eq_of_natIso F Φ R ri c, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id]

/-- Let `F ⋙ Φ ≅ R` with `Φ` full. If `F(b)` followed by the preimage of the conjugate of `α` is
`F(c)`, then `R(b) ≫ α = R(c)`. -/
theorem map_comp_eq_map_of_comp_preimage_eq (F : C ⥤ D) (Φ : D ⥤ D') (hΦ : Φ.Full)
    (R : C ⥤ D') (ri : F ⋙ Φ ≅ R) {X Y Z : C} (b : X ⟶ Y) (α : R.obj Y ⟶ R.obj Z) (c : X ⟶ Z)
    (h : F.map b ≫ Φ.preimage (ri.hom.app Y ≫ α ≫ ri.inv.app Z) = F.map c) :
    R.map b ≫ α = R.map c := by
  have h' := congrArg Φ.map h
  rw [Φ.map_comp, Φ.map_preimage, map_map_eq_of_natIso F Φ R ri b,
    map_map_eq_of_natIso F Φ R ri c] at h'
  simpa only [Category.assoc, Iso.inv_hom_id_app, Functor.comp_obj, Category.comp_id,
    Iso.inv_hom_id_app_assoc] using congrArg (ri.inv.app X ≫ · ≫ ri.hom.app Z) h'

/-- Let `R ≅ R'`. If `R(β)` followed by the conjugate of `a` is `R(γ)`, then `R'(β) ≫ a = R'(γ)`. -/
theorem map_comp_eq_map_of_iso (R R' : C ⥤ D) (ψ : R ≅ R') {X Y Z : C} (β : X ⟶ Y)
    (a : R'.obj Y ⟶ R'.obj Z) (γ : X ⟶ Z)
    (h : R.map β ≫ ψ.hom.app Y ≫ a ≫ ψ.inv.app Z = R.map γ) : R'.map β ≫ a = R'.map γ := by
  have e : ∀ {P Q : C} (g : P ⟶ Q), R'.map g = ψ.inv.app P ≫ R.map g ≫ ψ.hom.app Q :=
    fun g ↦ by simp
  rw [e β, e γ, ← h]
  simp

/-- Let `F ⋙ Φ ≅ R` with `Φ` fully faithful. If `R(g)` is an isomorphism, then so is `F(g)`. -/
theorem isIso_map_of_natIso (F : C ⥤ D) (Φ : D ⥤ D') (hΦ : Φ.Full) (hΦ' : Φ.Faithful)
    (R : C ⥤ D') (ri : F ⋙ Φ ≅ R) {X Y : C} (g : X ⟶ Y) (h : IsIso (R.map g)) :
    IsIso (F.map g) := by
  have : IsIso (Φ.map (F.map g)) := (NatIso.isIso_map_iff ri g).mpr h
  exact (FullyFaithful.ofFullyFaithful Φ).isIso_of_isIso_map (F.map g)

end CategoryTheory.Functor

namespace DCAG.DerivedQCoh.OpenLift

open Koszul.DerivedSystem DCAG.SheafOfModules DCAG.Cohomology.OpenSubspace

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory
attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The two constructions of the restriction of `D(𝒪_{Spec A})` to an open,
`DCAG.Cohomology.OpenSubspace.derivedRestriction` and
`AlgebraicGeometry.RingedSpace.derivedRestrictModules`, are isomorphic. -/
def derivedRestrictionIsoDerivedRestrictModules {A : CommRingCat.{u}} (U : (Spec A).Opens) :
    derivedRestriction (Spec A).ringCatSheaf U ≅
      AlgebraicGeometry.RingedSpace.derivedRestrictModules (Spec A).toRingedSpace U :=
  Koszul.DerivedSystem.derivedRestrictionIsoMapDerivedCategory U ≪≫
    @DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _ _ _ _ _ _ _ _ _
      (ExtensionByZeroModules.jStar_additive U (Spec A).ringCatSheaf)
      (ExtensionByZeroModules.jStar_preservesFiniteLimits U (Spec A).ringCatSheaf)
      (ExtensionByZeroModules.jStar_preservesFiniteColimits U (Spec A).ringCatSheaf)
      (AlgebraicGeometry.RingedSpace.restrictModules_additive (Spec A).toRingedSpace U)
      (AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits
        (Spec A).toRingedSpace U)
      (AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits
        (Spec A).toRingedSpace U)
      (Iso.refl _)

end DCAG.DerivedQCoh.OpenLift
