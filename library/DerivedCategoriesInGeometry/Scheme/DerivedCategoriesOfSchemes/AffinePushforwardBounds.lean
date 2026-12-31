/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QuasiCoherent/Coherator/AffinePushforwardBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Abelian.RightDerivedPostcompose
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedExtOnAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.Duality.AffineVanishing.UpperBounds
public import Preliminaries.ModulesOnSites.ExtensionByZeroUnitSections
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# Bounds for the derived direct image along an affine morphism

Let `f : X ⟶ Y` be an affine morphism of schemes and `E` an object of `D(𝒪_X)` with quasi-coherent
cohomology in degrees `≤ b`. Then `Rf_* E` has cohomology in degrees `≤ b`; this is
[Stacks, Tag 08D5], part (2), with `N = 1`. It follows from the vanishing of the cohomology of
quasi-coherent modules on the affine opens `f⁻¹(V)`.

## Main results

* `AlgebraicGeometry.isZero_rightDerivedPlus_preimageSections_of_isAffineOpen`: the higher derived
  functors of `Γ(f⁻¹(V), -)` vanish on quasi-coherent modules if `f⁻¹(V)` is affine.
* `AlgebraicGeometry.isLE_derivedPreimageSections_obj`: `RΓ(f⁻¹(V), E)` lives in degrees `≤ b` if
  `f⁻¹(V)` is affine.
* `AlgebraicGeometry.isLE_derivedPushforward_obj_of_isAffineHom`: `Rf_* E` lives in degrees `≤ b`.
* `AlgebraicGeometry.isIso_homologyFunctor_map_derivedPushforward_truncGEπ`:
  `H^i(Rf_* E) ≅ H^i(Rf_*(τ_{≥ b} E))` for `i ≥ b`.

## References

* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 08D5](https://stacks.math.columbia.edu/tag/08D5)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open TopologicalSpace AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPushforward derivedPushforwardUnit)
open DCAG.Cohomology.DerivedSectionsLeray
  (derivedPreimageSections derivedPreimageSectionsUnit preimageSections)

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance]
  DCAG.Cohomology.UnboundedHigherDirectImage.isGrothendieckAbelian_moduleSheaves

variable {X Y : Scheme.{u}}

/-- Restriction of scalars along a map of rings, not necessarily commutative, preserves countable
products. -/
instance preservesLimitsOfShape_discrete_nat_restrictScalars {R S : Type u} [Ring R]
    [Ring S] (φ : R →+* S) :
    PreservesLimitsOfShape (Discrete ℕ) (ModuleCat.restrictScalars.{u} φ) :=
  ⟨fun {_} ↦ inferInstance⟩

/-- The functor `Γ(f⁻¹(V), -)` preserves countable products. -/
instance preservesLimitsOfShape_discrete_nat_preimageSections (f : X ⟶ Y) (V : Y.Opens) :
    PreservesLimitsOfShape (Discrete ℕ) (preimageSections f.toLRSHom.toShHom V) :=
  @comp_preservesLimitsOfShape _ _ _ _ _ _ _ _ _ _
    (SheafOfModules.evaluationPreservesLimitsOfShape _ _ _)
    (preservesLimitsOfShape_discrete_nat_restrictScalars
      ((structureSheafHom f.toLRSHom.toShHom).hom.app (op V)).hom)

/-! ### Sections over an affine inverse image -/

/-- If `f⁻¹(V)` is affine, then the higher right derived functors of `Γ(f⁻¹(V), -)` vanish on
quasi-coherent modules [Stacks, Tag 01XB]. -/
theorem isZero_rightDerivedPlus_preimageSections_of_isAffineOpen (f : X ⟶ Y) (V : Y.Opens)
    (hV : IsAffineOpen (f ⁻¹ᵁ V)) (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : M.IsQuasicoherent) (p : ℤ) (hp : 0 < p) :
    IsZero (((preimageSections f.toLRSHom.toShHom V).rightDerivedPlus p).obj M) := by
  have hM' : (M : X.Modules).IsQuasicoherent := hM
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, p = (n : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hp.le).symm⟩
  refine (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff
    (preimageSections f.toLRSHom.toShHom V) (rfl : ((n : ℕ) : ℤ) = ((n : ℕ) : ℤ)) M).2 ?_
  have hAb : IsZero (((preimageSections f.toLRSHom.toShHom V ⋙
      forget₂ (ModuleCat.{u} ((structureSheafRing Y.toRingedSpace).obj.obj (op V)))
        AddCommGrpCat.{u}).rightDerived n).obj M) :=
    @DCAG.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X M hM' (f ⁻¹ᵁ V) hV n
      (by exact_mod_cast hp)
  exact ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
    (hAb.of_iso (((preimageSections f.toLRSHom.toShHom V).rightDerivedCompIso
      (forget₂ (ModuleCat.{u} ((structureSheafRing Y.toRingedSpace).obj.obj (op V)))
        AddCommGrpCat.{u}) n).app M).symm))

/-! ### The bounds -/

/-- If `f⁻¹(V)` is affine and `E` has quasi-coherent cohomology in degrees `≤ b`, then
`RΓ(f⁻¹(V), E)` lives in degrees `≤ b`. -/
theorem isLE_derivedPreimageSections_obj (f : X ⟶ Y) (V : Y.Opens)
    (hV : IsAffineOpen (f ⁻¹ᵁ V))
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) :
    ((derivedPreimageSections f.toLRSHom.toShHom V).obj E).IsLE b := by
  have hirdf : (derivedPreimageSections f.toLRSHom.toShHom V).IsRightDerivedFunctor
      (derivedPreimageSectionsUnit f.toLRSHom.toShHom V)
      (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
        (ComplexShape.up ℤ)) := inferInstance
  have h := @isLE_rightDerivedFunctor_obj_of_isZero_rightDerivedPlus X _ _ _ _ _ _
    (preimageSections f.toLRSHom.toShHom V)
    (DCAG.Cohomology.DerivedSectionsLeray.preimageSections_additive _ _)
    (preservesLimitsOfShape_discrete_nat_preimageSections f V)
    (derivedPreimageSections f.toLRSHom.toShHom V)
    (derivedPreimageSectionsUnit f.toLRSHom.toShHom V) hirdf 1
    (fun M hM p hp ↦ isZero_rightDerivedPlus_preimageSections_of_isAffineOpen f V hV M hM p
      (by exact_mod_cast hp)) E hcoh b hE
  simpa using h

/-- Let `f` be an affine morphism. If `E` has quasi-coherent cohomology in degrees `≤ b`, then
`Rf_* E` lives in degrees `≤ b`. -/
theorem isLE_derivedPushforward_obj_of_isAffineHom (f : X ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (b : ℤ) (hE : E.IsLE b) :
    ((derivedPushforward f.toLRSHom.toShHom).obj E).IsLE b := by
  rw [DerivedCategory.isLE_iff]
  intro i hi
  refine DCAG.Cohomology.UnboundedHigherDirectImage.isZero_homologyDerivedPushforward_of_isBasis
    f.toLRSHom.toShHom Y.isBasis_affineOpens E i fun V hV ↦ ?_
  have := isLE_derivedPreimageSections_obj f V (hV.preimage f) E hcoh b hE
  exact DerivedCategory.isZero_of_isLE _ b i hi

/-- Let `f` be an affine morphism and `E` an object with quasi-coherent cohomology. Then
`H^i(Rf_* E) ⟶ H^i(Rf_*(τ_{≥ b} E))` is an isomorphism for `i ≥ b`. -/
theorem isIso_homologyFunctor_map_derivedPushforward_truncGEπ (f : X ⟶ Y) [IsAffineHom f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).obj E).IsQuasicoherent)
    (b i : ℤ) (hi : b ≤ i) :
    IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).map
      ((derivedPushforward f.toLRSHom.toShHom).map
        ((DerivedCategory.TStructure.t.truncGEπ b).app E))) := by
  have hP := containsZero_isQuasicoherent X
  have _ := SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheafRing X.toRingedSpace)
  let _ := Functor.IsRightDerivedFunctor.commShift (derivedPushforward f.toLRSHom.toShHom)
    (derivedPushforwardUnit f.toLRSHom.toShHom)
    (HomotopyCategory.quasiIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
      (ComplexShape.up ℤ)) ℤ
  have _ : (derivedPushforward f.toLRSHom.toShHom).IsTriangulated :=
    DCAG.Injectives.rightDerivedFunctor_isTriangulated
      (modulePushforward f.toLRSHom.toShHom) _ (derivedPushforwardUnit f.toLRSHom.toShHom)
  let T := (derivedPushforward f.toLRSHom.toShHom).mapTriangle.obj
    ((DerivedCategory.TStructure.t.triangleLEGE (b - 1) b (by lia)).obj E)
  have hT : T ∈ distTriang
      (DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace))) :=
    (derivedPushforward f.toLRSHom.toShHom).map_distinguished _
      (DerivedCategory.TStructure.t.triangleLEGE_distinguished (b - 1) b (by lia) E)
  have hl : T.obj₁.IsLE (b - 1) :=
    isLE_derivedPushforward_obj_of_isAffineHom f _
      (@DCAG.SmallDerivedCategory.prop_homologyFunctor_truncLE_obj _ _ _ _
        (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)) _ hP E hcoh (b - 1))
      (b - 1)
      (DerivedCategory.TStructure.t.isLE_truncLE_obj E (b - 1) (b - 1) le_rfl)
  have hz := T.obj₁.isZero_of_isLE (b - 1) i (by lia)
  have hz' := T.obj₁.isZero_of_isLE (b - 1) (i + 1) (by lia)
  exact DerivedCategory.isIso_homologyMap_mor₂ T hT i hz hz'

end AlgebraicGeometry

end
