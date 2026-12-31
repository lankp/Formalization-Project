/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/SchemeRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Higher direct images of modules on schemes commute with restriction to an open

For a morphism `f : X ⟶ Y` of schemes and an open `V` of `Y`, the higher direct images along
`f ∣_ V` of the restriction of a module are the restrictions of its higher direct images along `f`.
This is deduced from the statement for ringed spaces.

## Main definitions

* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.higherDirectImageRestrictIso`: the isomorphism.

## Main results

* `DCAG.AlgebraicGeometry.SchemeHigherDirectImage.isZero_stalk_of_isZero_restrict`: a module that
  vanishes on an open has zero stalks there.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.HigherDirectImage

universe u

namespace DCAG.AlgebraicGeometry.SchemeHigherDirectImage

attribute [local instance] HasDerivedCategory.standard

/-- Restricting a sheaf of modules on a scheme to an open subscheme is
`DCAG.Cohomology.HigherDirectImage.moduleRestriction` on the underlying ringed space. -/
theorem restrictFunctor_eq_moduleRestriction (X : Scheme.{u}) (V : X.Opens) :
    Scheme.Modules.restrictFunctor V.ι = moduleRestriction X.toRingedSpace V := by
  change Scheme.Modules.restrictFunctor V.ι = restMod (asRingSheafedSpace X.toRingedSpace) V
  unfold Scheme.Modules.restrictFunctor restMod
  congr 1
  ext U
  aesop (add norm [phiSh, Scheme.Opens.ι_appIso])

/-- The restriction `f ∣_ V` of a morphism of schemes induces the ringed-space morphism
`DCAG.Cohomology.HigherDirectImage.restrictedMorphism`. -/
theorem toShHom_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) :
    (f ∣_ V).toLRSHom.toShHom = restrictedMorphism f.toLRSHom.toShHom V := by
  have hmono : Mono (openSubspaceInclusion Y.toRingedSpace V) := by
    apply (SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).mono_of_mono_map
    change Mono ((Y.toRingedSpace.toPresheafedSpace).ofRestrict V.isOpenEmbedding)
    infer_instance
  apply (cancel_mono (openSubspaceInclusion Y.toRingedSpace V)).mp
  change ((f ∣_ V) ≫ V.ι).toLRSHom.toShHom =
    restrictedMorphism f.toLRSHom.toShHom V ≫ openSubspaceInclusion Y.toRingedSpace V
  rw [morphismRestrict_ι]
  change openSubspaceInclusion X.toRingedSpace (preimageOpen f.toLRSHom.toShHom V) ≫
      f.toLRSHom.toShHom =
    restrictedMorphism f.toLRSHom.toShHom V ≫ openSubspaceInclusion Y.toRingedSpace V
  exact restrictedMorphism_comp_openSubspaceInclusion f.toLRSHom.toShHom V

/-- The `p`-th higher direct image along `f ∣_ V` of the restriction of a module to `f⁻¹(V)` is the
restriction to `V` of its `p`-th higher direct image along `f`, naturally in the module. -/
noncomputable def higherDirectImageRestrictIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (p : ℕ) :
    Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι ⋙
        (Scheme.Modules.pushforward (f ∣_ V)).rightDerived p ≅
      (Scheme.Modules.pushforward f).rightDerived p ⋙ Scheme.Modules.restrictFunctor V.ι := by
  rw [restrictFunctor_eq_moduleRestriction X (f ⁻¹ᵁ V), restrictFunctor_eq_moduleRestriction Y V]
  change moduleRestriction X.toRingedSpace (f ⁻¹ᵁ V) ⋙
      (modulePushforward (f ∣_ V).toLRSHom.toShHom).rightDerived p ≅
    (modulePushforward f.toLRSHom.toShHom).rightDerived p ⋙ moduleRestriction Y.toRingedSpace V
  rw [toShHom_morphismRestrict f V]
  exact DCAG.Cohomology.HigherDirectImage.higherDirectImageRestrictIso
    f.toLRSHom.toShHom V p

/-- `higherDirectImageRestrictIso` for `CategoryTheory.Functor.rightDerivedPlus` in a natural
degree, at a module. -/
noncomputable def rightDerivedPlusRestrictObjIso
    {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) (p : ℕ) (F : X.Modules) :
    ((Scheme.Modules.pushforward (f ∣_ V)).rightDerivedPlus (p : ℤ)).obj
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj F) ≅
      (Scheme.Modules.restrictFunctor V.ι).obj
        (((Scheme.Modules.pushforward f).rightDerivedPlus (p : ℤ)).obj F) :=
  ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward (f ∣_ V)) p).app
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj F)).symm ≪≫
    (higherDirectImageRestrictIso f V p).app F ≪≫
    (Scheme.Modules.restrictFunctor V.ι).mapIso
      ((DCAG.DerivedIndexing.rightDerivedIso (Scheme.Modules.pushforward f) p).app F)

/-- A sheaf of modules on a scheme whose restriction to an open `V` is zero has zero stalk at every
point of `V`. -/
theorem isZero_stalk_of_isZero_restrict {Y : Scheme.{u}} (V : Y.Opens) (G : Y.Modules)
    (y : Y) (hy : y ∈ V) (h : IsZero ((Scheme.Modules.restrictFunctor V.ι).obj G)) :
    IsZero (G.presheaf.stalk y) := by
  set y' : V.toScheme := ⟨y, hy⟩ with hy'
  exact (Functor.map_isZero (TopCat.Presheaf.stalkFunctor Ab.{u} y')
    (Functor.map_isZero (Scheme.Modules.toPresheaf V.toScheme) h)).of_iso
    ((Scheme.Modules.restrictStalkNatIso V.ι y').app G).symm

end DCAG.AlgebraicGeometry.SchemeHigherDirectImage

namespace DCAG.AlgebraicGeometry.TopDegreeBaseChange

attribute [local instance] HasDerivedCategory.standard

noncomputable section

end

end DCAG.AlgebraicGeometry.TopDegreeBaseChange
