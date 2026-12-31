/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/DerivedRestrictUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OpenImmersion.DerivedRestrictAdjunction
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero

/-!
# The unit of `j^* ⊣ Rj_*` and restriction of modules to an open subscheme

The unit of the adjunction `j^* ⊣ Rj_*` between full subcategories is invertible at an object if and
only if the unit on the derived categories is. Restriction of modules to an open subspace agrees
with Mathlib's restriction along the inclusion of the open subscheme.

## Main results

* `DCAG.Duality.OpenImmersion.isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff`: the
  statement on units.
* `DCAG.Duality.OpenImmersion.jStar_eq_restrictFunctor`: the two restriction functors are equal.

## References

* [Stacks Project, Tag 08DF](https://stacks.math.columbia.edu/tag/08DF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open AlgebraicGeometry TopologicalSpace ExtensionByZeroModules

universe w u v₁ v₂ u₁ u₂

namespace DCAG.SmallDerivedCategory

variable {C₁ : Type*} [Category* C₁] [Abelian C₁]
  {C₂ : Type*} [Category* C₂] [Abelian C₂]
  {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₁} [F.Additive] [G.Additive]

/-- The functor induced on homotopy categories by the identity functor is the identity. -/
def mapHomotopyCategoryIdIso (C : Type*) [Category* C] [Preadditive C] :
    (𝟭 C).mapHomotopyCategory (ComplexShape.up ℤ) ≅
      𝟭 (HomotopyCategory C (ComplexShape.up ℤ)) :=
  CategoryTheory.Quotient.natIsoLift _
    (isoWhiskerRight (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ))
      (HomotopyCategory.quotient _ _))

end DCAG.SmallDerivedCategory

namespace DCAG.Duality.OpenImmersion

section Schemes

variable {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} Y.Modules]

/-- The unit of `j^* ⊣ Rj_*` between full subcategories is invertible at an object if and only if
the unit on the derived categories is. -/
theorem isIso_liftDerivedRestrictPushforwardAdjunction_unit_app_iff
    (A : ObjectProperty (DerivedCategory Y.Modules))
    (B : ObjectProperty (DerivedCategory X.Modules))
    (hres : ∀ K : A.FullSubcategory, B ((derivedRestrict j).obj K.obj))
    (hpush : ∀ L : B.FullSubcategory,
      A ((DCAG.Duality.derivedPushforward j).obj L.obj))
    (E : A.FullSubcategory) :
    IsIso ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).unit.app E) ↔
      IsIso ((derivedRestrictPushforwardAdjunction j).unit.app E.obj) := by
  have h : A.ι.map ((liftDerivedRestrictPushforwardAdjunction j A B hres hpush).unit.app E) =
      (derivedRestrictPushforwardAdjunction j).unit.app E.obj := by
    unfold liftDerivedRestrictPushforwardAdjunction
    rw [Adjunction.map_restrictFullyFaithful_unit_app]
    simp [ObjectProperty.liftCompιIso]
  rw [← h]
  exact (isIso_iff_of_reflects_iso _ A.ι).symm

end Schemes

section Crossing

/-- The morphism of sheaves of rings of Mathlib's restriction to an open subscheme. -/
def restrictRingHom (Y : Scheme.{u}) (U : Y.Opens) :
    U.toScheme.ringCatSheaf ⟶
      (U.ι.opensFunctor.sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology U.toScheme) (Opens.grothendieckTopology Y)).obj
        Y.ringCatSheaf :=
  ⟨Functor.whiskerRight
    ({ app := fun V ↦ (U.ι.appIso V.unop).inv } :
      U.toScheme.presheaf ⟶ U.ι.opensFunctor.op ⋙ Y.presheaf)
    (forget₂ CommRingCat RingCat)⟩

/-- Restriction along `U.ι` is pushforward along `restrictRingHom Y U`. -/
lemma restrictFunctor_ι_eq (Y : Scheme.{u}) (U : Y.Opens) :
    Scheme.Modules.restrictFunctor U.ι =
      SheafOfModules.pushforward (restrictRingHom Y U) := rfl

/-- `restrictRingHom Y U` is the identity of the restricted sheaf of rings. -/
lemma restrictRingHom_eq_id (Y : Scheme.{u}) (U : Y.Opens) :
    restrictRingHom Y U = 𝟙 (resRing U Y.ringCatSheaf) := by
  refine Sheaf.hom_ext ?_
  ext V r
  exact congrArg (fun e ↦ e.inv r) (Scheme.Opens.ι_appIso U V.unop)

/-- Restriction of modules to an open subspace is Mathlib's restriction along the inclusion of the
open subscheme. -/
theorem jStar_eq_restrictFunctor (Y : Scheme.{u}) (U : Y.Opens) :
    jStar U Y.ringCatSheaf = Scheme.Modules.restrictFunctor U.ι :=
  congrArg (fun φ ↦ SheafOfModules.pushforward φ) (restrictRingHom_eq_id Y U).symm

end Crossing

end DCAG.Duality.OpenImmersion

end
