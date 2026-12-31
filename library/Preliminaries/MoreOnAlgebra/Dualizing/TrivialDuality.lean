/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.GabrielPopescu
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.Tor.TorOneBaseChange
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.DerivedAdjunction
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings

/-!
# Derived Hom along a ring homomorphism

For a homomorphism of rings `f : A →+* B`, the coextension of scalars `Hom_A(B, -)` is right adjoint
to the restriction of scalars.  Its right derived functor `RHom_A(B, -) : D(A) ⥤ D(B)` is right
adjoint to the restriction of scalars on derived categories.  The rings need not be commutative.

## Main definitions

* `Dualizing.restrictScalarsDerivedAdjunction`: the adjunction, for every right derived functor of
  the coextension of scalars
* `Dualizing.derivedHom`: the functor `RHom_A(B, -)`

## Main results

* `Dualizing.coextendScalars_hasPointwiseRightDerivedFunctor`: the coextension of scalars has a
  pointwise right derived functor
* `Dualizing.restrictScalarsDerived_adj_derivedHom`: `RHom_A(B, -)` is right adjoint to the
  restriction of scalars
* `Dualizing.derivedHomCompIso`: `RHom_B(C, RHom_A(B, -)) ≅ RHom_A(C, -)`

## References

* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 0C0F](https://stacks.math.columbia.edu/tag/0C0F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor

universe u v u' w wA wB

namespace Dualizing

/-- The coextension of scalars is an additive functor. -/
local instance {A : Type u} {B : Type u'} [Ring A] [Ring B] (f : A →+* B) :
    (ModuleCat.coextendScalars.{u, u', w} f).Additive where
  map_add := by intros; ext; rfl

section

variable {A : Type u} {B : Type u'} [Ring A] [Ring B] (f : A →+* B)

/-- The restriction of scalars preserves finite limits. -/
local instance : Limits.PreservesFiniteLimits (ModuleCat.restrictScalars.{max v u u'} f) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The restriction of scalars preserves finite colimits. -/
local instance : Limits.PreservesFiniteColimits (ModuleCat.restrictScalars.{max v u u'} f) :=
  ⟨fun _ _ _ ↦ ⟨inferInstance⟩⟩

/-- The restriction of scalars on derived categories is left adjoint to every right derived functor
of the coextension of scalars. -/
noncomputable def restrictScalarsDerivedAdjunction
    [HasDerivedCategory.{wA} (ModuleCat.{max v u u'} A)]
    [HasDerivedCategory.{wB} (ModuleCat.{max v u u'} B)]
    (RF : DerivedCategory (ModuleCat.{max v u u'} A) ⥤ DerivedCategory (ModuleCat.{max v u u'} B))
    (α : (ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ))] :
    (ModuleCat.restrictScalars.{max v u u'} f).mapDerivedCategory ⊣ RF :=
  DCAG.SmallDerivedCategory.derivedAdjunction (ModuleCat.restrictCoextendScalarsAdj.{max v u u'} f)
    (Iso.refl _) α (fun K ↦ by
      have := ModuleCat.enoughInjectives.{max v u', u} A
      obtain ⟨I, g, hg, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
      exact ⟨I, g, hI, hg⟩)

/-- The unit of the derived adjunction on a complex is given by the units on its terms. -/
theorem restrictScalarsDerivedAdjunction_unit_app_Q
    [HasDerivedCategory.{wA} (ModuleCat.{max v u u'} A)]
    [HasDerivedCategory.{wB} (ModuleCat.{max v u u'} B)]
    (RF : DerivedCategory (ModuleCat.{max v u u'} A) ⥤ DerivedCategory (ModuleCat.{max v u u'} B))
    (α : (ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ))]
    (K : CochainComplex (ModuleCat.{max v u u'} B) ℤ) :
    (restrictScalarsDerivedAdjunction.{u, v, u'} f RF α).unit.app (DerivedCategory.Q.obj K) ≫
        RF.map ((ModuleCat.restrictScalars.{max v u u'} f).mapDerivedCategoryFactors.hom.app K) =
      DerivedCategory.Q.map (((ModuleCat.restrictCoextendScalarsAdj.{max v u u'} f
        ).mapHomologicalComplex (.up ℤ)).unit.app K) ≫
        (DCAG.SmallDerivedCategory.rightDerivedComparisonQ α).app _ := by
  obtain ⟨h, h'⟩ : ∃ h, restrictScalarsDerivedAdjunction.{u, v, u'} f RF α =
      DCAG.SmallDerivedCategory.derivedAdjunction _ (Iso.refl _) α h := ⟨_, rfl⟩
  rw [h', ← DCAG.SmallDerivedCategory.derivedAdjunction_unit_app_Q _ (Iso.refl _) _ h]
  simp [DCAG.SmallDerivedCategory.leftDerivedFactorsQ]

attribute [local instance] HasDerivedCategory.standard

/-- The coextension of scalars has a pointwise right derived functor. -/
theorem coextendScalars_hasPointwiseRightDerivedFunctor :
    ((ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
      DerivedCategory.Qh).HasPointwiseRightDerivedFunctor
        (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ)) :=
  (hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
    max v u u', max (u + 1) (v + 1) (u' + 1), max (u + 1) (v + 1) (u' + 1),
    max (u + 1) (v + 1) (u' + 1), max (u + 1) (v + 1) (u' + 1), max (u + 1) (v + 1) (u' + 1)}
    _ (fun K ↦ by
      have := ModuleCat.enoughInjectives.{max v u', u} A
      obtain ⟨I, g, hg, hI⟩ := CochainComplex.exists_quasiIso_isKInjective K
      exact ⟨I, g, hI, hg⟩)).1

/-- The functor `RHom_A(B, -) : D(A) ⥤ D(B)` of a homomorphism of rings `f : A →+* B`: the right
derived functor of the coextension of scalars. -/
noncomputable def derivedHom {A : Type u} {B : Type u'} [Ring A] [Ring B] (f : A →+* B) :
    DerivedCategory (ModuleCat.{max v u u'} A) ⥤
      DerivedCategory (ModuleCat.{max v u u'} B) := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u'} f
  exact ((ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
    (HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (ComplexShape.up ℤ))

/-- The functor `RHom_A(B, -)` is right adjoint to the restriction of scalars. -/
theorem restrictScalarsDerived_adj_derivedHom :
    Nonempty ((ModuleCat.restrictScalars.{max v u u'} f).mapDerivedCategory ⊣
      derivedHom.{u, v, u'} f) := by
  have := coextendScalars_hasPointwiseRightDerivedFunctor.{u, v, u'} f
  let F := (ModuleCat.coextendScalars.{u, u', max v u u'} f).mapHomotopyCategory (.up ℤ) ⋙
    DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (ModuleCat.{max v u u'} A) (.up ℤ)
  exact ⟨restrictScalarsDerivedAdjunction.{u, v, u'} f (F.totalRightDerived DerivedCategory.Qh W)
    (F.totalRightDerivedUnit DerivedCategory.Qh W)⟩

end

attribute [local instance] HasDerivedCategory.standard

/-- The functor `RHom_A(B, -)` commutes with shifts, being right adjoint to a functor that does.

The instance is reducible, since the shift of `RHom` is matched with the `RHom` of a shift. -/
@[instance_reducible]
noncomputable def derivedHomCommShift
    {A : Type u} {B : Type u'} [CommRing A] [CommRing B] (f : A →+* B) :
    (derivedHom.{u, v, u'} f).CommShift ℤ :=
  (Classical.choice (restrictScalarsDerived_adj_derivedHom.{u, v, u'} f)).rightAdjointCommShift ℤ


/-- A `B`-module that is finite over `A` is finite over `B`. -/
theorem finite_of_restrictScalars_finite {A : Type u} {B : Type u'} [Ring A] [Ring B]
    (f : A →+* B) (M : ModuleCat.{w} B)
    [Module.Finite A ((ModuleCat.restrictScalars f).obj M)] : Module.Finite B M := by
  let : SMul A B := ⟨fun a b ↦ f a * b⟩
  have : IsScalarTower A B ((ModuleCat.restrictScalars f).obj M) :=
    ⟨fun a b x ↦ show (f a * b) • (x : M) = f a • b • (x : M) from mul_smul _ _ _⟩
  exact Module.Finite.of_restrictScalars_finite A B ((ModuleCat.restrictScalars f).obj M)

section Composition

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

/-- For homomorphisms `A → B → C`, `RHom_B(C, RHom_A(B, -)) ≅ RHom_A(C, -)`. -/
@[stacks 0C0F]
theorem derivedHomCompIso (f : A →+* B) (g : B →+* C) :
    Nonempty
      (derivedHom.{u, v} f ⋙ derivedHom.{u, v} g ≅
        derivedHom.{u, v} (g.comp f)) := by
  let e := mapDerivedCategoryCompNatIso
    (ModuleCat.restrictScalars.{max v u} g)
    (ModuleCat.restrictScalars.{max v u} f)
    (ModuleCat.restrictScalars.{max v u} (g.comp f))
    (ModuleCat.restrictScalarsComp.{max v u} f g).symm
  obtain ⟨adjF⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} f
  obtain ⟨adjG⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} g
  obtain ⟨adjH⟩ := restrictScalarsDerived_adj_derivedHom.{u, v} (g.comp f)
  exact ⟨((adjG.comp adjF).ofNatIsoLeft e).rightAdjointUniq adjH⟩

end Composition

end Dualizing
