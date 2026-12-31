/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/StalkSpellingBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk

/-!
# Two forms of the stalk of a sheaf of modules on a scheme

The stalk of a sheaf of modules on a scheme `X` at `x` is a module over the stalk of the structure
sheaf in `RingCat` or over the local ring `𝒪_{X,x}`. The two stalk functors differ by restriction of
scalars along the isomorphism of these rings.

## Main definitions

* `AlgebraicGeometry.restrictScalarsStalkFunctorIso`: the isomorphism of the two stalk functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : Scheme.{u}} (x : X)

/-- Restriction of scalars along the isomorphism of stalk rings is an equivalence. -/
instance isEquivalence_restrictScalarsStalk :
    (ModuleCat.restrictScalars.{u, u, u}
      (ringCatStalkRingEquiv x).symm.toRingHom).IsEquivalence :=
  inferInstanceAs
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      (ringCatStalkRingEquiv x).symm).functor.IsEquivalence)

/-- Restriction of scalars along the isomorphism of stalk rings is additive. -/
instance additive_restrictScalarsStalk :
    (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom).Additive :=
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom)
  Functor.additive_of_preservesBinaryBiproducts _

/-- Restriction of scalars along the isomorphism of stalk rings reflects isomorphisms. -/
instance reflectsIsomorphisms_restrictScalarsStalk :
    (ModuleCat.restrictScalars.{u, u, u}
      (ringCatStalkRingEquiv x).symm.toRingHom).ReflectsIsomorphisms :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ringCatStalkRingEquiv x).symm).fullyFaithfulFunctor.reflectsIsomorphisms

/-- The stalk over the ring in `RingCat`, followed by restriction of scalars, is the stalk over
`𝒪_{X,x}`. -/
def restrictScalarsStalkFunctorIso :
    AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x ⋙
        ModuleCat.restrictScalars.{u, u, u} (ringCatStalkRingEquiv x).symm.toRingHom ≅
      DCAG.ModuleSkyscraper.modulesStalkFunctor X x :=
  NatIso.ofComponents (restrictScalarsStalkObjIso x) (fun _ ↦ rfl)

/-- The two stalks of a morphism of sheaves of modules are invertible together: the stalk over
the local ring `𝒪_{X,x}` is an isomorphism exactly when the stalk over the `RingCat`-valued
stalk of the sheaf of rings is.

This is `restrictScalarsStalkFunctorIso` together with the fact that restriction of scalars
along a ring isomorphism, being an equivalence, reflects isomorphisms. -/
theorem isIso_stalkFunctor_map_iff {M N : X.Modules} (φ : M ⟶ N) :
    IsIso ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).map φ) ↔
      IsIso ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).map φ) := by
  rw [← isIso_iff_of_reflects_iso ((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).map φ)
      (forget₂ (ModuleCat.{u} (ToType (X.presheaf.stalk x))) AddCommGrpCat.{u}),
    ← isIso_iff_of_reflects_iso ((AlgebraicGeometry.SheafOfModules.stalkFunctor
        X.ringCatSheaf x).map φ)
      (forget₂ (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x))
        AddCommGrpCat.{u})]
  exact Iff.rfl

/-! ### The derived consequence -/

/-- **The two derived stalks of a morphism are invertible together.**  For a morphism `φ` of the
unbounded derived category of sheaves of `𝒪_X`-modules, the derived stalk of `φ` at `x` taken
over the local ring `𝒪_{X,x}` is an isomorphism exactly when the derived stalk taken over the
`RingCat`-valued stalk of the sheaf of rings is.

Invertibility in a derived category is tested degreewise on homology, and in each degree the
two derived stalks are the two stalks of the map of cohomology sheaves — by
`CategoryTheory.Functor.isIso_mapDerivedCategory_map_iff` on the local-ring side and by
`AlgebraicGeometry.SheafOfModules.derivedStalkHomologyIso` on the `RingCat` side — so
`isIso_stalkFunctor_map_iff` compares them. -/
theorem isIso_derivedStalkFunctor_map_iff
    {E F : DerivedCategory X.Modules} (φ : E ⟶ F) :
    IsIso ((AlgebraicGeometry.derivedStalkFunctor x).map φ) ↔
      IsIso ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor X.ringCatSheaf x).map φ) :=
  (((DCAG.ModuleSkyscraper.modulesStalkFunctor X x).isIso_mapDerivedCategory_map_iff φ).trans
      (forall_congr' fun n =>
        (isIso_stalkFunctor_map_iff x
            ((DerivedCategory.homologyFunctor X.Modules n).map φ)).trans
          (NatIso.isIso_map_iff
            (AlgebraicGeometry.SheafOfModules.derivedStalkHomologyIso
              X.ringCatSheaf x n) φ).symm)).trans
    (DerivedCategory.isIso_iff _ ((AlgebraicGeometry.SheafOfModules.derivedStalkFunctor
      X.ringCatSheaf x).map φ)).symm

end AlgebraicGeometry

end
