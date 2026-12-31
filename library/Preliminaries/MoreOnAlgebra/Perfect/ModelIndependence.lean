/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/ModelIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.Perfect.Defs

/-!
# Perfectness does not depend on the choice of the derived category

An instance of `HasDerivedCategory` is a choice of the localization of complexes at the
quasi-isomorphisms.  Objects of two choices that come from the same complex are perfect together,
over a ring and on a ringed space.

## Main definitions

* `DCAG.DerivedModel.qObjIsoOfModel`: complexes that are isomorphic in one choice are isomorphic in
  every other.

## Main results

* `DCAG.Perfect.isPerfect_iff_of_model`: independence over a ring.
* `DCAG.Cohomology.PerfectComplexes.isPerfect_iff_of_model`: independence on a ringed space.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v w z d₁ d₂

namespace DCAG.DerivedModel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An isomorphism between two complexes in one choice of the derived category gives one in every
other choice. -/
def qObjIsoOfModel (h₁ : HasDerivedCategory.{w} C) (h₂ : HasDerivedCategory.{z} C)
    {E F : CochainComplex C ℤ}
    (e : (@DerivedCategory.Q C _ _ h₁).obj E ≅ (@DerivedCategory.Q C _ _ h₁).obj F) :
    (@DerivedCategory.Q C _ _ h₂).obj E ≅ (@DerivedCategory.Q C _ _ h₂).obj F :=
  ((modelCompQIso h₁ h₂).app E).symm ≪≫ (Perfect.derivedEquivalence h₁ h₂).functor.mapIso e ≪≫
    (modelCompQIso h₁ h₂).app F

/-- Let `K` and `L` come from the same complex, in two choices of the derived category.  Then `K` is
isomorphic to the complex `F` if and only if `L` is. -/
private theorem nonempty_iso_iff_of_model (h₁ : HasDerivedCategory.{w} C)
    (h₂ : HasDerivedCategory.{z} C) {E F : CochainComplex C ℤ}
    {K : @DerivedCategory C _ _ h₁} {L : @DerivedCategory C _ _ h₂}
    (e₁ : (@DerivedCategory.Q C _ _ h₁).obj E ≅ K) (e₂ : (@DerivedCategory.Q C _ _ h₂).obj E ≅ L) :
    Nonempty (K ≅ (@DerivedCategory.Q C _ _ h₁).obj F) ↔
      Nonempty (L ≅ (@DerivedCategory.Q C _ _ h₂).obj F) :=
  ⟨fun ⟨e⟩ ↦ ⟨e₂.symm ≪≫ qObjIsoOfModel h₁ h₂ (e₁ ≪≫ e)⟩,
    fun ⟨e⟩ ↦ ⟨e₁.symm ≪≫ qObjIsoOfModel h₂ h₁ (e₂ ≪≫ e)⟩⟩

end DCAG.DerivedModel

namespace DCAG.Perfect

/-- Two objects of two choices of `D(R)` that come from the same complex are perfect together. -/
theorem isPerfect_iff_of_model {R : Type u} [Ring R]
    (h₁ : HasDerivedCategory.{w} (ModuleCat.{v} R))
    (h₂ : HasDerivedCategory.{z} (ModuleCat.{v} R)) {E : CochainComplex (ModuleCat.{v} R) ℤ}
    {K : @DerivedCategory (ModuleCat.{v} R) _ _ h₁} {L : @DerivedCategory (ModuleCat.{v} R) _ _ h₂}
    (e₁ : (@DerivedCategory.Q (ModuleCat.{v} R) _ _ h₁).obj E ≅ K)
    (e₂ : (@DerivedCategory.Q (ModuleCat.{v} R) _ _ h₂).obj E ≅ L) :
    @IsPerfect R _ h₁ K ↔ @IsPerfect R _ h₂ L := by
  simp only [IsPerfect, DerivedModel.nonempty_iso_iff_of_model h₁ h₂ e₁ e₂]

end DCAG.Perfect

namespace DCAG.Cohomology.PerfectComplexes

/-- Two objects of two choices of `D(X)` that come from the same complex of `𝒪_X`-modules are
perfect together. -/
theorem isPerfect_iff_of_model {X : AlgebraicGeometry.RingedSpace.{u, v}}
    (h₁ : HasDerivedCategory.{d₁} (StrictlyPerfect.OXMod.{u, v} X))
    (h₂ : HasDerivedCategory.{d₂} (StrictlyPerfect.OXMod.{u, v} X))
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, v} X) ℤ}
    {K : @DerivedCategory (StrictlyPerfect.OXMod.{u, v} X) _ _ h₁}
    {L : @DerivedCategory (StrictlyPerfect.OXMod.{u, v} X) _ _ h₂}
    (e₁ : (@DerivedCategory.Q (StrictlyPerfect.OXMod.{u, v} X) _ _ h₁).obj E ≅ K)
    (e₂ : (@DerivedCategory.Q (StrictlyPerfect.OXMod.{u, v} X) _ _ h₂).obj E ≅ L) :
    @IsPerfect X h₁ K ↔ @IsPerfect X h₂ L := by
  simp only [IsPerfect, Iso.nonempty_iso_symm _ K, Iso.nonempty_iso_symm _ L,
    DCAG.DerivedModel.nonempty_iso_iff_of_model h₁ h₂ e₁ e₂]

end DCAG.Cohomology.PerfectComplexes
