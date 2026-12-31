/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness

/-!
# Exactness of the stalk and support of cohomology

## Main results

* `AlgebraicGeometry.SheafOfModules.instPreservesFiniteLimitsPresheafStalkFunctor`: the stalk of
  presheaves of abelian groups preserves finite limits.
* `AlgebraicGeometry.SheafOfModules.instPreservesFiniteColimitsStalkFunctor`: the stalk of sheaves
  of modules preserves finite colimits.
* `AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff`: the stalk is zero as a module if
  and only if it is zero as an abelian group.
* `AlgebraicGeometry.cohomologySupportedOn_obj₂_of_distinguished`: if the cohomology of two vertices
  of a distinguished triangle is supported on `T`, then so is that of the middle one.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
* [Stacks Project, Tag 08DA](https://stacks.math.columbia.edu/tag/08DA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (x : X)

/-- The stalk of presheaves of abelian groups preserves finite limits. -/
instance instPreservesFiniteLimitsPresheafStalkFunctor :
    PreservesFiniteLimits (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x) := by
  change PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (OpenNhds.inclusion x).op ⋙ colim)
  infer_instance

/-- The stalk of sheaves of modules preserves finite colimits. -/
instance instPreservesFiniteColimitsStalkFunctor :
    PreservesFiniteColimits (stalkFunctor O x) := inferInstance

/-- The stalk of a sheaf of modules is zero as a module if and only if it is zero as an abelian
group. -/
theorem isZero_stalkFunctor_obj_iff (M : _root_.SheafOfModules.{u} O) :
    IsZero ((stalkFunctor O x).obj M) ↔
      IsZero (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (X := X) M.val.presheaf x) := by
  rw [ModuleCat.isZero_iff_subsingleton, AddCommGrpCat.isZero_iff_subsingleton]
  exact Iff.rfl

end AlgebraicGeometry.SheafOfModules

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-- Let `E₁ ⟶ E₂ ⟶ E₃ ⟶` be a distinguished triangle in the derived category of sheaves of modules.
If the cohomology of `E₁` and `E₃` is supported on `T`, then so is that of `E₂`. -/
theorem cohomologySupportedOn_obj₂_of_distinguished {X : TopCat.{u}}
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (T : Set X)
    (S : Triangle (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (hS : S ∈ distTriang (DerivedCategory (_root_.SheafOfModules.{u} O)))
    (h₁ : CohomologySupportedOn O T S.obj₁) (h₃ : CohomologySupportedOn O T S.obj₃) :
    CohomologySupportedOn O T S.obj₂ := by
  intro i x hx
  rw [← SheafOfModules.isZero_stalkFunctor_obj_iff O x]
  have hex := DerivedCategory.HomologySequence.exact₂ S hS i
  have hmap := hex.map (SheafOfModules.stalkFunctor O x)
  refine hmap.isZero_of_both_isZero ?_ ?_
  · exact (SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₁ i x hx)
  · exact (SheafOfModules.isZero_stalkFunctor_obj_iff O x _).2 (h₃ i x hx)

end AlgebraicGeometry

end
