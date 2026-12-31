/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineHigherPushforwardVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Multiplication
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselization
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure

/-!
# The zero module on an algebraic space, and representability of affine morphisms

## Main results

* `SheafOfModules.isZero_iff_forall_isZero_obj`: a sheaf of modules on a site is zero exactly when
  all of its modules of sections are.
* `isZero_iff_forall_isZero_etaleModulePullback_chartToSpace`: a module on an algebraic space is
  zero exactly when its restriction to every étale chart is.
* `relativelyRepresentable_of_isAffineHom`: an affine morphism of algebraic spaces is representable.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03WG, 073H
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u m

namespace SheafOfModules

/-- A sheaf of modules on a site is zero exactly when all of its modules of sections are zero. -/
theorem isZero_iff_forall_isZero_obj {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (M : SheafOfModules.{m} R) :
    IsZero M ↔ ∀ U : C, IsZero (M.val.obj (Opposite.op U)) := by
  have hz : ∀ (P Q : SheafOfModules.{m} R), (0 : P ⟶ Q).val = 0 := fun _ _ ↦ rfl
  simp only [IsZero.iff_id_eq_zero]
  constructor
  · intro h U
    have h2 : SheafOfModules.Hom.val (𝟙 M) = SheafOfModules.Hom.val (0 : M ⟶ M) := by rw [h]
    simpa [hz] using congrArg (fun φ ↦ PresheafOfModules.Hom.app φ (Opposite.op U)) h2
  · intro h
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
    simpa [hz] using h U.unop

end SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Detecting the zero module on the small étale site -/

/-- A module on the small étale site of an algebraic space `Y` is zero exactly when its restriction
along every étale scheme chart of `Y` is zero. -/
theorem isZero_iff_forall_isZero_etaleModulePullback_chartToSpace (Y : AlgebraicSpaces B S hS)
    (M : Modules.{u, m} B S hS Y.obj Y.property) :
    IsZero M ↔ ∀ V : SmallEtale B S hS Y.obj,
      IsZero ((etaleModulePullback B S hS (chartToSpace B S hS Y V)
        (isEtale_chartToSpace B S hS Y V)).obj M) := by
  constructor
  · intro h V
    have := etaleModulePullback_additive.{u, m} B S hS (chartToSpace B S hS Y V)
      (isEtale_chartToSpace B S hS Y V)
    exact Functor.map_isZero _ h
  · intro h
    rw [SheafOfModules.isZero_iff_forall_isZero_obj]
    intro V
    exact (SheafOfModules.isZero_iff_forall_isZero_obj _ _).mp (h V)
      (idEtaleChart B S hS ((SmallEtale.toOver B S hS Y.obj).obj V))

/-! ### Affine morphisms of algebraic spaces are representable -/

/-- An affine morphism of algebraic spaces is representable: a part of [Stacks, Tag 03WG]. -/
theorem relativelyRepresentable_of_isAffineHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hf : IsAffineHom B S hS f.hom) : yoneda.relativelyRepresentable f.hom :=
  (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS X.property Y.property hf).1

end AlgebraicGeometry.Space

end
