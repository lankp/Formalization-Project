/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FreenessOverDVR/TrivialityExample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Global sections of a free module of finite rank

## Main definitions

* `DCAG.AlgebraicGeometry.FreenessOverDVR.moduleGlobalSectionsFreeIso`: the global sections of the
  free module of rank `r` on `X` are `Γ(X, ⊤)^r`.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.AlgebraicGeometry.FreenessOverDVR

attribute [local instance] HasDerivedCategory.standard

/-- The global sections of the free module of rank `r` on a scheme `X` are `Γ(X, ⊤)^r`. -/
def moduleGlobalSectionsFreeIso (X : Scheme.{u}) (r : ℕ) :
    (moduleGlobalSections X).obj (SheafOfModules.free.{u} (ULift.{u} (Fin r))) ≅
      ModuleCat.of Γ(X, ⊤) (Fin r → Γ(X, ⊤)) := by
  have h0 : HasFiniteBiproducts (SheafOfModules.{u} X.ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have h1 : HasBiproduct (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) :=
    inferInstance
  have h2 : HasBiproduct (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) := inferInstance
  have e1 : SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r)) ≅
      ⨁ (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) :=
    (biproduct.isoCoproduct _).symm
  have e2 : ⨁ (fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf) ≅
      ⨁ (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) :=
    biproduct.whiskerEquiv (f := fun _ : ULift.{u} (Fin r) => SheafOfModules.unit X.ringCatSheaf)
      (g := fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) Equiv.ulift
      (fun _ => Iso.refl _)
  exact (_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapIso (e1 ≪≫ e2) ≪≫
    (_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).mapBiproduct
      (fun _ : Fin r => SheafOfModules.unit X.ringCatSheaf) ≪≫
    ModuleCat.biproductIsoPi (fun _ : Fin r =>
      (_root_.SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        (SheafOfModules.unit X.ringCatSheaf))

end DCAG.AlgebraicGeometry.FreenessOverDVR
