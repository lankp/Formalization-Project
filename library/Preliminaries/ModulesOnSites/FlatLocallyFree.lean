/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackOfToposHom
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentatives
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.ModulesOnSites.Sheaf.UnitEndomorphisms
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.SitesAndSheaves.Sheafification.LocalRepresentatives
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import Preliminaries.Topology.Separation.KolmogorovQuotient

/-!
# Free sheaves of modules and their finite retracts are flat

## Main results

* `DCAG.SheafOfModules.isFlat_free_of_anyIndex`: a free sheaf of modules is flat.
* `DCAG.SheafOfModules.isFlat_of_isRetractOfFiniteFree`: a retract of a finite free sheaf of modules
  is flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace DCAG.SheafOfModules

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {Y : RingedSite.{u, v, w}}
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- A free sheaf of modules is flat. -/
theorem isFlat_free_of_anyIndex (I : Type w) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O)
      (_root_.SheafOfModules.free (R := DCAG.SheafOfModules.Tensor.ringSheaf Y.O) I) :=
  FlatColimits.isFlat_coproduct
    (fun _ : I => _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    fun _ => isFlat_unit Y.O

/-- A retract of a finite free sheaf of modules is flat. -/
theorem isFlat_of_isRetractOfFiniteFree (F : RingedSite.Modules.{u, v, w} Y)
    (hF : IsRetractOfFiniteFree
      (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) F) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O) F := by
  obtain ⟨n, i, r, hir⟩ := hF
  exact FlatRetract.isFlat_of_retract Y.O i r hir <| FlatRetract.isFlat_of_iso Y.O
    ((Sigma.reindex Equiv.ulift.symm _).symm ≪≫ (biproduct.isoCoproduct _).symm)
    (isFlat_free_of_anyIndex (ULift.{w} (Fin n)))

end DCAG.SheafOfModules

end
