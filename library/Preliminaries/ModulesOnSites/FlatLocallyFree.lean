/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/FlatLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.ModulesOnSites.Sheaf.UnitEndomorphisms
public import Preliminaries.Categories.Preadditive.RetractsOfFiniteFree
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ConeOfAMorphism
public import Preliminaries.CohomologyOnSites.TorAmplitude.FlatRepresentative

/-!
# Finite free, finite locally free and retract-of-free sheaves of modules are flat

Let `(C, O)` be a ringed site, with the universes of its objects, of its morphisms and of the
sections of its structure sheaf independent. A free `O`-module is flat, a retract of a finite free
`O`-module is flat, and a sheaf of modules which is locally free of finite rank is flat.

## Main results

* `DCAG.SheafOfModules.isFlat_of_isRetractOfFiniteFree`: retracts of finite free modules
  are flat.
* `DCAG.SheafOfModules.isFlat_free_of_anyIndex`: a free module on any set is flat.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace DCAG.SheafOfModules

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {Y : RingedSite.{u, v, w}}
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- **A free `O`-module is flat.** -/
theorem isFlat_free_of_anyIndex (I : Type w) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := Y.O)
      (_root_.SheafOfModules.free (R := DCAG.SheafOfModules.Tensor.ringSheaf Y.O) I) :=
  FlatColimits.isFlat_coproduct
    (fun _ : I => _root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    fun _ => DerivedTensorProduct.isFlat_unit

/-- **A retract of a finite biproduct of copies of `O` is flat.** -/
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
