/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/StalkFreePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk

/-!
# Stalks of pullbacks and of finite free modules

## Main results

* `DCAG.StalkFreeBridge.free_stalk_pullback`, `DCAG.StalkFreeBridge.finite_stalk_pullback`: if the
  stalk of `F` at `p y` is free or finite, then so is that of `p^* F` at `y`.
* `DCAG.StalkFreeBridge.finrank_stalk_pullback`: the ranks of the two agree.
* `DCAG.StalkFreeBridge.freeAndFinite_stalk_coproductUnit`: the stalks of `∐ i : Fin r, 𝒪_X` are
  finite free.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace DCAG.StalkFreeBridge

/-- If the stalk of `F` at `p y` is free, then so is the stalk of `p^* F` at `y`. -/
theorem free_stalk_pullback {X Y : Scheme.{u}} (p : Y ⟶ X) (F : X.Modules) (y : Y)
    (hF : Module.Free (X.presheaf.stalk (p y)) (F.presheaf.stalk (p y))) :
    Module.Free (Y.presheaf.stalk y)
      (((Scheme.Modules.pullback p).obj F).presheaf.stalk y) := by
  let : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    (p.stalkMap y).hom.toAlgebra
  have := hF
  let e : (((Scheme.Modules.pullback p).obj F).presheaf.stalk y) ≃ₗ[Y.presheaf.stalk y]
      TensorProduct (X.presheaf.stalk (p y)) (Y.presheaf.stalk y)
        (F.presheaf.stalk (p y)) :=
    Scheme.Modules.pullbackStalkEquiv p F y
  exact Module.Free.of_equiv e.symm

/-- If the stalk of `F` at `p y` is finite, then so is the stalk of `p^* F` at `y`. -/
theorem finite_stalk_pullback {X Y : Scheme.{u}} (p : Y ⟶ X) (F : X.Modules) (y : Y)
    (hF : Module.Finite (X.presheaf.stalk (p y)) (F.presheaf.stalk (p y))) :
    Module.Finite (Y.presheaf.stalk y)
      (((Scheme.Modules.pullback p).obj F).presheaf.stalk y) := by
  let : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    (p.stalkMap y).hom.toAlgebra
  have := hF
  let e : (((Scheme.Modules.pullback p).obj F).presheaf.stalk y) ≃ₗ[Y.presheaf.stalk y]
      TensorProduct (X.presheaf.stalk (p y)) (Y.presheaf.stalk y)
        (F.presheaf.stalk (p y)) :=
    Scheme.Modules.pullbackStalkEquiv p F y
  exact Module.Finite.equiv e.symm

/-- If the stalk of `F` at `p y` is free, then the stalk of `p^* F` at `y` has the same rank. -/
theorem finrank_stalk_pullback {X Y : Scheme.{u}} (p : Y ⟶ X) (F : X.Modules)
    (y : Y) (x : X) (hxy : p y = x)
    (hF : Module.Free (X.presheaf.stalk x) (F.presheaf.stalk x)) :
    Module.finrank (Y.presheaf.stalk y)
        (((Scheme.Modules.pullback p).obj F).presheaf.stalk y) =
      Module.finrank (X.presheaf.stalk x) (F.presheaf.stalk x) := by
  subst hxy
  let : Algebra (X.presheaf.stalk (p y)) (Y.presheaf.stalk y) :=
    (p.stalkMap y).hom.toAlgebra
  have : Module.Free (X.presheaf.stalk (p y))
      (TopCat.Presheaf.stalk (C := Ab.{u}) F.val.presheaf (p y)) := hF
  exact (LinearEquiv.finrank_eq (Scheme.Modules.pullbackStalkEquiv p F y)).trans
    Module.finrank_baseChange

/-- The coproduct of `r` copies of the structure sheaf is the free module on `ULift (Fin r)`. -/
def coproductUnitIsoFree {X : Scheme.{u}} (r : ℕ) :
    (∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf : X.Modules) ≅
      (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin r)) : X.Modules) :=
  Sigma.whiskerEquiv (f := fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf)
    (g := fun _ : ULift.{u} (Fin r) ↦ SheafOfModules.unit X.ringCatSheaf)
    Equiv.ulift.symm fun _ ↦ Iso.refl _

/-- The stalks of the coproduct of `r` copies of the structure sheaf are finite free. -/
theorem freeAndFinite_stalk_coproductUnit {X : Scheme.{u}} (r : ℕ) (x : X) :
    Module.Free (X.presheaf.stalk x)
        ((∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf :
          X.Modules).presheaf.stalk x) ∧
      Module.Finite (X.presheaf.stalk x)
        ((∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf :
          X.Modules).presheaf.stalk x) := by
  have hfree : DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf)
      (SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r))) :=
    DCAG.FiniteLocallyFree.instIsFiniteLocallyFreeFree.{u, u, u} _
  have : DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf)
      (∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree.of_iso.{u, u, u}
      (R := X.ringCatSheaf)
      (M := SheafOfModules.free.{u} (R := X.ringCatSheaf) (ULift.{u} (Fin r)))
      (N := (∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf : X.Modules))
      (coproductUnitIsoFree r).symm
  have := isFiniteLocallyFree_of_finiteLocallyFree
    (∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf : X.Modules)
  exact freeAndFinite_stalk_of_isFiniteLocallyFree _ x

/-- The stalks of the coproduct of `r` copies of the structure sheaf are free. -/
theorem free_stalk_coproductUnit {X : Scheme.{u}} (r : ℕ) (x : X) :
    Module.Free (X.presheaf.stalk x)
      ((∐ fun _ : Fin r ↦ SheafOfModules.unit X.ringCatSheaf :
        X.Modules).presheaf.stalk x) :=
  (freeAndFinite_stalk_coproductUnit r x).1

end DCAG.StalkFreeBridge
