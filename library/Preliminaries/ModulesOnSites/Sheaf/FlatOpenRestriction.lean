/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatOpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.CommRingCat
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Preliminaries.SheavesOfModules.TensorExactness
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.Divisors.AssociatedPoints
public import Std.Tactic.BVDecide.Normalize.Prop
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk

/-!
# Flat sheaves of modules on an open subspace

## References

* [Stacks Project, Tag 05NE](https://stacks.math.columbia.edu/tag/05NE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.SheafOfModules

/-- A flat `S`-module is flat over `R` for an isomorphism `R ≅ S`. -/
theorem isFlat_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    {M : Type u} [AddCommGroup M] [Module R M] [Module S M] [hM : Module.Flat S M]
    (e : R ≃+* S) (hsmul : ∀ (r : R) (m : M), r • m = e r • m) :
    Module.Flat R M := by
  let _inst : Algebra R S := e.toRingHom.toAlgebra
  have hmap : ∀ r : R, algebraMap R S r = e r := fun _ ↦ rfl
  have _hst : IsScalarTower R S M := by
    refine ⟨fun r s m ↦ ?_⟩
    rw [Algebra.smul_def, hmap, hsmul r (s • m), smul_smul]
  have _hRS : Module.Flat R S :=
    Module.Flat.of_linearEquiv
      { toFun := e.symm
        map_add' := fun x y ↦ map_add e.symm x y
        map_smul' := fun r s ↦ by
          change e.symm (r • s) = r * e.symm s
          rw [Algebra.smul_def, hmap, map_mul, e.symm_apply_apply]
        invFun := e
        left_inv := fun s ↦ e.apply_symm_apply s
        right_inv := fun r ↦ e.symm_apply_apply r }
  exact Module.Flat.trans R S M

/-- The restriction of a sheaf of commutative rings to an open subspace. -/
noncomputable def commRingRestrict {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) :
    Sheaf (Opens.grothendieckTopology (TopCat.of (U : Type u))) CommRingCat.{u} :=
  ((LocallyFreeRank.inclF X U).sheafPushforwardContinuous CommRingCat.{u}
    (Opens.grothendieckTopology (TopCat.of (U : Type u)))
    (Opens.grothendieckTopology X)).obj O

/-- The stalk of `M|_U` as a module over the stalk of `O|_U`. -/
noncomputable instance instModuleStalkRestrictModComm {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (M : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)) (y : (U : Type u)) :
    Module (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (commRingRestrict U O).obj y))
      (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
        (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val.presheaf y)) :=
  LocallyFreeRank.instModuleStalkF (TopCat.of (U : Type u)) (commRingRestrict U O)
    (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M) y

/-- The stalk of `M` at a point of `U` as a module over the stalk of `O|_U`. -/
noncomputable instance instModuleStalkRestrictStalkRing {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (M : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)) (x : X) (hU : x ∈ U) :
    Module (LocallyFreeRank.restrictStalkRing X O x U hU)
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
  Module.compHom _ (LocallyFreeRank.restrictStalkRingEquiv X O x hU).toRingHom

/-- The two stalks of `O|_U` at a point of `U`, of rings and of commutative rings, are isomorphic.
-/
noncomputable def restrictCommStalkRingEquiv {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}) (x : X) (hU : x ∈ U) :
    LocallyFreeRank.restrictStalkRing X O x U hU ≃+*
      ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u}) (commRingRestrict U O).obj
        (⟨x, hU⟩ : (U : Type u))) :=
  SemilinearStalk.commStalkRingEquiv (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u))

/-- `restrictCommStalkRingEquiv` respects the actions on the stalk of `M|_U`. -/
theorem restrictCommStalkRingEquiv_smul {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (M : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O)) (x : X) (hU : x ∈ U)
    (s : LocallyFreeRank.restrictStalkRing X O x U hU)
    (n : ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
      (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val.presheaf
      (⟨x, hU⟩ : (U : Type u)))) :
    restrictCommStalkRingEquiv U O x hU s • n = s • n :=
  SemilinearStalk.comm_smul_eq (commRingRestrict U O).obj
    (⟨x, hU⟩ : (U : Type u))
    (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val s n

/-- The stalks of the restriction of a flat sheaf of modules to an open subspace are flat. -/
private theorem flat_stalk_restrictMod {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (M : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O))
    (hM : IsFlat.{u, u, u, u} (O := O) M) (x : X) (hU : x ∈ U) :
    Module.Flat (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
        (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u))))
      (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
        (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val.presheaf
        (⟨x, hU⟩ : (U : Type u)))) := by
  let e := (restrictCommStalkRingEquiv U O x hU).symm.trans
    (LocallyFreeRank.restrictStalkRingEquiv X O x (U := U) hU)
  let instMx : Module (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
        (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u))))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
    Module.compHom _ e.toRingHom
  have _hflat : Module.Flat (ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
        (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u))))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
    isFlat_of_ringEquiv (hM := (isFlat_iff_stalk_flat O M).1 hM x) e (fun _ _ ↦ rfl)
  obtain ⟨eL⟩ :=
    LocallyFreeRank.Trivialization.stalk_restrictMod_linearEquiv X O M x (U := U) hU
  let eA : (ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
        (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val.presheaf
        (⟨x, hU⟩ : (U : Type u)))) ≃+
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
    { eL.toEquiv with map_add' := eL.map_add' }
  have hsm : ∀ (r : ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
        (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u))))
      (n : ToType (TopCat.Presheaf.stalk (X := TopCat.of (U : Type u))
        (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M).val.presheaf
        (⟨x, hU⟩ : (U : Type u)))),
      eA (r • n) = r • eA n := fun r n ↦ by
    have h₁ : r • n = (restrictCommStalkRingEquiv U O x hU).symm r • n := by
      rw [← restrictCommStalkRingEquiv_smul U O M x hU
        ((restrictCommStalkRingEquiv U O x hU).symm r) n, RingEquiv.apply_symm_apply]
    rw [h₁]
    exact eL.map_smul' _ n
  exact Module.Flat.of_linearEquiv
    (eA.toLinearEquiv (R := ToType (TopCat.Presheaf.stalk (C := CommRingCat.{u})
      (commRingRestrict U O).obj (⟨x, hU⟩ : (U : Type u)))) hsm)

/-- The restriction of a flat sheaf of modules to an open subspace is flat. -/
theorem isFlat_restrictMod {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
    (M : _root_.SheafOfModules.{u} (LocallyFreeRank.toRingSheaf X O))
    (hM : IsFlat.{u, u, u, u} (O := O) M) :
    IsFlat.{u, u, u, u} (O := commRingRestrict U O)
      (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M) :=
  (isFlat_iff_stalk_flat (commRingRestrict U O)
    (LocallyFreeRank.restrictMod X U (LocallyFreeRank.toRingSheaf X O) M)).2
      fun y ↦ flat_stalk_restrictMod U O M hM y.1 y.2

end AlgebraicGeometry.SheafOfModules
