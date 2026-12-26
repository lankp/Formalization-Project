/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.AlgebraicGeometry.DerivedCohomologyGrowth
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic
import StacksFrontier.AlgebraicGeometry.TwistTensor.TensorPowCongrIntBidegree
import StacksFrontier.Topology.Sheaves.Cohomology.Extensions.ExtFromStructureSheaf

/-!
# Extensions between powers of an ample invertible module

Let `X` be a proper scheme over a Noetherian ring with an ample invertible module `𝓛`. By Serre
vanishing there is `d` such that `Hom(𝓛^a, 𝓛^b[n]) = 0` in `D(𝒪_X)` for `n ≠ 0` and `b - a ≥ d`.

## Main results

* `AlgebraicGeometry.exists_forall_subsingleton_hom_tensorPowModule_shift`: the statement above.

## References

* [Bal09, Lemmas 5.2 and 7.12]
* [Stacks Project, Tag 0B5T](https://stacks.math.columbia.edu/tag/0B5T)
-/

open CategoryTheory CategoryTheory.Limits
open Stacks.Ample

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- **Serre vanishing for extensions of powers of an ample module.** For `X` proper over a
Noetherian ring and `𝓛` ample there is a natural number `d` such that `Hom(𝓛^a, 𝓛^b[n]) = 0` for
all `n ≠ 0` and all integers `a`, `b` with `b - a ≥ d`. -/
theorem exists_forall_subsingleton_hom_tensorPowModule_shift {X : Scheme.{u}} {R : Type u}
    [CommRing R] [IsNoetherianRing R] (f : X ⟶ Spec (.of R)) [IsProper f] (L : X.Modules)
    [IsInvertibleModule X L] (hL : IsAmple X L) :
    ∃ d : ℕ, ∀ a b n : ℤ, d ≤ b - a → n ≠ 0 → Subsingleton
      ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L a) ⟶
        ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L b))⟦n⟧) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsCoherent (tensorPowModule X L 0) :=
    have h : IsInvertibleModule X (tensorPowModule X L 0) := inferInstance
    have := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry X.sheaf.obj
      X.ringCatSheaf.property _ h
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  obtain ⟨d, hd⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      f (tensorPowModule X L 0) L hL
  refine ⟨d, fun a b n hab hn ↦ ?_⟩
  rcases lt_or_ge n 0 with hneg | hnn
  · have h := DerivedCategory.TStructure.t.isGE_shift
      ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L b)) 0 n (-n) (by lia)
    exact subsingleton_of_forall_eq 0 fun g ↦
      DerivedCategory.TStructure.t.zero_of_isLE_of_isGE g 0 (-n) (by lia) inferInstance h
  lift n to ℕ using hnn
  let T := Scheme.Modules.tensorRight (tensorPowModule X L (-a))
  let F := T.mapDerivedCategory
  have : F.IsEquivalence := Stacks.Injectives.mapDerivedCategory_isEquivalence T
  let S := DerivedCategory.singleFunctor X.Modules 0
  obtain ⟨c, hc⟩ : ∃ c : ℕ, b + -a = c := ⟨(b - a).toNat, by lia⟩
  let eA : F.obj (S.obj (tensorPowModule X L a)) ≅ S.obj (SheafOfModules.unit X.ringCatSheaf) :=
    (T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ S.mapIso
      (Stacks.AlgebraicGeometry.TensorPowCongrInt.tensorPowModuleInvIsoRight X L a)
  let eB : F.obj ((S.obj (tensorPowModule X L b))⟦(n : ℤ)⟧) ≅
      (S.obj (tensorPowModule X L (c : ℤ)))⟦(n : ℤ)⟧ :=
    (F.commShiftIso (n : ℤ)).app _ ≪≫ (shiftFunctor _ (n : ℤ)).mapIso
      ((T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ S.mapIso
        (tensorPowModuleAddIso X L b (-a) ≪≫ eqToIso (by rw [hc])))
  have hz : IsZero (Hgroup X.ringCatSheaf ⊤ n (tensorPowModule X L (c : ℤ))) :=
    (hd c n (by lia) (by lia)).of_iso ((Hfunctor X.ringCatSheaf ⊤ n).mapIso
      (eqToIso (by rw [zero_add]) ≪≫
        (tensorPowModuleAddIso X L 0 c).symm))
  have h₀ : Subsingleton (S.obj (SheafOfModules.unit X.ringCatSheaf) ⟶
      (S.obj (tensorPowModule X L (c : ℤ)))⟦(n : ℤ)⟧) :=
    (Stacks.Cohomology.SpaceModules.derivedHomEquivCohomology X.ringCatSheaf
      (tensorPowModule X L (c : ℤ)) n).toEquiv.subsingleton_congr.2
        (AddCommGrpCat.isZero_iff_subsingleton.1 hz)
  exact ⟨fun x y ↦ F.map_injective ((cancel_mono eB.hom).1 ((cancel_epi eA.inv).1
    (h₀.elim _ _)))⟩

end AlgebraicGeometry
