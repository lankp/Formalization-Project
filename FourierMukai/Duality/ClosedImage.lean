/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Duality.ProperShriek

/-!
# The isomorphism `j^× ≅ Lj^*` of an open immersion with closed image, and the trace

For an open immersion `j : U ⟶ X` with closed image, `Lj^*` is a right adjoint of `Rj_*` as well as
a left adjoint.  This file compares the two adjunctions and characterizes the resulting isomorphism
`j^× ≅ Lj^*` by the trace `Rj_*j^× ⟶ 1`.

## Main results

* `FourierMukai.Duality.pull_map_pushPullAdj_counit_app`: `Lj^*` of the counit of
  `Rj_* ⊣ Lj^*` is the counit of `Lj^* ⊣ Rj_*`.
* `FourierMukai.Duality.counit_app_comp_upperTimesIsoPullQc_hom_app`: the isomorphism
  `j^× ≅ Lj^*` and the trace.
* `FourierMukai.Duality.eq_upperTimesIsoPullQc`: that relation determines the isomorphism.

## References

* [GL26, Lemma 2.21]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- The counit `Rj_*Lj^*E ⟶ E` of `Rj_* ⊣ Lj^*` is a section of the unit `E ⟶ Rj_*Lj^*E` of
`Lj^* ⊣ Rj_*`, for an open immersion `j` with closed image. -/
theorem pushPullAdj_counit_app_comp_unit_app (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) (E : D B S hS X) :
    (pushPullAdj j hj hcl).counit.app E ≫ (pullPushAdj j).unit.app E = 𝟙 _ := by
  have h : (pushPullAdj j hj hcl).counit.app E =
      ((pushPullAdj j hj hcl).homEquiv _ _).symm (𝟙 ((pull j).obj E)) := by
    rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [h, pushPullAdj, Adjunction.mkOfHomEquiv_homEquiv]
  exact (Equiv.ofBijective_apply_symm_apply _ (bijective_comp_unit j hj hcl _ E) _).trans
    ((push j).map_id _)

/-- `Lj^*` of the counit of `Rj_* ⊣ Lj^*` is the counit of `Lj^* ⊣ Rj_*` at `Lj^*E`, for an open
immersion `j` with closed image. -/
theorem pull_map_pushPullAdj_counit_app (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) (E : D B S hS X) :
    (pull j).map ((pushPullAdj j hj hcl).counit.app E) =
      (pullPushAdj j).counit.app ((pull j).obj E) := by
  have h := congrArg (pull j).map (pushPullAdj_counit_app_comp_unit_app j hj hcl E)
  rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h
  refine (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·)
    ((pullPushAdj j).left_triangle_components E)).symm.trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.id_comp _))

/-- **`j^× ≅ Lj^*` and the trace**: for an open immersion `j` with closed image, the isomorphism
`e : j^× ≅ Lj^*` satisfies `e_G ∘ c = Lj^*(tr_G)`, for the counit `c : Lj^*Rj_*j^×G ⟶ j^×G` of
`Lj^* ⊣ Rj_*` and the trace `tr_G : Rj_*j^×G ⟶ G`.  As `c` is invertible, this determines `e`. -/
theorem counit_app_comp_upperTimesIsoPullQc_hom_app (hjq : IsQcqsHom hZ j)
    (hj : IsOpenImmersion B S hS j.hom) (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (G : (Dqc X).FullSubcategory) :
    (pullPushAdj j).counit.app ((upperTimes j hjq).obj G).obj ≫
        ((upperTimesIsoPullQc j hjq hj hcl).hom.app G).hom =
      (pull j).map ((upperTimesAdj j hjq).counit.app G).hom := by
  have h := congrArg InducedCategory.Hom.hom (Adjunction.rightAdjointUniq_hom_app_counit
    (upperTimesAdj j hjq) (pushQcPullQcAdj j hj hcl hjq.qc hjq.qs) G)
  have h' : ((pushQcPullQcAdj j hj hcl hjq.qc hjq.qs).counit.app G).hom =
      (pushPullAdj j hj hcl).counit.app G.obj :=
    ((pushPullAdj j hj hcl).map_restrictFullyFaithful_counit_app (Dqc U).fullyFaithfulι
      (Dqc X).fullyFaithfulι _ _ G).trans ((Category.id_comp _).trans
        ((congrArg (· ≫ _) ((push j).map_id _)).trans (Category.id_comp _)))
  rw [← h]
  change _ = (pull j).map ((push j).map ((upperTimesIsoPullQc j hjq hj hcl).hom.app G).hom ≫ _)
  rw [h']
  exact ((pullPushAdj j).counit.naturality ((upperTimesIsoPullQc j hjq hj hcl).hom.app G).hom).symm
    |>.trans ((congrArg (_ ≫ ·) (pull_map_pushPullAdj_counit_app j hj hcl G.obj)).symm.trans
      ((pull j).map_comp _ _).symm)

/-- The isomorphism `j^× ≅ Lj^*` of an open immersion `j` with closed image is the only one with
`e_G ∘ c = Lj^*(tr_G)` (`counit_app_comp_upperTimesIsoPullQc_hom_app`): `c` is invertible, because
`Rj_*` is fully faithful. -/
theorem eq_upperTimesIsoPullQc (hjq : IsQcqsHom hZ j) (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) (e : upperTimes j hjq ≅ pullQc j)
    (he : ∀ G, (pullPushAdj j).counit.app ((upperTimes j hjq).obj G).obj ≫ (e.hom.app G).hom =
      (pull j).map ((upperTimesAdj j hjq).counit.app G).hom) :
    e = upperTimesIsoPullQc j hjq hj hcl := by
  have := (WeakApproximability.pushFullyFaithful j hj).full
  have := (WeakApproximability.pushFullyFaithful j hj).faithful
  refine Iso.ext (NatTrans.ext (funext fun G ↦ ObjectProperty.hom_ext _ ?_))
  have hc : IsIso ((pullPushAdj j).counit.app ((upperTimes j hjq).obj G).obj) := inferInstance
  have h := (he G).trans (counit_app_comp_upperTimesIsoPullQc_hom_app j hjq hj hcl G).symm
  exact (@asIso _ _ _ _ _ hc).cancel_iso_hom_left _ _ |>.1 h

end FourierMukai.Duality
