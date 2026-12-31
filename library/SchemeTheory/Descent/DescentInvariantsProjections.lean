/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentInvariantsProjections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Modules.AlgebraDescentFromPushout
public import SchemeTheory.Varieties.Geometric.BaseChangeTower

/-!
# The two projections of `Spec C ×[Spec C₀] Spec C` for the invariants of a descent datum

Let $R \to A$ be a ring map, $C$ an $A$-algebra with a transition isomorphism over $A \otimes_R A$,
and $C_0 \subseteq C$ the $R$-subalgebra of invariants. If $C = A \otimes_R C_0$, then
$A \otimes_R C$ is $C \otimes_{C_0} C$, and its two coprojections are the two maps from $C$ given by
the transition isomorphism.

## Main results

* `ModuleCat.isPushout_descentInvariants_transition`: this statement.
* `ModuleCat.isPullback_specMap_descentInvariants`: the same for the spectra.
* `ModuleCat.preimage_pullback_eq_of_preimage_specMap_eq`: a subset of `Spec C` whose preimages
  under the two maps agree has equal preimages under the two projections of
  `Spec C ×[Spec C₀] Spec C`.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 03N0](https://stacks.math.columbia.edu/tag/03N0)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct AlgebraicGeometry

universe u

namespace ModuleCat

variable {R A C : Type u} [CommRing R] [CommRing A] [CommRing C] [Algebra R A] [Algebra A C]
    [Algebra R C] [IsScalarTower R A C] {P Q : CommRingCat.{u}}
    {iC : CommRingCat.of C ⟶ P} {iA : CommRingCat.of A ⟶ P}
    {kA : CommRingCat.of A ⟶ Q} {kC : CommRingCat.of C ⟶ Q}

variable (hP : IsPushout (CommRingCat.ofHom (algebraMap R C))
      (CommRingCat.ofHom (algebraMap R A)) iC iA)
    (hQ : IsPushout (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap R C)) kA kC)
    (Φ : P ≅ Q)
    (h1 : CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA)
    (h2 : iA ≫ Φ.hom = CommRingCat.ofHom (algebraMap A C) ≫ kC)

include h1 h2 in
/-- The two maps from `C` agree on the subalgebra of invariants. -/
lemma descentInvariants_comp_transition :
    CommRingCat.ofHom
          (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C) ≫
        iC ≫ Φ.hom =
      CommRingCat.ofHom
          (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C) ≫
        kC := by
  ext c
  have hc := c.2
  rw [mem_descentInvariants_iff] at hc
  have hu := algebraUnitTransition_algebraTransitionOfPushout hP hQ Φ h1 h2 (c : C)
  rw [algebraUnitTransition_apply] at hu
  rw [hc] at hu
  have hk := congrArg (CommRingCat.tensorProductIsoOfIsPushout hQ).hom.hom hu
  rw [CommRingCat.tensorProductIsoOfIsPushout_hom_one_tmul] at hk
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, CommRingCat.hom_ofHom]
  have hid : (CommRingCat.tensorProductIsoOfIsPushout hQ).hom.hom
        ((CommRingCat.tensorProductIsoOfIsPushout hQ).inv.hom (Φ.hom.hom (iC.hom (c : C)))) =
      Φ.hom.hom (iC.hom (c : C)) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (CommRingCat.tensorProductIsoOfIsPushout hQ).inv_hom_id) _
  exact (hk.trans hid).symm

include h1 h2 in
/-- If `C` is the base change of the subalgebra `C₀` of invariants along `R → A`, then `Q` is the
pushout of `C₀ → C` along itself, with coprojections `iC ≫ Φ.hom` and `kC`. -/
lemma isPushout_descentInvariants_transition
    (hpo : Algebra.IsPushout R A
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C) :
    IsPushout
      (CommRingCat.ofHom
        (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C))
      (CommRingCat.ofHom
        (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C))
      (iC ≫ Φ.hom) kC := by
  have sq1 := CommRingCat.isPushout_iff_isPushout.mpr hpo
  refine (IsPushout.paste_vert_iff sq1
    (descentInvariants_comp_transition hP hQ Φ h1 h2)).mp ?_
  rw [show CommRingCat.ofHom
        (algebraMap R (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2))) ≫
      CommRingCat.ofHom
        (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C) =
      CommRingCat.ofHom (algebraMap R C) from by
    rw [← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (IsScalarTower.algebraMap_eq R _ C).symm]
  rw [show CommRingCat.ofHom (algebraMap A C) ≫ iC ≫ Φ.hom = kA from h1]
  exact hQ

include h1 h2 in
/-- If `C` is the base change of the subalgebra `C₀` of invariants along `R → A`, then `Spec Q` is
`Spec C ×[Spec C₀] Spec C`, with projections `Spec.map (iC ≫ Φ.hom)` and `Spec.map kC`. -/
theorem isPullback_specMap_descentInvariants
    (hpo : Algebra.IsPushout R A
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C) :
    IsPullback (Spec.map (iC ≫ Φ.hom)) (Spec.map kC)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)))
      (Spec.map (CommRingCat.ofHom
        (algebraMap (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _
    (isPushout_descentInvariants_transition hP hQ Φ h1 h2 hpo)

include h1 h2 in
/-- Let `C` be the base change of the subalgebra `C₀` of invariants along `R → A`. A subset of
`Spec C` whose preimages under `Spec.map (iC ≫ Φ.hom)` and `Spec.map kC` agree has equal preimages
under the two projections of `Spec C ×[Spec C₀] Spec C`. -/
theorem preimage_pullback_eq_of_preimage_specMap_eq
    (hpo : Algebra.IsPushout R A
      (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)
    (W' : Set (Spec (CommRingCat.of C)))
    (hW : (Spec.map (iC ≫ Φ.hom)).base ⁻¹' W' = (Spec.map kC).base ⁻¹' W') :
    (pullback.fst
          (Spec.map (CommRingCat.ofHom (algebraMap
            (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)))
          (Spec.map (CommRingCat.ofHom (algebraMap
            (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)))).base ⁻¹'
        W' =
      (pullback.snd
          (Spec.map (CommRingCat.ofHom (algebraMap
            (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)))
          (Spec.map (CommRingCat.ofHom (algebraMap
            (descentInvariants R A C (algebraTransitionOfPushout hP hQ Φ h1 h2)) C)))).base ⁻¹'
        W' := by
  have hpb := isPullback_specMap_descentInvariants hP hQ Φ h1 h2 hpo
  have hsurj := AlgebraicGeometry.surjective_hom_base_of_iso hpb.isoPullback
  refine hsurj.preimage_injective ?_
  refine Eq.trans
    (congrArg (fun m : _ ⟶ Spec (CommRingCat.of C) ↦ (m.base ⁻¹' W' : Set _))
      hpb.isoPullback_hom_fst) (hW.trans ?_)
  exact (congrArg (fun m : _ ⟶ Spec (CommRingCat.of C) ↦ (m.base ⁻¹' W' : Set _))
    hpb.isoPullback_hom_snd).symm

end ModuleCat
