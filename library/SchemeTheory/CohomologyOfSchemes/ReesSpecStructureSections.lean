/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesSpecStructureSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and proofs.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapLocallySurjective
public import SchemeTheory.ConstructionsOfSchemes.AlgebraPullbackQcoh.Basic

/-!
# The relative spectrum of the Rees algebra as a closed subscheme

Let `X` be a scheme over `Spec A`, `I` an ideal of `A` with Rees algebra `B`, and `X'` the relative
spectrum of `⨁ₙ (I 𝒪_X)ⁿ`.  The surjection from the inverse image of the algebra `B` to
`⨁ₙ (I 𝒪_X)ⁿ` defines a closed immersion `X' ⟶ Spec B ×_{Spec A} X`.

## Main definitions

* `reesPullbackAlgebra`, `reesPullbackAlgebraIso`: the inverse image of the algebra `B` on `X`.
* `reesClosedImmersion`: the closed immersion.

## Main results

* `isClosedImmersion_reesClosedImmersion`: it is a closed immersion.
* `appTop_reesSpecStructure`: the homomorphism from `B` to the functions on `X'`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01S8, 01SA, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology
open scoped DirectSum

universe u

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- The morphism `Spec B ⟶ Spec A` is affine. -/
instance isAffineHom_reesSpecToBase : AlgebraicGeometry.IsAffineHom (reesSpecToBase I) :=
  inferInstance

/-- The projection `Spec B ×_{Spec A} X ⟶ X` is affine. -/
instance isAffineHom_pullbackSnd_reesSpecToBase :
    AlgebraicGeometry.IsAffineHom
      (pullback.snd (Over.mk (reesSpecToBase I)).hom X.hom) :=
  isAffineHom_pullback_hom X.hom (reesSpecToBase I)

/-- The inverse image on `X` of the algebra `B` over `Spec A`. -/
abbrev reesPullbackAlgebra : AlgebraSheaf X.left :=
  (algebraPullback X.hom).obj (specReesAlgebraSheaf I)

/-- The inverse image of `B` is the direct image of the structure sheaf of `Spec B ×_{Spec A} X`. -/
def reesPullbackAlgebraIso :
    reesPullbackAlgebra I X ≅
      pushforwardAlgebra ((Over.pullback X.hom).obj (Over.mk (reesSpecToBase I))).hom :=
  haveI := isIso_baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))
  (algebraPullback X.hom).mapIso (specReesAlgebraSheafIso I) ≪≫
    asIso (baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I)))

/-- The base change homomorphism, followed by the inverse of the isomorphism above, is the inverse
image of the isomorphism over `Spec A`. -/
theorem baseChangeAlgebraHom_comp_reesPullbackAlgebraIso_inv :
    baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I)) ≫ (reesPullbackAlgebraIso I X).inv =
      (algebraPullback X.hom).map (specReesAlgebraSheafIso I).inv :=
  have := isIso_baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))
  Iso.hom_inv_id_assoc (asIso (baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))))
    ((algebraPullback X.hom).mapIso (specReesAlgebraSheafIso I)).inv

/-- The scheme `Spec B ×_{Spec A} X` is the relative spectrum of the inverse image of `B`. -/
def reesPullbackRelativeSpecIso :
    ((Over.pullback X.hom).obj (Over.mk (reesSpecToBase I)) : Over X.left) ≅
      Over.mk (relativeSpecToBase (reesPullbackAlgebra I X)) :=
  relativeSpecOverIsoOfAlgebraIso _ (reesPullbackAlgebra I X)
    (reesPullbackAlgebraIso I X).symm

/-- The morphism `X' ⟶ Spec B ×_{Spec A} X` over `X`. -/
def reesClosedImmersionOver :
    (Over.mk (relativeSpecToBase (reesAlgebraSheaf (baseIdealSheaf A I X.hom))) : Over X.left) ⟶
      (Over.pullback X.hom).obj (Over.mk (reesSpecToBase I)) :=
  relativeSpecMapOfAlgebraHom (reesPullbackAlgebra I X)
      (reesAlgebraSheaf (baseIdealSheaf A I X.hom)) (baseReesComapPullbackHom I X) ≫
    (reesPullbackRelativeSpecIso I X).inv

/-- The morphism `X' ⟶ Spec B ×_{Spec A} X`. -/
def reesClosedImmersion : (reesRelativeSpec I X).left ⟶ pullback (reesSpecToBase I) X.hom :=
  (reesClosedImmersionOver I X).left

/-- The morphism `X' ⟶ Spec B ×_{Spec A} X` is a closed immersion. -/
theorem isClosedImmersion_reesClosedImmersion :
    AlgebraicGeometry.IsClosedImmersion (reesClosedImmersion I X) :=
  have hci := DCAG.RelativeSpecClosedImmersion.isClosedImmersion_relativeSpecMapOfAlgebraHom
    (reesPullbackAlgebra I X) (reesAlgebraSheaf (baseIdealSheaf A I X.hom))
    (baseReesComapPullbackHom I X) (isLocallySurjective_baseReesComapPullbackHom I X)
  have : IsIso (reesPullbackRelativeSpecIso I X).inv.left :=
    show IsIso ((Over.forget X.left).map (reesPullbackRelativeSpecIso I X).inv) from
      inferInstance
  @AlgebraicGeometry.IsClosedImmersion.comp _ _ _ _ _ hci inferInstance

/-- The inverse of the isomorphism with the relative spectrum is the morphism given by the
isomorphism of algebras. -/
theorem reesPullbackRelativeSpecIso_inv :
    (reesPullbackRelativeSpecIso I X).inv =
      fromRelativeSpecOfAlgebraIso _ (reesPullbackAlgebra I X)
        (reesPullbackAlgebraIso I X).symm :=
  rfl

attribute [local irreducible] reesPullbackAlgebraIso reesPullbackRelativeSpecIso

/-- The algebra map of the closed immersion, split at its two factors. -/
theorem pushforwardAlgebraMap_reesClosedImmersionOver_comp :
    pushforwardAlgebraMap (reesClosedImmersionOver I X) =
      pushforwardAlgebraMap ((reesPullbackRelativeSpecIso I X).inv) ≫
        pushforwardAlgebraMap (relativeSpecMapOfAlgebraHom (reesPullbackAlgebra I X)
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom)) (baseReesComapPullbackHom I X)) :=
  pushforwardAlgebraMap_comp _ _

/-- The algebra map of the comparison with the relative spectrum of `f^* B̃`. -/
theorem pushforwardAlgebraMap_reesPullbackRelativeSpecIso_inv :
    pushforwardAlgebraMap ((reesPullbackRelativeSpecIso I X).inv) =
      (reesPullbackAlgebraIso I X).symm.hom ≫
        (pushforwardAlgebraIso (reesPullbackAlgebra I X)).inv :=
  (congrArg (fun u ↦ pushforwardAlgebraMap u) (reesPullbackRelativeSpecIso_inv I X)).trans
    (pushforwardAlgebraMap_fromRelativeSpecOfAlgebraIso _ (reesPullbackAlgebra I X)
      (reesPullbackAlgebraIso I X).symm)

/-- The algebra map of the relative spectrum of `ψ` is `ψ`. -/
theorem pushforwardAlgebraMap_relativeSpecMap_baseReesComapPullbackHom :
    pushforwardAlgebraMap (relativeSpecMapOfAlgebraHom (reesPullbackAlgebra I X)
        (reesAlgebraSheaf (baseIdealSheaf A I X.hom)) (baseReesComapPullbackHom I X)) =
      (pushforwardAlgebraIso (reesPullbackAlgebra I X)).hom ≫
        baseReesComapPullbackHom I X ≫
        (pushforwardAlgebraIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv :=
  pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom _ _ _

/-- The homomorphism of algebras of the closed immersion is the surjection to `⨁ₙ (I 𝒪_X)ⁿ`. -/
theorem pushforwardAlgebraMap_reesClosedImmersionOver :
    pushforwardAlgebraMap (reesClosedImmersionOver I X) =
      (reesPullbackAlgebraIso I X).inv ≫ baseReesComapPullbackHom I X ≫
        (pushforwardAlgebraIso (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv := by
  rw [pushforwardAlgebraMap_reesClosedImmersionOver_comp,
    pushforwardAlgebraMap_reesPullbackRelativeSpecIso_inv,
    pushforwardAlgebraMap_relativeSpecMap_baseReesComapPullbackHom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- The ring map of the closed immersion on global sections is the `⊤`-component of its algebra
map. -/
theorem appTop_reesClosedImmersion :
    (pushforwardAlgebraMap (reesClosedImmersionOver I X)).right.hom.app (op ⊤) =
      (reesClosedImmersion I X).appTop := by
  rw [pushforwardAlgebraMap_app (reesClosedImmersionOver I X) ⊤
    (preimage_le_preimage_preimage _ _)]
  exact (reesClosedImmersion I X).appLE_eq_app

/-- The homomorphism of algebras of the projection to `Spec B` corresponds to the base change
homomorphism. -/
theorem homEquiv_baseChangeAlgebraHom :
    pushforwardAlgebraMap (baseChangeProjection X.hom (Over.mk (reesSpecToBase I))) =
      (algebraPullbackPushforwardAdjunction X.hom).homEquiv _ _
        (baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))) :=
  (((algebraPullbackPushforwardAdjunction X.hom).homEquiv
      (pushforwardAlgebra (Over.mk (reesSpecToBase I)).hom)
      (pushforwardAlgebra
        ((Over.pullback X.hom).obj (Over.mk (reesSpecToBase I))).hom)).apply_symm_apply
    (pushforwardAlgebraMap (baseChangeProjection X.hom (Over.mk (reesSpecToBase I))))).symm

/-- The ring map of the projection `Spec(B) ×_{Spec A} X ⟶ Spec B` on global sections: the
unit of the algebra-pullback adjunction, followed by the base-change comparison. -/
theorem appTop_pullbackFst :
    (pullback.fst (Over.mk (reesSpecToBase I)).hom X.hom).appTop =
      ((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (pushforwardAlgebra (Over.mk (reesSpecToBase I)).hom)).right.hom.app (op ⊤) ≫
        (baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))).right.hom.app (op ⊤) := by
  rw [← pushforwardAlgebraMap_baseChangeProjection_app_top X.hom (Over.mk (reesSpecToBase I)),
    homEquiv_baseChangeAlgebraHom, Adjunction.homEquiv_unit]
  rfl

/-- The ring map of the closed immersion on global sections is `ψ`, between the two
identifications. -/
theorem appTop_reesClosedImmersion_eq :
    (reesClosedImmersion I X).appTop =
      (reesPullbackAlgebraIso I X).inv.right.hom.app (op ⊤) ≫
        (baseReesComapPullbackHom I X).right.hom.app (op ⊤) ≫
        (pushforwardAlgebraIso
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.right.hom.app (op ⊤) := by
  exact (appTop_reesClosedImmersion I X).symm.trans <|
    congrArg (fun φ ↦ φ.right.hom.app (op ⊤)) (pushforwardAlgebraMap_reesClosedImmersionOver I X)

/-- The unit of the inverse image of algebras is natural, on global sections. -/
theorem unit_app_top_naturality :
    ((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (pushforwardAlgebra (Over.mk (reesSpecToBase I)).hom)).right.hom.app (op ⊤) ≫
        ((algebraPullback X.hom).map (specReesAlgebraSheafIso I).inv).right.hom.app (op ⊤) =
      (specReesAlgebraSheafIso I).inv.right.hom.app (op ⊤) ≫
        ((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (specReesAlgebraSheaf I)).right.hom.app (op ⊤) :=
  congrArg (fun φ ↦ φ.right.hom.app (op ⊤))
    ((algebraPullbackPushforwardAdjunction X.hom).unit.naturality
      (specReesAlgebraSheafIso I).inv).symm

/-- An identity for composites of morphisms. -/
private theorem comp_rearrange {C : Type*} [Category C] {w x y z t v : C}
    (u : w ⟶ x) (bc : x ⟶ y) (pinv : y ⟶ z) (au : x ⟶ z) (sinv : w ⟶ v) (uf : v ⟶ z)
    (rest : z ⟶ t) (h1 : bc ≫ pinv = au) (h2 : u ≫ au = sinv ≫ uf) :
    (u ≫ bc) ≫ (pinv ≫ rest) = sinv ≫ uf ≫ rest := by
  rw [← Category.assoc sinv uf rest, ← h2, ← h1]
  simp only [Category.assoc]

/-- On global sections, the homomorphism of `X' ⟶ Spec B` is the unit of the inverse image, followed
by the surjection to `⨁ₙ (I 𝒪_X)ⁿ`. -/
theorem appTop_reesSpecStructure :
    (reesClosedImmersion I X ≫
        pullback.fst (Over.mk (reesSpecToBase I)).hom X.hom).appTop =
      (specReesAlgebraSheafIso I).inv.right.hom.app (op ⊤) ≫
        ((algebraPullbackPushforwardAdjunction X.hom).unit.app
          (specReesAlgebraSheaf I)).right.hom.app (op ⊤) ≫
        (baseReesComapPullbackHom I X).right.hom.app (op ⊤) ≫
        (pushforwardAlgebraIso
          (reesAlgebraSheaf (baseIdealSheaf A I X.hom))).inv.right.hom.app (op ⊤) := by
  have h1 : (baseChangeAlgebraHom X.hom (Over.mk (reesSpecToBase I))).right.hom.app (op ⊤) ≫
      (reesPullbackAlgebraIso I X).inv.right.hom.app (op ⊤) =
      ((algebraPullback X.hom).map (specReesAlgebraSheafIso I).inv).right.hom.app (op ⊤) :=
    congrArg (fun φ ↦ φ.right.hom.app (op (⊤ : X.left.Opens)))
      (baseChangeAlgebraHom_comp_reesPullbackAlgebraIso_inv I X)
  rw [Scheme.Hom.comp_appTop, appTop_pullbackFst, appTop_reesClosedImmersion_eq]
  exact comp_rearrange _ _ _ _ _ _ _ h1 (unit_app_top_naturality I X)

end DCAG.Cohomology.FormalFunctions
