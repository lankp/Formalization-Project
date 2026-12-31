/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeSpecClosedImmersion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.RelativeSpecCriterion
public import SchemeTheory.PropertiesOfSchemes.FiniteFactorization.FromSubalgebra
public import SchemeTheory.PropertiesOfSchemes.SectionEpiAffine.AlgebraSheaf

/-!
# The relative spectrum of a surjection is a closed immersion

Let `φ : 𝓐 ⟶ 𝓑` be a morphism of quasi-coherent sheaves of algebras on `S` that is locally
surjective.  Then `Spec_S(𝓑) ⟶ Spec_S(𝓐)` is a closed immersion.

## Main results

* `DCAG.RelativeSpecClosedImmersion.surjective_app_relativeSpecMapOfAlgebraHom`: the morphism is
  surjective on sections over the preimage of an affine open of `S`.
* `DCAG.RelativeSpecClosedImmersion.isClosedImmersion_relativeSpecMapOfAlgebraHom`: it is a closed
  immersion.

## References

* [Stacks Project, Tag 01LX](https://stacks.math.columbia.edu/tag/01LX)
* [Stacks Project, Tag 01S8](https://stacks.math.columbia.edu/tag/01S8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.AffineAlgebraEquivalence
open DCAG.RelativeSpec (AlgebraSheaf)

universe u

namespace DCAG.RelativeSpecClosedImmersion

variable {S : Scheme.{u}} (A B : AlgebraSheaf S)
  [AlgebraSheaf.IsQuasicoherent A] [AlgebraSheaf.IsQuasicoherent B] (φ : A ⟶ B)

/-- The morphism `Spec_S(𝓑) ⟶ Spec_S(𝓐)` pulls the preimage of an open `U` of `S` back to the
preimage of `U`. -/
theorem preimage_relativeSpecMapOfAlgebraHom (U : S.Opens) :
    (relativeSpecMapOfAlgebraHom A B φ).left ⁻¹ᵁ (relativeSpecToBase A ⁻¹ᵁ U) =
      relativeSpecToBase B ⁻¹ᵁ U :=
  congrArg (fun g : relativeSpec B ⟶ S ↦ g ⁻¹ᵁ U)
    (Over.w (relativeSpecMapOfAlgebraHom A B φ))

/-- A morphism is surjective on sections over `P` if it is so as a map to the sections over an open
equal to the preimage of `P`. -/
theorem surjective_app_of_surjective_appLE {X Y : Scheme.{u}} (h : X ⟶ Y) {P : Y.Opens}
    {W : X.Opens} (hW : h ⁻¹ᵁ P = W) (e : W ≤ h ⁻¹ᵁ P)
    (hs : Function.Surjective (h.appLE P W e)) : Function.Surjective (h.app P) := by
  subst hW
  rwa [Scheme.Hom.appLE_eq_app] at hs

/-- An isomorphism of sheaves of algebras is surjective on sections. -/
theorem surjective_app_of_algebraIso {A' B' : AlgebraSheaf S} (e : A' ≅ B') (U : (Opens ↥S)ᵒᵖ) :
    Function.Surjective (e.hom.right.hom.app U) := fun y ↦
  ⟨e.inv.right.hom.app U y,
    congrFun (congrArg (fun f : B' ⟶ B' ↦ ((f.right.hom.app U).hom : _ → _)) e.inv_hom_id) y⟩

/-- If `φ` is locally surjective, `Spec_S(𝓑) ⟶ Spec_S(𝓐)` is surjective on sections over the
preimage of an affine open of `S`. -/
theorem surjective_app_relativeSpecMapOfAlgebraHom
    (hφ : CategoryTheory.Sheaf.IsLocallySurjective φ.right) {U : S.Opens} (hU : IsAffineOpen U) :
    Function.Surjective ((relativeSpecMapOfAlgebraHom A B φ).left.app
      (relativeSpecToBase A ⁻¹ᵁ U)) := by
  have hφU : Function.Surjective (φ.right.hom.app (op U)) :=
    DCAG.SectionEpiAffine.surjective_sections_of_isLocallySurjective φ
      ‹AlgebraSheaf.IsQuasicoherent A› ‹AlgebraSheaf.IsQuasicoherent B› hφ U hU
  have key : Function.Surjective
      ((pushforwardAlgebraMap (relativeSpecMapOfAlgebraHom A B φ)).right.hom.app (op U)) := by
    rw [pushforwardAlgebraMap_relativeSpecMapOfAlgebraHom]
    exact DCAG.FiniteFactorization.surjective_comp
      (surjective_app_of_algebraIso (pushforwardAlgebraIso A) (op U))
      (DCAG.FiniteFactorization.surjective_comp hφU
        (surjective_app_of_algebraIso (pushforwardAlgebraIso B).symm (op U)))
  rw [pushforwardAlgebraMap_app (relativeSpecMapOfAlgebraHom A B φ) U
    (preimage_le_preimage_preimage (relativeSpecMapOfAlgebraHom A B φ) U)] at key
  exact surjective_app_of_surjective_appLE _ (preimage_relativeSpecMapOfAlgebraHom A B φ U) _ key

/-- If `φ : 𝓐 ⟶ 𝓑` is locally surjective, `Spec_S(𝓑) ⟶ Spec_S(𝓐)` is a closed immersion. -/
theorem isClosedImmersion_relativeSpecMapOfAlgebraHom
    (hφ : CategoryTheory.Sheaf.IsLocallySurjective φ.right) :
    IsClosedImmersion (relativeSpecMapOfAlgebraHom A B φ).left := by
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun U : S.affineOpens ↦ relativeSpecToBase A ⁻¹ᵁ (U : S.Opens))
    ((relativeSpecToBase A).iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun U ↦ ?_
  refine DCAG.FiniteFactorization.isClosedImmersion_morphismRestrict _ _
    (isAffineOpen_preimage_relativeSpecToBase A U) ?_
    (surjective_app_relativeSpecMapOfAlgebraHom A B φ hφ U.2)
  rw [preimage_relativeSpecMapOfAlgebraHom A B φ (U : S.Opens)]
  exact isAffineOpen_preimage_relativeSpecToBase B U

end DCAG.RelativeSpecClosedImmersion
