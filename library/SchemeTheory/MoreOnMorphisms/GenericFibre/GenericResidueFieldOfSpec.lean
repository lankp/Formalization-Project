/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GenericResidueFieldOfSpec.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The residue field of an affine scheme at its generic point

For a domain `R`, the residue field of `Spec R` at the generic point is a field of fractions of `R`.

## Main definitions

* `AlgebraicGeometry.specResidueFieldAlgebra`: the `R`-algebra structure on the residue field of
  `Spec R` at a point.

## Main results

* `AlgebraicGeometry.isIso_residue_genericPoint`: the local ring of an integral scheme at its
  generic point is its own residue field.
* `AlgebraicGeometry.specMap_ΓSpecIso_inv_appTop_Γevaluation`: the canonical map `R ⟶ κ(x)` for a
  point `x` of a scheme over `Spec R`.
* `AlgebraicGeometry.isFractionRing_specResidueField_genericPoint`: the residue field at the generic
  point is a field of fractions.
* `AlgebraicGeometry.map_genericPoint_Spec_map`: an injective homomorphism of domains maps the
  generic point of the spectrum to the generic point.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- On an integral scheme the local ring at the generic point is a field, so the residue map there
is an isomorphism. -/
theorem isIso_residue_genericPoint (Z : Scheme.{u}) [IsIntegral Z] :
    IsIso (Z.residue (genericPoint Z)) := by
  have hinj : Function.Injective (Z.residue (genericPoint Z)).hom := by
    change Function.Injective (IsLocalRing.residue (Z.presheaf.stalk _))
    rw [RingHom.injective_iff_ker_eq_bot, IsLocalRing.ker_residue,
      IsLocalRing.maximalIdeal_eq_bot]
  exact ((RingEquiv.ofBijective (Z.residue (genericPoint Z)).hom
    ⟨hinj, Z.residue_surjective _⟩).toCommRingCatIso
      (R := Z.presheaf.stalk (genericPoint Z))
      (S := Z.residueField (genericPoint Z))).isIso_hom

/-- For a scheme `X` over `Spec R`, the canonical map of `R` into the residue field at a point `x`
corresponds to the canonical morphism `Spec κ(x) ⟶ X ⟶ Spec R`. -/
theorem specMap_ΓSpecIso_inv_appTop_Γevaluation {R : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec R) (x : X) :
    Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appTop ≫ X.Γevaluation x) =
      X.fromSpecResidueField x ≫ f := by
  have h : X.fromSpecResidueField x ≫ X.toSpecΓ = Spec.map (X.Γevaluation x) :=
    (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (Scheme.fromSpecStalk_toSpecΓ X x)).trans (Spec.map_comp _ _).symm
  rw [Spec.map_comp, Spec.map_comp, ← h, Category.assoc, Category.assoc,
    ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The canonical algebra structure on the residue field of `Spec R` at a point, through the global
sections of `Spec R`. -/
noncomputable abbrev specResidueFieldAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).residueField x) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation x).hom.toAlgebra

/-- The canonical map of a ring into the residue field of its spectrum at a point factors through
the local ring there. -/
theorem specResidueFieldAlgebra_eq (R : CommRingCat.{u}) [IsDomain R] :
    letI := specResidueFieldAlgebra R (genericPoint (Spec R))
    CommRingCat.ofHom (algebraMap R ((Spec R).residueField (genericPoint (Spec R)))) =
      CommRingCat.ofHom (algebraMap R (Spec R).functionField) ≫
        (Spec R).residue (genericPoint (Spec R)) := by
  change (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation (genericPoint (Spec R)) = _
  change (Scheme.ΓSpecIso R).inv ≫
      (Spec R).presheaf.germ ⊤ (genericPoint (Spec R)) trivial ≫
        (Spec R).residue (genericPoint (Spec R)) = _
  rw [← Category.assoc]
  congr 1

/-- For a domain `R`, the residue field of `Spec R` at the generic point is a field of fractions of
`R`. -/
theorem isFractionRing_specResidueField_genericPoint (R : CommRingCat.{u}) [IsDomain R] :
    letI := specResidueFieldAlgebra R (genericPoint (Spec R))
    IsFractionRing R ((Spec R).residueField (genericPoint (Spec R))) := by
  let _ := specResidueFieldAlgebra R (genericPoint (Spec R))
  have hiso := isIso_residue_genericPoint (Spec R)
  let ε : (Spec R).functionField ≃+* (Spec R).residueField (genericPoint (Spec R)) :=
    (asIso ((Spec R).residue (genericPoint (Spec R)))).commRingCatIsoToRingEquiv
  have hcomm : ∀ r : R, ε (algebraMap R (Spec R).functionField r) =
      algebraMap R ((Spec R).residueField (genericPoint (Spec R))) r := fun r ↦
    (congrArg (fun φ : R ⟶ _ ↦ φ.hom r) (specResidueFieldAlgebra_eq R)).symm
  exact IsLocalization.isLocalization_of_algEquiv _ (AlgEquiv.ofRingEquiv (f := ε) hcomm)

/-- An injective ring homomorphism between domains carries the generic point of the spectrum of its
target to the generic point of the spectrum of its source. -/
theorem map_genericPoint_Spec_map {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S] (φ : R ⟶ S)
    (hφ : Function.Injective φ.hom) :
    (Spec.map φ) (genericPoint (Spec S)) = genericPoint (Spec R) := by
  rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
  change PrimeSpectrum.comap φ.hom (⊥ : PrimeSpectrum S) = (⊥ : PrimeSpectrum R)
  exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective φ.hom hφ)

end AlgebraicGeometry
