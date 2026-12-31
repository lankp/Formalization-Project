/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FractionFieldModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueFieldOfSpec

/-!
# The function field as the fraction field of a domain

If the residue field of an integral scheme `X` over `Spec R` at its generic point is a field of
fractions of a domain `S` over `R`, it is isomorphic to the residue field of `Spec S` at its generic
point, compatibly with the structure morphisms.

## Main results

* `AlgebraicGeometry.Γevaluation_comp_specMap_appTop`: evaluation of the structure map of `Spec S`
  over `Spec R` at a point of `Spec S`.
* `AlgebraicGeometry.exists_residueFieldIso_appTop_of_isFractionRing`: the isomorphism of the
  residue fields at the generic points and its compatibility with global sections.

## References

* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
* [Stacks Project, Lemma 29.51.7 (Tag 0552)](https://stacks.math.columbia.edu/tag/0552)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The structure map of `Spec S` over `Spec R`, read on the residue field at a point of `Spec S`:
it is the ring map `f` followed by the canonical map of `S` into that residue field. -/
theorem Γevaluation_comp_specMap_appTop {R S : CommRingCat.{u}} (f : R ⟶ S) (s : Spec S) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Spec S).Γevaluation s =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).Γevaluation s := by
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]

/-- Let `S` be a domain, let `X` be an integral scheme over `Spec R` and suppose the residue field
of `X` at its generic point is a field of fractions of `S`, compatibly with the structure morphism
of `X`. Then that residue field is isomorphic to the residue field of `Spec S` at its generic point,
by an isomorphism satisfying the single global-sections equation required by
`AlgebraicGeometry.exists_nonempty_open_iso_of_residueFieldIso_of_appTop`. -/
theorem exists_residueFieldIso_appTop_of_isFractionRing {R S : CommRingCat.{u}} [IsDomain S]
    (f : R ⟶ S) {X : Scheme.{u}} [IsIntegral X] (sX : X ⟶ Spec R)
    [Algebra S (X.residueField (genericPoint X))]
    (hfrac : IsFractionRing S (X.residueField (genericPoint X)))
    (hcompat : f ≫ CommRingCat.ofHom (algebraMap S (X.residueField (genericPoint X))) =
      (Scheme.ΓSpecIso R).inv ≫ sX.appTop ≫ X.Γevaluation (genericPoint X)) :
    ∃ e : X.residueField (genericPoint X) ≅ (Spec S).residueField (genericPoint (Spec S)),
      sX.appTop ≫ X.Γevaluation (genericPoint X) ≫ e.hom =
        (Spec.map f).appTop ≫ (Spec S).Γevaluation (genericPoint (Spec S)) := by
  let _ := specResidueFieldAlgebra S (genericPoint (Spec S))
  have _ : IsLocalization (nonZeroDivisors S)
      ((Spec S).residueField (genericPoint (Spec S))) :=
    isFractionRing_specResidueField_genericPoint S
  have _ : IsLocalization (nonZeroDivisors S) (X.residueField (genericPoint X)) := hfrac
  let ε : X.residueField (genericPoint X) ≃ₐ[S]
      (Spec S).residueField (genericPoint (Spec S)) :=
    IsLocalization.algEquiv (nonZeroDivisors S) _ _
  have key : ((Scheme.ΓSpecIso R).inv ≫ sX.appTop ≫ X.Γevaluation (genericPoint X)) ≫
      (ε.toRingEquiv.toCommRingCatIso (R := X.residueField (genericPoint X))
        (S := (Spec S).residueField (genericPoint (Spec S)))).hom =
      f ≫ (Scheme.ΓSpecIso S).inv ≫ (Spec S).Γevaluation (genericPoint (Spec S)) := by
    rw [← hcompat, Category.assoc]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun x ↦ ε.commutes x)
  refine ⟨ε.toRingEquiv.toCommRingCatIso (R := X.residueField (genericPoint X))
    (S := (Spec S).residueField (genericPoint (Spec S))), ?_⟩
  rw [← Iso.cancel_iso_inv_left (Scheme.ΓSpecIso R), Γevaluation_comp_specMap_appTop]
  simpa using key

end AlgebraicGeometry
