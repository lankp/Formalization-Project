/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/FibreCardinality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueDegreeBound
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.SpecTarget

/-!
# Bounded degrees of fibres and numbers of points

* `AlgebraicGeometry.cardinalMk_pullback_le_of_degree_le`: a bound for the degrees of the base
  changes of a morphism to fields bounds the numbers of their points.

## References

* [Stacks Project, Tag 03J5](https://stacks.math.columbia.edu/tag/03J5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The residue fields of a finite scheme over a field `k` are finite over `k`. -/
private lemma finite_residueField_of_finite_over_field
    (k : Type u) [Field k] {Z : Scheme.{u}} (p : Z ⟶ Spec (.of k)) [IsFinite p]
    (z : Z) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Z.Γevaluation z).hom.toAlgebra
    Module.Finite k (Z.residueField z) := by
  let : IsLocallyArtinian Z := IsLocallyArtinian.of_locallyQuasiFinite p
  let : LocallyOfFiniteType (Z.fromSpecResidueField z) := by
    have := isClosed_singleton_iff_isClosedImmersion.mp
      (isClosed_discrete ({z} : Set Z))
    infer_instance
  have hcomp : LocallyOfFiniteType (Z.fromSpecResidueField z ≫ p) := inferInstance
  rw [← p.SpecMap_residueFieldMap_fromSpecResidueField z] at hcomp
  simp only [Scheme.fromSpecResidueField, Spec.fromSpecStalk_eq, Spec.map_comp] at hcomp
  simp only [← Spec.map_comp] at hcomp
  change LocallyOfFiniteType (Spec.map _) at hcomp
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff
    (P := @LocallyOfFiniteType)] at hcomp
  let : Algebra k (Z.residueField z) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ Z.Γevaluation z).hom.toAlgebra
  let : Algebra.FiniteType k (Z.residueField z) := by
    change RingHom.FiniteType (algebraMap k (Z.residueField z))
    convert hcomp using 1
    simp only [RingHom.algebraMap_toAlgebra]
    rw [← Scheme.Γevaluation_naturality]
    simp only [Scheme.Γevaluation, Scheme.evaluation, Category.assoc]
  exact finite_of_finite_type_of_isJacobsonRing _ _

/-- **Stacks 03J5, on points.** If the base changes of `f` to spectra of fields are finite locally
free of degree at most `n`, each of them has at most `n` points. -/
@[stacks 03J5 "card_fibre_le_bound"]
theorem cardinalMk_pullback_le_of_degree_le
    {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    (h : ∀ (k : Type u) [Field k] (g : Spec (.of k) ⟶ Y),
      ∃ r ≤ n, DCAG.Morphisms.IsFiniteLocallyFreeOfRank (pullback.fst g f) r) :
    ∀ (k : Type u) [Field k] (g : Spec (.of k) ⟶ Y),
      Cardinal.mk (pullback g f : Scheme.{u}) ≤ n := by
  intro k _ g
  obtain ⟨r, -, hr⟩ := h k g
  let : DCAG.Morphisms.IsFiniteLocallyFreeOfRank (pullback.fst g f) r := hr
  let hflf : DCAG.Morphisms.IsFiniteLocallyFree (pullback.fst g f) :=
    DCAG.Morphisms.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree _ r
  let : IsFinite (pullback.fst g f) :=
    ((DCAG.Morphisms.isFiniteLocallyFree_iff_of_specTarget (pullback.fst g f)).mp hflf).1
  apply Cardinal.card_le_of
  intro s
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  let x : Fin s.card → (pullback g f : Scheme.{u}) := fun i ↦ (e i : _)
  have hx : Function.Injective x := Subtype.val_injective.comp e.injective
  have hle : s.card ≤ ∑ i : Fin s.card,
      (let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.fst g f).appTop ≫
        (pullback g f).Γevaluation (x i)).hom.toAlgebra
      Module.finrank k ((pullback g f).residueField (x i))) := by
    calc
      s.card = ∑ _ : Fin s.card, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        let : Algebra k ((pullback g f).residueField (x i)) :=
          ((Scheme.ΓSpecIso (.of k)).inv ≫ (pullback.fst g f).appTop ≫
            (pullback g f).Γevaluation (x i)).hom.toAlgebra
        let : Module.Finite k ((pullback g f).residueField (x i)) :=
          finite_residueField_of_finite_over_field k (pullback.fst g f) (x i)
        exact Module.finrank_pos
  exact hle.trans <|
    AlgebraicGeometry.sum_finrank_residueField_le_of_degree_le f n h k g x hx

end AlgebraicGeometry

end
