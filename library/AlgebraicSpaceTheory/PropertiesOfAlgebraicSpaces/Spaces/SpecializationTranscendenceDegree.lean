/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpecializationTranscendenceDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import SchemeTheory.Varieties.Defs.Dimension.SpecializationTrdeg

/-!
# The transcendence degree of residue fields under specialization

## Main results

* `AlgebraicGeometry.trdeg_residueField_eq_trdeg_base`: for a scheme over a field `k`, the
  transcendence degree of a residue field over `k` equals that over the residue field of the point
  of `Spec k`.
* `AlgebraicGeometry.lt_trdeg_of_specialization_of_ne`: on a scheme locally of finite type over a
  field, the transcendence degree of the residue field decreases strictly along a nontrivial
  specialization.

## References

* [Stacks Project, Tag 02JX](https://stacks.math.columbia.edu/tag/02JX)
* [Stacks Project, Tag 04NK](https://stacks.math.columbia.edu/tag/04NK)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The map from a field `k` to the residue field of the point of `Spec k` is surjective. -/
private theorem surjective_spec_residueField_algebraMap (k : Type u) [Field k]
    (p : Spec (CommRingCat.of k)) :
    Function.Surjective
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation p).hom := by
  have : p.asIdeal.IsPrime := p.isPrime
  have : p.asIdeal.IsMaximal := by
    simpa [p.asIdeal.eq_bot_of_prime] using (Ideal.bot_isMaximal : (⊥ : Ideal k).IsMaximal)
  have hcomp : ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation p).hom =
      (Scheme.Spec.residueFieldIso (.of k) p).inv.hom.comp
        (algebraMap k p.asIdeal.ResidueField) := by
    simpa [Scheme.Γevaluation, Scheme.evaluation, RingHom.comp_assoc] using
      (congrArg CommRingCat.Hom.hom
        (Scheme.Spec.algebraMap_residueFieldIso_inv (.of k) p)).symm
  rw [hcomp]
  exact (Scheme.Spec.residueFieldIso (.of k) p).symm.commRingCatIsoToRingEquiv.surjective.comp
    p.asIdeal.algebraMap_residueField_surjective

/-- For a scheme over a field `k`, the transcendence degree of a residue field over the residue
field of the point of `Spec k` is that over `k`. -/
theorem trdeg_residueField_eq_trdeg_base (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k (X.residueField x) :=
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
      (f.residueFieldMap x).hom.toAlgebra
    Algebra.trdeg ((Spec (.of k)).residueField (f x)) (X.residueField x) =
      Algebra.trdeg k (X.residueField x) := by
  let _ : Algebra k ((Spec (.of k)).residueField (f x)) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
  let _ : Algebra k (X.residueField x) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  let _ : Algebra ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k ((Spec (.of k)).residueField (f x)) (X.residueField x) :=
    residueField_isScalarTower k f x
  have : Algebra.IsIntegral k ((Spec (.of k)).residueField (f x)) :=
    Algebra.isIntegral_of_surjective (surjective_spec_residueField_algebraMap k (f x))
  have h := trdeg_add_eq k ((Spec (.of k)).residueField (f x)) (A := X.residueField x)
  rwa [trdeg_eq_zero, zero_add] at h

/-- Let `U` be a scheme locally of finite type over a field and `u ⤳ u'` a specialization with
`u ≠ u'`. Then the transcendence degree of the residue field at `u'` is smaller than that at `u`. -/
theorem lt_trdeg_of_specialization_of_ne
    {k : Type u} [Field k] {U : Scheme.{u}} (h : U ⟶ Spec (.of k))
    [AlgebraicGeometry.LocallyOfFiniteType h] {u u' : U} (hspec : u ⤳ u') (hne : u ≠ u')
    (r r' : ℕ∞)
    (hr : MorphismOfGerms.HasResidueFieldTranscendenceDegree r
      (MorphismOfGerms.ofSchemeHom h u))
    (hr' : MorphismOfGerms.HasResidueFieldTranscendenceDegree r'
      (MorphismOfGerms.ofSchemeHom h u')) :
    r' < r := by
  let _ : Algebra k (U.residueField u) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫ U.Γevaluation u).hom.toAlgebra
  let _ : Algebra k (U.residueField u') :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ h.appTop ≫ U.Γevaluation u').hom.toAlgebra
  let _ : Algebra ((Spec (.of k)).residueField (h u)) (U.residueField u) :=
    (h.residueFieldMap u).hom.toAlgebra
  let _ : Algebra ((Spec (.of k)).residueField (h u')) (U.residueField u') :=
    (h.residueFieldMap u').hom.toAlgebra
  rw [← (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff h u r).mp hr,
    ← (MorphismOfGerms.hasResidueFieldTranscendenceDegree_ofSchemeHom_iff h u' r').mp hr',
    trdeg_residueField_eq_trdeg_base k h u, trdeg_residueField_eq_trdeg_base k h u']
  exact Cardinal.toENat_strictMonoOn (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k h u')).le
    (finTrdeg_iff_trdeg.mp (residueField_finTrdeg k h u)).le
    (trdeg_residueField_lt_of_specialization k U h hspec hne)

end AlgebraicGeometry
