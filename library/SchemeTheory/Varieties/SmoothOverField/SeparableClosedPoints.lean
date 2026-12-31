/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/SmoothOverField/SeparableClosedPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.Varieties.Defs.Dimension.ResidueField

/-!
# Finite separable closed points of affine space

Every nonempty open subset of an affine space over a field contains a closed point whose residue
field is a finite separable extension of the field.

## Main results

* `AlgebraicGeometry.exists_closedPoint_finite_separable_residueField`: the statement above.

## References

* [Stacks Project, Tag 055T](https://stacks.math.columbia.edu/tag/055T)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `f : X ⟶ Y` be a morphism of schemes over a field `k`. The homomorphism from the residue
field of `Y` at `f x` to that of `X` at `x` is one of `k`-algebras. -/
theorem isScalarTower_residueField_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of k)) (x : X) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower k (Y.residueField (f x)) (X.residueField x) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  apply IsScalarTower.of_algebraMap_eq'
  have h : (Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)) ≫
        f.residueFieldMap x := by
    simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.Γevaluation_naturality]
  exact congrArg CommRingCat.Hom.hom h

/-- Let `f : X ⟶ Y` be a morphism of schemes over a field `k`. If the residue field of `X` at `x` is
separable over `k`, then so is that of `Y` at `f x`. -/
theorem isSeparable_residueField_apply {k : Type u} [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Spec (.of k)) (x : X)
    (h : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
      Algebra.IsSeparable k (X.residueField x)) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
    Algebra.IsSeparable k (Y.residueField (f x)) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop ≫ Y.Γevaluation (f x)).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (f ≫ g).appTop ≫ X.Γevaluation x).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  have := isScalarTower_residueField_comp f g x
  exact Algebra.isSeparable_tower_bot_of_isSeparable k (Y.residueField (f x)) (X.residueField x)

/-- A point of a scheme locally of finite type over a field `k` is closed with finite residue field
over `k` if its residue field is separable over `k`. -/
theorem mem_closedPoints_and_finite_residueField_of_isSeparable {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : X)
    (h : letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Algebra.IsSeparable k (X.residueField x)) :
    x ∈ closedPoints X ∧
      letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Module.Finite k (X.residueField x) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ (Spec (.of k)).Γevaluation (f x)).hom.toAlgebra
  let := (f.residueFieldMap x).hom.toAlgebra
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
  have := residueField_isScalarTower k f x
  have := residueField_essFiniteType k f x
  have : Algebra.FormallyUnramified k (X.residueField x) :=
    (Algebra.FormallyUnramified.iff_isSeparable _ _).2 h
  exact ⟨isClosed_of_isAlgebraic_residueField f x (Algebra.IsAlgebraic.tower_top (K := k) _)
    isClosed_singleton, Algebra.FormallyUnramified.finite_of_free _ _⟩

/-- Let `L / k` be a separable field extension. The residue field of `Spec L` at its point is
separable over `k`. -/
private lemma isSeparable_residueField_spec (k L : Type u) [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] (z : Spec (.of L)) :
    letI := ((Scheme.ΓSpecIso (.of k)).inv ≫
      (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫
        (Spec (.of L)).Γevaluation z).hom.toAlgebra
    Algebra.IsSeparable k ((Spec (.of L)).residueField z) := by
  let := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫
      (Spec (.of L)).Γevaluation z).hom.toAlgebra
  let e : L ≃+* (Spec (.of L)).residueField z :=
    (Scheme.Spec.residueFieldIsoOfField z).symm.commRingCatIsoToRingEquiv
  have h : CommRingCat.ofHom (algebraMap k L) ≫ (Scheme.Spec.residueFieldIsoOfField z).inv =
      (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫
        (Spec (.of L)).Γevaluation z := by
    rw [Scheme.Spec.residueFieldIsoOfField_inv, Scheme.ΓSpecIso_inv_naturality_assoc]
  let e' : L ≃ₐ[k] (Spec (.of L)).residueField z :=
    AlgEquiv.ofRingEquiv (f := e) fun a ↦ congrArg (fun φ ↦ φ.hom a) h
  exact Algebra.IsSeparable.of_algHom k L e'.symm.toAlgHom

/-- A separable closure of a field is infinite. -/
private lemma infinite_separableClosure (k : Type u) [Field k] : Infinite (SeparableClosure k) := by
  cases finite_or_infinite k
  · have : IsAlgClosed (SeparableClosure k) :=
      (inferInstance : IsAlgClosure k (SeparableClosure k)).isAlgClosed
    infer_instance
  · exact Infinite.of_injective _ (algebraMap k (SeparableClosure k)).injective

/-- A nonzero polynomial over a field does not vanish at some point with separable coordinates. -/
private lemma exists_aeval_separableClosure_ne_zero {k σ : Type u} [Field k]
    {p : MvPolynomial σ k} (hp : p ≠ 0) :
    ∃ a : σ → SeparableClosure k, MvPolynomial.aeval a p ≠ 0 := by
  have := infinite_separableClosure k
  by_contra h
  push Not at h
  refine hp (MvPolynomial.map_injective _ (algebraMap k (SeparableClosure k)).injective ?_)
  exact MvPolynomial.funext fun a ↦ by
    simpa [MvPolynomial.eval_map, MvPolynomial.aeval_def] using h a

/-- A nonempty open subset of an affine space over `k` contains the image of a `k`-morphism from the
spectrum of a separable closure of `k`. -/
private lemma exists_specSeparableClosure_mem {k σ : Type u} [Field k]
    (W : (AffineSpace σ (Spec (.of k))).Opens) (hW : W.1.Nonempty) :
    ∃ h : Spec (.of (SeparableClosure k)) ⟶ AffineSpace σ (Spec (.of k)),
      h ≫ (AffineSpace σ (Spec (.of k)) ↘ Spec (.of k)) =
        Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k))) ∧ ∀ z, h z ∈ W := by
  let e := AffineSpace.SpecIso σ (.of k)
  obtain ⟨x, hx⟩ := hW
  have hx' : (e.hom ≫ e.inv) x ∈ W := by rwa [e.hom_inv_id]
  obtain ⟨_, ⟨p, rfl⟩, hp, hpW⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    (e.inv ⁻¹ᵁ W).isOpen (e.hom x) hx'
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hp (Ideal.zero_mem _)
  obtain ⟨a, ha⟩ := exists_aeval_separableClosure_ne_zero hp0
  let ψ := MvPolynomial.aeval (R := k) a
  refine ⟨Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ e.inv, ?_, fun z ↦ hpW ?_⟩
  · rw [Category.assoc, AffineSpace.SpecIso_inv_over, ← Spec.map_comp]
    exact congrArg (Spec.map ∘ CommRingCat.ofHom) ψ.comp_algebraMap
  · exact fun hz ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz (isUnit_iff_ne_zero.mpr ha))

/-- A nonempty open subset of an affine space over a field contains a closed point whose residue
field is a finite separable extension of the field. -/
@[stacks 055T]
theorem exists_closedPoint_finite_separable_residueField
    {k : Type u} [Field k] {d : ℕ}
    (W : Set (AffineSpace (ULift.{u} (Fin d)) (Spec (.of k))))
    (hWopen : IsOpen W) (hWnonempty : W.Nonempty) :
    ∃ w : AffineSpace (ULift.{u} (Fin d)) (Spec (.of k)),
      w ∈ W ∧ w ∈ closedPoints (AffineSpace (ULift.{u} (Fin d)) (Spec (.of k))) ∧
        let X := AffineSpace (ULift.{u} (Fin d)) (Spec (.of k))
        let f := X ↘ Spec (.of k)
        letI := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation w).hom.toAlgebra
        Module.Finite k (X.residueField w) ∧
          Algebra.IsSeparable k (X.residueField w) := by
  obtain ⟨h, hh, hhW⟩ := exists_specSeparableClosure_mem ⟨W, hWopen⟩ hWnonempty
  let z : Spec (.of (SeparableClosure k)) := Classical.arbitrary _
  have hsep := isSeparable_residueField_spec k (SeparableClosure k) z
  rw [← hh] at hsep
  have hsep := isSeparable_residueField_apply h _ z hsep
  obtain ⟨hclosed, hfin⟩ := mem_closedPoints_and_finite_residueField_of_isSeparable _ _ hsep
  exact ⟨h z, hhW z, hclosed, hfin, hsep⟩

end AlgebraicGeometry
