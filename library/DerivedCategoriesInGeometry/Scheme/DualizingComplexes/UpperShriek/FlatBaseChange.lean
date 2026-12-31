/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDuality.BaseChangeIsomorphism
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PolynomialExtension
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.Tor.Flat

/-!
# Base change of a polynomial presentation

Let `R → R'` be a ring homomorphism, `R → A` an algebra of finite type and `P = R[x_1, …, x_n] → A`
a polynomial presentation.  Then `P' = R'[x_1, …, x_n] → R' ⊗_R A` is a polynomial presentation, and
`A ⊗_P P' = R' ⊗_R A`.  This is the square in the construction of [Stacks, Tag 0BZN].

## Main definitions

* `Dualizing.PolynomialPresentation.baseChange`: the presentation of `R' ⊗_R A`.
* `Dualizing.pushoutEquiv`: the isomorphism `A ⊗_P P' ≃+* R' ⊗_R A`.

## Main results

* `Dualizing.PolynomialPresentation.eval₂Hom_map_algebraMap`: the map `P' → R' ⊗_R A` on the image
  of `P`.
* `Dualizing.PolynomialPresentation.surjective_eval₂Hom`: the map `P' → R' ⊗_R A` is surjective.
* `Dualizing.baseChange_toRingHom_eq`: the map `P' → R' ⊗_R A` is the inclusion of `P'` in
  `A ⊗_P P'`.
* `Dualizing.pushoutEquiv_comp_includeLeft`: the inclusion of `A` in `A ⊗_P P'` is that in
  `R' ⊗_R A`.

## References

* [Stacks Project, Tag 0BZN](https://stacks.math.columbia.edu/tag/0BZN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- For a polynomial presentation `P = R[x_1, …, x_n] → A`, the homomorphism
`R'[x_1, …, x_n] → R' ⊗_R A` that takes `x_i` to `1 ⊗ x_i` takes the image of `x` in `P` to
`1 ⊗ x`. -/
theorem PolynomialPresentation.eval₂Hom_map_algebraMap
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A)) (x : MvPolynomial (Fin p.variableCount) R) :
    MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
        (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
        (MvPolynomial.map (algebraMap R R') x) = (1 : R') ⊗ₜ[R] p.toRingHom x := by
  let q : MvPolynomial (Fin p.variableCount) R' →+* TensorProduct R R' A :=
    MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
      (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
  have hpoly : q.comp (MvPolynomial.map (algebraMap R R')) =
      (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A).toRingHom.comp
        p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have hp : p.toRingHom (MvPolynomial.C s) = algebraMap R A s := by
        simpa only [RingHom.comp_apply] using congrArg (fun h : R →+* A ↦ h s) p.commutes
      change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
          (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
          (MvPolynomial.map (algebraMap R R') (MvPolynomial.C s)) =
        (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.C s)
      rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, hp,
        ← IsScalarTower.algebraMap_apply R R' (TensorProduct R R' A),
        Algebra.TensorProduct.algebraMap_apply']
    · intro i
      change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
          (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
          (MvPolynomial.map (algebraMap R R') (MvPolynomial.X i)) =
        (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)
      rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
  exact congrArg (fun h : MvPolynomial (Fin p.variableCount) R →+* TensorProduct R R' A ↦ h x) hpoly

/-- For a polynomial presentation `R[x_1, …, x_n] → A`, the homomorphism
`R'[x_1, …, x_n] → R' ⊗_R A` that takes `x_i` to `1 ⊗ x_i` is surjective. -/
theorem PolynomialPresentation.surjective_eval₂Hom
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A)) :
    Function.Surjective (MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
      (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))) := by
  let q : MvPolynomial (Fin p.variableCount) R' →+* TensorProduct R R' A :=
    MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
      (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
  change Function.Surjective q
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r a =>
      obtain ⟨x, rfl⟩ := p.surjective a
      have hr : q (MvPolynomial.C r) = r ⊗ₜ[R] (1 : A) := MvPolynomial.eval₂Hom_C _ _ r
      have hx : q (MvPolynomial.map (algebraMap R R') x) = (1 : R') ⊗ₜ[R] p.toRingHom x :=
        p.eval₂Hom_map_algebraMap x
      exact ⟨MvPolynomial.C r * MvPolynomial.map (algebraMap R R') x, by
        rw [map_mul, hr, hx, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
  | add x y hx hy =>
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      exact ⟨x' + y', map_add q x' y'⟩

/-- **The base change of a polynomial presentation** `R[x_1, …, x_n] → A` along `R → R'`: the
presentation `R'[x_1, …, x_n] → R' ⊗_R A`. -/
noncomputable def PolynomialPresentation.baseChange
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A)) :
    PolynomialPresentation
      (Algebra.TensorProduct.includeLeft :
        R' →ₐ[R] TensorProduct R R' A).toRingHom where
  variableCount := p.variableCount
  toRingHom := MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
    (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
  commutes := by
    ext r
    simp
  surjective := p.surjective_eval₂Hom

/-- **`A ⊗_P P' ≃+* R' ⊗_R A`** for a polynomial presentation `P → A` and `P' = R'[x_1, …, x_n]`. -/
noncomputable def pushoutEquiv
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A))
    [Algebra (MvPolynomial (Fin p.variableCount) R) A]
    [Algebra (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R) A]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R R' (MvPolynomial (Fin p.variableCount) R')]
    [Algebra.IsPushout R R' (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')] :
    let P := MvPolynomial (Fin p.variableCount) R
    let P' := MvPolynomial (Fin p.variableCount) R'
    TensorProduct P A P' ≃+* TensorProduct R R' A := by
  let P := MvPolynomial (Fin p.variableCount) R
  let P' := MvPolynomial (Fin p.variableCount) R'
  letI : Algebra P' (TensorProduct P A P') := Algebra.TensorProduct.rightAlgebra
  exact ((Algebra.TensorProduct.commRight P P' A).toRingEquiv.symm).trans
    (Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A).toRingEquiv

/-- The surjection `P' → R' ⊗_R A` of the base change of a presentation `P → A` is the inclusion of
`P'` in `A ⊗_P P' = R' ⊗_R A`. -/
lemma baseChange_toRingHom_eq
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A))
    [Algebra (MvPolynomial (Fin p.variableCount) R) A]
    [Algebra (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R) A]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R R' (MvPolynomial (Fin p.variableCount) R')]
    [Algebra.IsPushout R R' (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    (hp : algebraMap (MvPolynomial (Fin p.variableCount) R) A = p.toRingHom)
    (hmap : algebraMap (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R') = MvPolynomial.map (algebraMap R R')) :
    let P := MvPolynomial (Fin p.variableCount) R
    let P' := MvPolynomial (Fin p.variableCount) R'
    (PolynomialPresentation.baseChange p).toRingHom =
      (pushoutEquiv p).toRingHom.comp
        (Algebra.TensorProduct.includeRight :
          P' →ₐ[P] TensorProduct P A P').toRingHom := by
  let P := MvPolynomial (Fin p.variableCount) R
  let P' := MvPolynomial (Fin p.variableCount) R'
  let : Algebra P' (TensorProduct P A P') := Algebra.TensorProduct.rightAlgebra
  let c := Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A
  apply MvPolynomial.ringHom_ext
  · intro r
    change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
        (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)) (MvPolynomial.C r) =
      c ((Algebra.TensorProduct.commRight P P' A).symm (1 ⊗ₜ[P] MvPolynomial.C r))
    rw [MvPolynomial.eval₂Hom_C]
    symm
    apply c.symm.injective
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.commutes, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.commRight_symm_tmul]
    congr 1
  · intro i
    change Fin p.variableCount at i
    change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
        (fun i ↦ (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)) (MvPolynomial.X i) =
      c ((Algebra.TensorProduct.commRight P P' A).symm (1 ⊗ₜ[P] MvPolynomial.X i))
    rw [MvPolynomial.eval₂Hom_X']
    symm
    apply c.symm.injective
    rw [AlgEquiv.symm_apply_apply, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul,
      Algebra.TensorProduct.commRight_symm_tmul,
      show (MvPolynomial.X i : P') = algebraMap P P' (MvPolynomial.X i) by
        rw [hmap, MvPolynomial.map_X],
      show p.toRingHom (MvPolynomial.X i) = algebraMap P A (MvPolynomial.X i) by rw [← hp]]
    simpa [Algebra.smul_def] using
      (TensorProduct.smul_tmul (MvPolynomial.X i : P) (1 : P') (1 : A))

/-- The inclusion `A → A ⊗_P P'` of the pushout of a presentation, followed by the isomorphism
`A ⊗_P P' = R' ⊗_R A`, is the inclusion of `A`. -/
lemma pushoutEquiv_comp_includeLeft
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A))
    [Algebra (MvPolynomial (Fin p.variableCount) R) A]
    [Algebra (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R) A]
    [IsScalarTower R (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')]
    [IsScalarTower R R' (MvPolynomial (Fin p.variableCount) R')]
    [Algebra.IsPushout R R' (MvPolynomial (Fin p.variableCount) R)
      (MvPolynomial (Fin p.variableCount) R')] :
    let P := MvPolynomial (Fin p.variableCount) R
    let P' := MvPolynomial (Fin p.variableCount) R'
    (pushoutEquiv p).toRingHom.comp
        (Algebra.TensorProduct.includeLeft : A →ₐ[P] TensorProduct P A P').toRingHom =
      (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A).toRingHom := by
  let P := MvPolynomial (Fin p.variableCount) R
  let P' := MvPolynomial (Fin p.variableCount) R'
  let : Algebra P' (TensorProduct P A P') := Algebra.TensorProduct.rightAlgebra
  ext a
  change Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A
    ((Algebra.TensorProduct.commRight P P' A).symm (a ⊗ₜ[P] 1)) = 1 ⊗ₜ[R] a
  rw [Algebra.TensorProduct.commRight_symm_tmul, Algebra.IsPushout.cancelBaseChangeAlg_tmul]

end Dualizing

end
