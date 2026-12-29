/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDuality.BaseChangeIsomorphism
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.PolynomialExtension
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Preliminaries.MoreOnAlgebra.AlgebraActionTensorComparison
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality

/-!
# Flat base change for the algebraic upper shriek functor: the ingredients

Let `R → R'` be a flat homomorphism, let `φ : R → A` be of finite type and let
`φ' : R' → A' = R' ⊗_R A` be obtained from `φ` by base change.  Every polynomial presentation
`p` of `φ` base changes to one of `φ'`.  This file provides the ingredients of the flat-base-change
map `φ^!(K) ⊗_A^L A' ⟶ (φ')^!(K ⊗_R^L R')` of [stacks 0BZN]: the base-changed presentation, the
identification of the pushout `A ⊗_P P'` with `R' ⊗_R A`, flatness and Tor independence of the
square of a presentation, and the degreewise model of derived extension of scalars along a flat
homomorphism.  The map itself and its invertibility on `D⁺(R)` are
`Dualizing.PolynomialPresentation.upperShriekFlatBaseChange` and
`Dualizing.PolynomialPresentation.isIso_upperShriekFlatBaseChange_app` in
`StacksFrontier.RingTheory.Dualizing.UpperShriek.FlatBaseChangeIso`, at every module universe.

## Main definitions

* `Dualizing.PolynomialPresentation.baseChange` — the base change of a polynomial presentation.
* `Dualizing.pushoutEquiv` — the pushout `A ⊗_P P'` of the square of a presentation is
  `R' ⊗_R A`.

## References

* [Stacks Project, Tag 0BZN](https://stacks.math.columbia.edu/tag/0BZN)
* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
* [Stacks Project, Tag 0E29](https://stacks.math.columbia.edu/tag/0E29)
* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.DerivedRingEquivIso

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

/-- The base change along `R → R'` of a polynomial presentation `P = R[x_1, …, x_n] ↠ A` of
`φ : R → A`: the presentation `P' = R'[x_1, …, x_n] ↠ R' ⊗_R A` of the induced map. -/
noncomputable def PolynomialPresentation.baseChange
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R']
    [Algebra R A] [Algebra R R']
    (p : PolynomialPresentation (algebraMap R A)) :
    PolynomialPresentation
      (Algebra.TensorProduct.includeLeft :
        R' →ₐ[R] TensorProduct R R' A).toRingHom := by
  let P' := MvPolynomial (Fin p.variableCount) R'
  let q : P' →+* TensorProduct R R' A :=
    MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
      (fun i => (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
  refine ⟨p.variableCount, q, ?_, ?_⟩
  · ext r
    simp [q]
  · intro z
    induction z using TensorProduct.inductionOn with
    | tmul r a =>
        obtain ⟨x, rfl⟩ := p.surjective a
        have hpoly : q.comp (MvPolynomial.map (algebraMap R R')) =
            (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A).toRingHom.comp
              p.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro s
            have hp : p.toRingHom (MvPolynomial.C s) = algebraMap R A s := by
              simpa only [RingHom.comp_apply] using
                congrArg (fun h : R →+* A => h s) p.commutes
            change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
                (fun i => (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
                (MvPolynomial.map (algebraMap R R') (MvPolynomial.C s)) =
              (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A)
                (p.toRingHom (MvPolynomial.C s))
            rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, hp]
            change algebraMap R' (TensorProduct R R' A) (algebraMap R R' s) =
              (1 : R') ⊗ₜ[R] algebraMap R A s
            rw [← IsScalarTower.algebraMap_apply R R' (TensorProduct R R' A)]
            rw [Algebra.TensorProduct.algebraMap_apply']
          · intro i
            change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
                (fun i => (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i))
                (MvPolynomial.map (algebraMap R R') (MvPolynomial.X i)) =
              (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A)
                (p.toRingHom (MvPolynomial.X i))
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
            rfl
        refine ⟨MvPolynomial.C r * MvPolynomial.map (algebraMap R R') x, ?_⟩
        have hx : q (MvPolynomial.map (algebraMap R R') x) =
            (Algebra.TensorProduct.includeRight : A →ₐ[R] TensorProduct R R' A)
              (p.toRingHom x) :=
          congrArg (fun h : MvPolynomial (Fin p.variableCount) R →+*
            TensorProduct R R' A => h x) hpoly
        calc
          q (MvPolynomial.C r * MvPolynomial.map (algebraMap R R') x) =
              q (MvPolynomial.C r) * q (MvPolynomial.map (algebraMap R R') x) :=
            map_mul q _ _
          _ = (r ⊗ₜ[R] (1 : A)) * (1 ⊗ₜ[R] p.toRingHom x) := by
            rw [MvPolynomial.eval₂Hom_C, hx]
            rfl
          _ = r ⊗ₜ[R] p.toRingHom x := by
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            simp
    | add x y hx hy =>
        rcases hx with ⟨x', rfl⟩
        rcases hy with ⟨y', rfl⟩
        exact ⟨x' + y', by simp [q]⟩

/-- The pushout `A ⊗_P P'` of a base-changed polynomial presentation is the base-changed
algebra `R' ⊗_R A`. -/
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

/-- The surjection of the base-changed presentation is the inclusion `P' → A ⊗_P P'` read
through `Dualizing.pushoutEquiv`. -/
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
  apply MvPolynomial.ringHom_ext
  · intro r
    let c := Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A
    change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
        (fun i => (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)) (MvPolynomial.C r) =
      (pushoutEquiv p)
        ((Algebra.TensorProduct.includeRight :
          P' →ₐ[P] TensorProduct P A P') (MvPolynomial.C r))
    rw [MvPolynomial.eval₂Hom_C]
    symm
    change c ((Algebra.TensorProduct.commRight P P' A).symm
        (1 ⊗ₜ[P] MvPolynomial.C r)) = algebraMap R' (TensorProduct R R' A) r
    apply c.symm.injective
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.commutes,
      Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.commRight_symm_tmul]
    congr 1
  · intro i
    change Fin p.variableCount at i
    let c := Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A
    change MvPolynomial.eval₂Hom (algebraMap R' (TensorProduct R R' A))
        (fun i => (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)) (MvPolynomial.X i) =
      (pushoutEquiv p)
        ((Algebra.TensorProduct.includeRight :
          P' →ₐ[P] TensorProduct P A P') (MvPolynomial.X i))
    rw [MvPolynomial.eval₂Hom_X']
    symm
    change c ((Algebra.TensorProduct.commRight P P' A).symm
        (1 ⊗ₜ[P] MvPolynomial.X i)) =
      (1 : R') ⊗ₜ[R] p.toRingHom (MvPolynomial.X i)
    apply c.symm.injective
    rw [AlgEquiv.symm_apply_apply, Algebra.IsPushout.cancelBaseChangeAlg_symm_tmul]
    rw [Algebra.TensorProduct.commRight_symm_tmul]
    rw [show (MvPolynomial.X i : P') = algebraMap P P' (MvPolynomial.X i) by
      rw [hmap, MvPolynomial.map_X]]
    rw [show p.toRingHom (MvPolynomial.X i) =
      algebraMap P A (MvPolynomial.X i) by rw [← hp]]
    simpa [Algebra.smul_def] using
      (TensorProduct.smul_tmul (MvPolynomial.X i : P) (1 : P') (1 : A))

end Dualizing

end
