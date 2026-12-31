/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/InjectiveHull/Injective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Preliminaries.MoreOnAlgebra.Module.Injective.Noetherian

/-!
# Injective dimension over a polynomial ring

Let `P` be an `A[X]`-module that is injective over `A`. The `A[X]`-module `Hom_A(A[X], P)` is
injective, and `0 ⟶ P ⟶ Hom_A(A[X], P) ⟶ Hom_A(A[X], P) ⟶ 0` is exact. So `P` has injective
dimension at most one.

## Main results

* `Module.hasInjectiveDimensionLE_one_of_injective_restrictScalars`: an `A[X]`-module that is
  injective over `A` has injective dimension at most one.
* `Module.tensorProduct_polynomial_hasInjectiveDimensionLE`: this holds for `A[X] ⊗[A] E` when `A`
  is Noetherian and `E` is injective.

## References

* [Stacks Project, Tag 0A6J](https://stacks.math.columbia.edu/tag/0A6J)
-/

@[expose] public section

open CategoryTheory Polynomial
open scoped DirectSum TensorProduct

universe u v

namespace Module

noncomputable section
variable {A : Type u} [CommRing A] (P : ModuleCat.{max u v} A[X])

local notation "c" => algebraMap A A[X]

/-- The `A[X]`-module `Hom_A(A[X], P)`. -/
private abbrev coextend : ModuleCat.{max u v} A[X] :=
  (ModuleCat.restrictScalars c ⋙ ModuleCat.coextendScalars c).obj P

/-- The value of an element of `Hom_A(A[X], P)` at a polynomial. -/
private def eval (g : coextend P) (q : A[X]) : P :=
  ModuleCat.CoextendScalars.equiv c _ g q

/-- The value at a sum is the sum of the values. -/
private lemma eval_add (g : coextend P) (p q : A[X]) :
    eval P g (p + q) = eval P g p + eval P g q :=
  map_add (ModuleCat.CoextendScalars.equiv c _ g) p q

/-- The values are linear over `A`. -/
private lemma eval_C_mul (g : coextend P) (a : A) (q : A[X]) :
    eval P g (C a * q) = (C a : A[X]) • eval P g q :=
  (ModuleCat.CoextendScalars.equiv c _ g).map_smul a q

/-- An element of `Hom_A(A[X], P)` is determined by its values at the powers of `X`. -/
private lemma eval_ext {g h : coextend P} (H : ∀ n, eval P g (X ^ n) = eval P h (X ^ n)) :
    g = h := by
  refine ModuleCat.CoextendScalars.ext (LinearMap.ext fun q ↦ ?_)
  change eval P g q = eval P h q
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, eval_add, hp, hq]
  | monomial n a => rw [← C_mul_X_pow_eq_monomial, eval_C_mul, eval_C_mul, H]

/-- The values of an element of `Hom_A(A[X], P)` at the powers of `X` are arbitrary. -/
private lemma exists_eval_eq (v : ℕ → P) : ∃ g : coextend P, ∀ n, eval P g (X ^ n) = v n := by
  let f : A[X] →ₗ[A] (ModuleCat.restrictScalars c).obj P := (basisMonomials A).constr A v
  refine ⟨(ModuleCat.CoextendScalars.equiv c _).symm
    { toFun := f
      map_add' := map_add f
      map_smul' a q := (congrArg f (Algebra.smul_def (A := A[X]) a q).symm).trans (f.map_smul a q)
        },
    fun n ↦ ?_⟩
  refine Eq.trans (congrArg f ?_) ((basisMonomials A).constr_basis A
    (M' := (ModuleCat.restrictScalars c).obj P) v n)
  simp [monomial_one_right_eq_X_pow]

/-- The map `g ↦ (q ↦ X • g q - g (q * X))` on `Hom_A(A[X], P)`. -/
private def coextendXSub : coextend P ⟶ coextend P :=
  (ModuleCat.restrictScalars c ⋙ ModuleCat.coextendScalars c).map ((X : A[X]) • 𝟙 P) -
    (X : A[X]) • 𝟙 _

/-- The value of `coextendXSub`. -/
private lemma eval_coextendXSub (g : coextend P) (q : A[X]) :
    eval P (coextendXSub P g) q = (X : A[X]) • eval P g q - eval P g (q * X) := rfl

/-- The unit of the adjunction sends `p` to `q ↦ q • p`. -/
private lemma eval_unit (p : P) (q : A[X]) :
    eval P ((ModuleCat.restrictCoextendScalarsAdj c).unit.app P p) q = q • p := rfl

/-- The sequence `P ⟶ Hom_A(A[X], P) ⟶ Hom_A(A[X], P)`: first `p ↦ (q ↦ q • p)`, then
`coextendXSub`. -/
private def coextendShortComplex : ShortComplex (ModuleCat.{max u v} A[X]) :=
  .mk (X₂ := coextend P) ((ModuleCat.restrictCoextendScalarsAdj c).unit.app P) (coextendXSub P) <|
    ModuleCat.hom_ext <| LinearMap.ext fun p ↦ eval_ext P fun n ↦ by
      refine (eval_coextendXSub P _ _).trans ?_
      change (X : A[X]) • (X ^ n : A[X]) • (p : P) - (X ^ n * X : A[X]) • (p : P) = 0
      rw [smul_smul, mul_comm, sub_self]

/-- The sequence `0 ⟶ P ⟶ Hom_A(A[X], P) ⟶ Hom_A(A[X], P) ⟶ 0` is exact. -/
private theorem coextendShortComplex_shortExact : (coextendShortComplex P).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ (fun g ↦ ⟨fun hg ↦ ⟨eval P g 1, ?_⟩, ?_⟩)
    (fun p q h ↦ ?_) fun g ↦ ?_
  · refine eval_ext P fun n ↦ (eval_unit P _ _).trans ?_
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      have h := (eval_coextendXSub P g (X ^ n)).symm.trans (congrArg (eval P · (X ^ n)) hg)
      rw [pow_succ', mul_smul, ih, mul_comm]
      exact sub_eq_zero.mp h
  · rintro ⟨p, rfl⟩
    exact ConcreteCategory.congr_hom (coextendShortComplex P).zero p
  · exact (one_smul A[X] p).symm.trans ((congrArg (eval P · 1) h).trans (one_smul A[X] q))
  · obtain ⟨f, hf⟩ := exists_eval_eq P
      (Nat.rec 0 fun n y ↦ (X : A[X]) • y - eval P g (X ^ n))
    refine ⟨f, eval_ext P fun n ↦ (eval_coextendXSub P _ _).trans ?_⟩
    rw [← pow_succ, hf, hf]
    exact sub_sub_cancel _ _

/-- An `A[X]`-module that is injective over `A` has injective dimension at most one. -/
theorem hasInjectiveDimensionLE_one_of_injective_restrictScalars
    [CategoryTheory.Injective ((ModuleCat.restrictScalars c).obj P)] :
    HasInjectiveDimensionLE P 1 := by
  have hC : CategoryTheory.Injective (coextend P) :=
    CategoryTheory.Injective.injective_of_adjoint (ModuleCat.restrictCoextendScalarsAdj c) _
  exact (coextendShortComplex_shortExact P).hasInjectiveDimensionLT_X₁ 1
    (injective_iff_hasInjectiveDimensionLT_one.mp hC)
    (have : CategoryTheory.Injective (coextendShortComplex P).X₂ := hC; inferInstance)

/-- If `E` is an injective module over a Noetherian ring `A`, then `A[X] ⊗[A] E` has injective
dimension at most one. -/
@[stacks 0A6J]
theorem tensorProduct_polynomial_hasInjectiveDimensionLE
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (E : Type v) [AddCommGroup E] [Module A E] [Module.Injective A E] :
    HasInjectiveDimensionLE
      (ModuleCat.of A[X] (A[X] ⊗[A] E)) 1 := by
  classical
  let T := (ModuleCat.restrictScalars (algebraMap A A[X])).obj (.of A[X] (A[X] ⊗[A] E))
  let e : A[X] ⊗[A] E ≃ₗ[A] T :=
    { AddEquiv.refl (A[X] ⊗[A] E) with map_smul' := fun a x ↦ (algebraMap_smul A[X] a x).symm }
  have := directSum_injective.{u, 0, v} A fun _ : ℕ ↦ E
  have hT : Module.Injective A T := ((Baer.of_isNoetherianRing (⨁ _ : ℕ, E)).of_equiv
    (((TensorProduct.equivFinsuppOfBasisLeft (Polynomial.basisMonomials A)).trans
      (finsuppLequivDFinsupp A)).symm.trans e)).injective
  have : CategoryTheory.Injective T := (Module.injective_iff_injective_object A T).mp hT
  exact hasInjectiveDimensionLE_one_of_injective_restrictScalars _

end

end Module
