/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Endomorphism/LeftModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the action is composed of morphisms
of the underlying complex; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Endomorphism.Defs
public import Preliminaries.DifferentialGradedAlgebra.LeftModule
public import Preliminaries.DifferentialGradedAlgebra.Module.CochainComplex

/-!
# The left action on the underlying complex of a left module

A left differential graded module `L` over `A` has an underlying complex of `R`-modules, on which
`A` acts by left multiplication. The action is defined on every complex with a given isomorphism to
the underlying one.

## Main definitions

* `DifferentialGraded.LeftModule.toCochainComplex`: the underlying complex
* `DifferentialGraded.LeftModule.leftAction`: the left action on an isomorphic complex
* `DifferentialGraded.LeftModule.oppositeCochainIso`: the underlying complex is that of the attached
  right module over the graded opposite

## Main results

* `DifferentialGraded.LeftModule.leftAction_apply`: the action is left multiplication

## References

* [Stacks Project, Tag 0FQ3](https://stacks.math.columbia.edu/tag/0FQ3)
-/

@[expose] public section

open CategoryTheory CochainComplex CochainComplex.HomComplex

universe u

namespace DifferentialGraded.LeftModule

variable {R : Type u} [CommRing R] (A : DifferentialGradedAlgebra R)

/-- The differential of a left differential graded module, restricted to its homogeneous pieces. -/
def gradedDifferential (L : LeftModule A) (n : ℤ) : L.grading n →ₗ[R] L.grading (n + 1) where
  toFun x := ⟨L.d x, L.d_mem n x x.property⟩
  map_add' x y := Subtype.ext (L.d.map_add (x : L.M) (y : L.M))
  map_smul' r x := Subtype.ext (L.d.map_smul r (x : L.M))

/-- The cochain complex of `R`-modules underlying a left differential graded module. -/
def toCochainComplex (L : LeftModule A) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (L.grading n))
    (fun n ↦ ModuleCat.ofHom (gradedDifferential A L n)) (fun n ↦ by
      ext x
      exact LinearMap.congr_fun L.d_comp_d x)

/-- Left multiplication by a homogeneous element of `A`, on a homogeneous piece of `L`. -/
def actionLinear (L : LeftModule A) (n p q : ℤ) (h : p + n = q) (a : A.grading n) :
    L.grading p →ₗ[R] L.grading q where
  toFun x := ⟨(a : A.A) • (x : L.M), by
    have hx := L.smul_mem n p (a : A.A) (x : L.M) a.property x.property
    have hx' : (a : A.A) • (x : L.M) ∈ L.grading (p + n) := by
      simpa only [add_comm] using hx
    exact h ▸ hx'⟩
  map_add' x y := Subtype.ext (smul_add _ _ _)
  map_smul' r x := Subtype.ext (by
    change (a : A.A) • (r • (x : L.M)) = r • ((a : A.A) • (x : L.M))
    exact (smul_comm r (a : A.A) (x : L.M)).symm)

/-- Left multiplication by a homogeneous element of `A`, between terms of the underlying complex. -/
def actionHom (L : LeftModule A) (n p q : ℤ) (h : p + n = q) (a : A.grading n) :
    (toCochainComplex A L).X p ⟶ (toCochainComplex A L).X q :=
  ModuleCat.ofHom (actionLinear A L n p q h a)

private theorem actionHom_add (L : LeftModule A) (n p q : ℤ) (h : p + n = q) (a b : A.grading n) :
    actionHom A L n p q h (a + b) = actionHom A L n p q h a + actionHom A L n p q h b :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (add_smul (a : A.A) (b : A.A) x.1))

private theorem actionHom_smul (L : LeftModule A) (n p q : ℤ) (h : p + n = q) (r : R)
    (a : A.grading n) : actionHom A L n p q h (r • a) = r • actionHom A L n p q h a :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (smul_assoc r (a : A.A) x.1))

private theorem actionHom_one (L : LeftModule A) (p : ℤ) :
    actionHom A L 0 p p (add_zero p) ⟨1, SetLike.one_mem_graded A.grading⟩ = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (one_smul A.A x.1))

private theorem actionHom_mul (L : LeftModule A) (n m p q r : ℤ) (h : p + (n + m) = r)
    (hm : p + m = q) (hn : q + n = r) (a : A.grading n) (b : A.grading m) :
    actionHom A L (n + m) p r h
        ⟨(a : A.A) * (b : A.A), SetLike.mul_mem_graded a.property b.property⟩ =
      actionHom A L m p q hm b ≫ actionHom A L n q r hn a :=
  ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext (mul_smul (a : A.A) (b : A.A) x.1))

/-- The Leibniz rule for the action of `A` on the underlying complex. -/
private theorem actionHom_d (L : LeftModule A) (n p : ℤ) (a : A.grading n) :
    actionHom A L (n + 1) p (p + n + 1) (add_assoc p n 1).symm ⟨A.d a, A.d_mem n a a.property⟩ =
      actionHom A L n p (p + n) rfl a ≫ (toCochainComplex A L).d (p + n) (p + n + 1) +
        (n + 1).negOnePow • (toCochainComplex A L).d p (p + 1) ≫
          actionHom A L n (p + 1) (p + n + 1) (by lia) a := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext ?_)
  have h := L.leibniz n p (a : A.A) x.1 a.2 x.2
  simp only [toCochainComplex, CochainComplex.of_d]
  change (A.d a : A.A) • x.1 =
    L.d ((a : A.A) • x.1) + ((n + 1).negOnePow : ℤ) • ((a : A.A) • L.d x.1)
  rw [h, Int.negOnePow_succ, Units.val_neg, neg_smul, add_neg_cancel_right]

/-- Left multiplication by a homogeneous element of `A`, as a cochain of `M`. -/
def actionCochain (L : LeftModule A) (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (i : toCochainComplex A L ≅ M) (n : ℤ) (a : A.grading n) : Cochain M M n :=
  Cochain.mk fun p q hpq ↦ i.inv.f p ≫ actionHom A L n p q hpq a ≫ i.hom.f q

@[simp] private theorem actionCochain_v (L : LeftModule A)
    (M : CochainComplex (ModuleCat.{u} R) ℤ) (i : toCochainComplex A L ≅ M) (n : ℤ)
    (a : A.grading n) (p q : ℤ) (hpq : p + n = q) :
    (actionCochain A L M i n a).v p q hpq = i.inv.f p ≫ actionHom A L n p q hpq a ≫ i.hom.f q :=
  rfl

private theorem actionCochain_d (L : LeftModule A) (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (i : toCochainComplex A L ≅ M) (n : ℤ) (a : A.grading n) :
    actionCochain A L M i (n + 1) ⟨A.d a, A.d_mem n a a.property⟩ =
      δ n (n + 1) (actionCochain A L M i n a) := by
  refine Cochain.ext _ _ fun p q hpq ↦ ?_
  obtain rfl : p + n + 1 = q := by lia
  rw [δ_v n (n + 1) rfl _ p (p + n + 1) (by lia) (p + n) (p + 1) (by lia) rfl, actionCochain_v,
    actionCochain_v, actionCochain_v, actionHom_d]
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, i.hom.comm,
    i.inv.comm_assoc, Linear.units_smul_comp, Linear.comp_units_smul]

/-- A left differential graded module gives a left differential graded action of `A` on its
underlying complex; the identification `i` permits a different presentation of that complex. -/
noncomputable def leftAction (L : LeftModule A) (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (i : toCochainComplex A L ≅ M) : A.LeftAction M where
  action n :=
    { toFun := actionCochain A L M i n
      map_add' a b := by
        refine Cochain.ext _ _ fun p q hpq ↦ ?_
        rw [Cochain.add_v, actionCochain_v, actionCochain_v, actionCochain_v, actionHom_add,
          Preadditive.add_comp, Preadditive.comp_add]
      map_smul' r a := by
        refine Cochain.ext _ _ fun p q hpq ↦ ?_
        rw [RingHom.id_apply, Cochain.smul_v, actionCochain_v, actionCochain_v, actionHom_smul,
          Linear.smul_comp, Linear.comp_smul] }
  map_one := by
    refine Cochain.ext₀ _ _ fun p ↦ ?_
    refine (actionCochain_v A L M i 0 _ p p (add_zero p)).trans ?_
    rw [actionHom_one, Category.id_comp, Cochain.ofHom_v, ← HomologicalComplex.comp_f,
      i.inv_hom_id]
  map_mul n m a b := by
    refine Cochain.ext _ _ fun p q hpq ↦ ?_
    rw [Cochain.comp_v _ _ _ p (p + m) q rfl (by lia)]
    refine (actionCochain_v A L M i (n + m) _ p q hpq).trans ?_
    refine .trans ?_ (congrArg₂ (· ≫ ·) (actionCochain_v A L M i m b p (p + m) rfl)
      (actionCochain_v A L M i n a (p + m) q (by lia))).symm
    simp only [actionHom_mul A L n m p (p + m) q hpq rfl (by lia), Category.assoc,
      ← HomologicalComplex.comp_f_assoc, i.hom_inv_id, HomologicalComplex.id_f, Category.id_comp]
  map_d n a := by exact actionCochain_d A L M i n a

/-- On each homogeneous piece, the action attached to a left differential graded module is its
scalar multiplication, transported through the chosen isomorphism of complexes. -/
theorem leftAction_apply (L : LeftModule A) (M : CochainComplex (ModuleCat.{u} R) ℤ)
    (i : toCochainComplex A L ≅ M) (n p : ℤ) (a : A.grading n) (x : L.grading p) :
    ((leftAction A L M i).action n a).v p (p + n) (by lia) (i.hom.f p x) =
      i.hom.f (p + n)
        (⟨(a : A.A) • (x : L.M), by
          simpa only [add_comm] using
            L.smul_mem n p (a : A.A) (x : L.M) a.property x.property⟩ : L.grading (p + n)) :=
  (congrArg (fun y ↦ i.hom.f (p + n) (actionHom A L n p (p + n) rfl a y))
    (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom i.hom_inv_id p) x))

/-- The homogeneous pieces of a left differential graded module agree with those of the right
module over the graded opposite that it corresponds to. -/
noncomputable def oppositeGradingEquiv (L : LeftModule A) (n : ℤ) :
    L.grading n ≃ₗ[R] ((leftRightEquivalence R A).equivalence.functor.obj L).grading n := by
  let E := leftRightEquivalence R A
  let e := E.underlying L
  refine
    { toFun := fun x ↦ ⟨e.symm x, (E.grading L n (e.symm x)).mpr (by simp [e])⟩
      invFun := fun x ↦ ⟨e x, (E.grading L n x).mp x.property⟩
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_ }
  · intro x y
    apply Subtype.ext
    simp [e]
  · intro r x
    apply Subtype.ext
    simp [e]
  · intro x
    apply Subtype.ext
    simp [e]
  · intro x
    apply Subtype.ext
    simp [e]

/-- The complex underlying a left differential graded module agrees with the complex underlying the
right module over the graded opposite that it corresponds to. -/
noncomputable def oppositeCochainIso (L : LeftModule A) :
    toCochainComplex A L ≅
      ((leftRightEquivalence R A).equivalence.functor.obj L).toCochainComplex := by
  let E := leftRightEquivalence R A
  refine HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (oppositeGradingEquiv A L n).toModuleIso) ?_
  intro i j hij
  obtain rfl : i + 1 = j := hij
  simp only [toCochainComplex, DifferentialGradedModule.toCochainComplex_X,
    DifferentialGradedModule.toCochainComplex_d]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  ext x
  simp only [LinearMap.comp_apply]
  simp only [LinearEquiv.toModuleIso_hom, ModuleCat.hom_ofHom, CochainComplex.of_d]
  change (E.equivalence.functor.obj L).d
      ((oppositeGradingEquiv A L i x : (E.equivalence.functor.obj L).M)) =
    (E.underlying L).symm (L.d (x : L.M))
  have h := E.differential L ((E.underlying L).symm (x : L.M))
  simpa [E, oppositeGradingEquiv, gradedDifferential] using congrArg (E.underlying L).symm h

end DifferentialGraded.LeftModule
