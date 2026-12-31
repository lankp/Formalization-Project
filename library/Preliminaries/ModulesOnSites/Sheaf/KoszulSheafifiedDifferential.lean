/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/KoszulSheafifiedDifferential.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Ring.NegOnePow

/-!
# Sheafification of a derivation of degree -1

## References

* [Stacks Project, Tag 062K](https://stacks.math.columbia.edu/tag/062K)
-/

@[expose] public section

open CategoryTheory Opposite PresheafOfModules

universe v u t a

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]
  {P : ℤ → PresheafOfModules.{a} R₀} (A : GradedAlgebra P)

omit [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}] in
/-- An equality of degrees may be moved past the second of two morphisms of degree `-1`. -/
theorem comp_eqToHom_comp {X : ℤ → SheafOfModules.{a} R} (d : ∀ n : ℤ, X n ⟶ X (n - 1))
    {i j : ℤ} (h : i - 1 = j) :
    d i ≫ eqToHom (congrArg X h) ≫ d j =
      d i ≫ d (i - 1) ≫ eqToHom (congrArg X (by rw [h] : i - 1 - 1 = j - 1)) := by
  subst h; simp

/-- The sheafification of a family of morphisms `P n ⟶ P (n - 1)`. -/
noncomputable def sheafifyD (dPre : ∀ n : ℤ, P n ⟶ P (n - 1)) (n : ℤ) :
    (A.sheafify α).piece n ⟶ (A.sheafify α).piece (n - 1) :=
  (sheafification α).map (dPre n)

variable (dPre : ∀ n : ℤ, P n ⟶ P (n - 1))

/-- `sheafifyD` on the image of a section of `P n` is the image of its value. -/
theorem sheafifyD_unit (n : ℤ) (X : Cᵒᵖ) (x : (P n).obj X) :
    (A.sheafifyD α dPre n).val.app X (Hom.app (sheafifyUnit α (P n)) X x) =
      Hom.app (sheafifyUnit α (P (n - 1))) X (Hom.app (dPre n) X x) :=
  PresheafOfModules.unit_naturality_apply (dPre n) X x

/-- `sheafifyD` takes a local lift of a section to a local lift of its value. -/
theorem sheafifyD_lift (n : ℤ) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    (b : ((A.sheafify α).piece n).val.obj X) (x : (P n).obj Y)
    (hx : Hom.app (sheafifyUnit α (P n)) Y x = ((A.sheafify α).piece n).val.map f b) :
    Hom.app (sheafifyUnit α (P (n - 1))) Y (Hom.app (dPre n) Y x) =
      ((A.sheafify α).piece (n - 1)).val.map f ((A.sheafifyD α dPre n).val.app X b) :=
  ((A.sheafifyD_unit α dPre n Y x).symm.trans
      (congrArg ((A.sheafifyD α dPre n).val.app Y) hx)).trans
    (naturality_apply (A.sheafifyD α dPre n).val f b)

/-- Restriction and local lifts respect equalities of degrees. -/
private theorem restrict_degCast_unit {s t : ℤ} (h : s = t) {U Y : Cᵒᵖ} (f : U ⟶ Y)
    (z : ((A.sheafify α).piece s).val.obj U) (z₀ : (P s).obj Y)
    (hz : Hom.app (sheafifyUnit α (P s)) Y z₀ = ((A.sheafify α).piece s).val.map f z) :
    ((A.sheafify α).piece t).val.map f
        (DCAG.degCast (F := fun q : ℤ ↦ ((((A.sheafify α).piece q).val.obj U : Type a))) h z) =
      Hom.app (sheafifyUnit α (P t)) Y
        (DCAG.degCast (F := fun q : ℤ ↦ ((P q).obj Y : Type a)) h z₀) := by
  subst h
  exact hz.symm

/-- If a family satisfies the graded Leibniz rule, then so does its sheafification. -/
theorem sheafifyD_mul
    (hd : ∀ (n m : ℤ) (X : Cᵒᵖ) (x : (P n).obj X) (y : (P m).obj X),
      Hom.app (dPre (n + m)) X ((A.mul n m).app X x y) =
        DCAG.degCast (F := fun q : ℤ ↦ ((P q).obj X : Type a))
            (by ring : (n - 1) + m = n + m - 1)
            ((A.mul (n - 1) m).app X (Hom.app (dPre n) X x) y) +
          (Int.negOnePow n : ℤ) •
            DCAG.degCast (F := fun q : ℤ ↦ ((P q).obj X : Type a))
              (by ring : n + (m - 1) = n + m - 1)
              ((A.mul n (m - 1)).app X x (Hom.app (dPre m) X y)))
    (n m : ℤ) (U : Cᵒᵖ) (a : ((A.sheafify α).piece n).val.obj U)
    (b : ((A.sheafify α).piece m).val.obj U) :
    (A.sheafifyD α dPre (n + m)).val.app U (((A.sheafify α).mul n m).app U a b) =
      DCAG.degCast (F := fun q : ℤ ↦ ((((A.sheafify α).piece q).val.obj U : Type a)))
          (by ring : (n - 1) + m = n + m - 1)
          (((A.sheafify α).mul (n - 1) m).app U
            ((A.sheafifyD α dPre n).val.app U a) b) +
        (Int.negOnePow n : ℤ) •
          DCAG.degCast (F := fun q : ℤ ↦ ((((A.sheafify α).piece q).val.obj U : Type a)))
            (by ring : n + (m - 1) = n + m - 1)
            (((A.sheafify α).mul n (m - 1)).app U a
              ((A.sheafifyD α dPre m).val.app U b)) := by
  refine DCAG.eq_of_isSeparated ((A.sheafify α).piece (n + m - 1))
    (J.intersection_covering (liftSieve_mem α (P n) a) (liftSieve_mem α (P m) b)) ?_
  rintro Y f ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩
  have ha : Hom.app (sheafifyUnit α (P n)) (op Y) a₀ =
    ((A.sheafify α).piece n).val.map f.op a := ha₀
  have hb : Hom.app (sheafifyUnit α (P m)) (op Y) b₀ =
    ((A.sheafify α).piece m).val.map f.op b := hb₀
  have hL : ((A.sheafify α).piece (n + m - 1)).val.map f.op
        ((A.sheafifyD α dPre (n + m)).val.app U (((A.sheafify α).mul n m).app U a b)) =
      Hom.app (sheafifyUnit α (P (n + m - 1))) (op Y)
        (Hom.app (dPre (n + m)) (op Y) ((A.mul n m).app (op Y) a₀ b₀)) :=
    ((naturality_apply (A.sheafifyD α dPre (n + m)).val f.op _).symm.trans
      (congrArg ((A.sheafifyD α dPre (n + m)).val.app (op Y))
        (A.sheafify_mul_restrict α n m f.op a b a₀ b₀ ha hb))).trans
      (A.sheafifyD_unit α dPre (n + m) (op Y) _)
  have hR₁ := A.restrict_degCast_unit α (by ring : (n - 1) + m = n + m - 1) f.op
    (((A.sheafify α).mul (n - 1) m).app U ((A.sheafifyD α dPre n).val.app U a) b)
    ((A.mul (n - 1) m).app (op Y) (Hom.app (dPre n) (op Y) a₀) b₀)
    (A.sheafify_mul_restrict α (n - 1) m f.op _ b (Hom.app (dPre n) (op Y) a₀) b₀
      (A.sheafifyD_lift α dPre n f.op a a₀ ha) hb).symm
  have hR₂ := A.restrict_degCast_unit α (by ring : n + (m - 1) = n + m - 1) f.op
    (((A.sheafify α).mul n (m - 1)).app U a ((A.sheafifyD α dPre m).val.app U b))
    ((A.mul n (m - 1)).app (op Y) a₀ (Hom.app (dPre m) (op Y) b₀))
    (A.sheafify_mul_restrict α n (m - 1) f.op a _ a₀ (Hom.app (dPre m) (op Y) b₀) ha
      (A.sheafifyD_lift α dPre m f.op b b₀ hb)).symm
  rw [hL, map_add, map_zsmul, hR₁, hR₂, hd n m (op Y) a₀ b₀, map_add]
  exact congrArg _ (map_zsmul ..)

/-- The morphism `sheafifyD` from degree `i` to degree `j` if `i = j + 1`, else zero. -/
noncomputable def sheafifyDRel (i j : ℤ) :
    (A.sheafify α).piece i ⟶ (A.sheafify α).piece j :=
  if h : j + 1 = i then
    A.sheafifyD α dPre i ≫
      eqToHom (congrArg (A.sheafify α).piece (by lia : i - 1 = j))
  else 0

/-- `sheafifyDRel` is zero if `i ≠ j + 1`. -/
theorem sheafifyDRel_eq_zero {i j : ℤ} (h : ¬ j + 1 = i) :
    A.sheafifyDRel α dPre i j = 0 :=
  dite_eq_right_of_eq_false (eq_false h)

/-- `sheafifyDRel` from degree `n` to degree `n - 1` is `sheafifyD`. -/
theorem sheafifyDRel_self (n : ℤ) :
    A.sheafifyDRel α dPre n (n - 1) = A.sheafifyD α dPre n := by
  rw [sheafifyDRel,
    dite_eq_left_of_eq_true (eq_true (by lia : n - 1 + 1 = n))]
  simp

/-- The chain complex of a sheafified graded algebra with a differential `d` of degree `-1` with `d²
= 0`. -/
noncomputable def sheafifyChain (hsq : ∀ n : ℤ, dPre n ≫ dPre (n - 1) = 0) :
    ChainComplex (SheafOfModules.{a} R) ℤ where
  X n := (A.sheafify α).piece n
  d := A.sheafifyDRel α dPre
  shape _ _ h := A.sheafifyDRel_eq_zero α dPre h
  d_comp_d' i j k hij hjk := by
    have hij₀ : j + 1 = i := hij
    have hjk₀ : k + 1 = j := hjk
    have hij' : i - 1 = j := by lia
    have hzero : A.sheafifyD α dPre i ≫ A.sheafifyD α dPre (i - 1) = 0 := by
      rw [show A.sheafifyD α dPre i ≫ A.sheafifyD α dPre (i - 1) =
          (sheafification α).map (dPre i ≫ dPre (i - 1)) from (Functor.map_comp _ _ _).symm,
        hsq i]
      exact (sheafification α).map_zero _ _
    rw [sheafifyDRel, dite_eq_left_of_eq_true (eq_true hij₀),
      sheafifyDRel, dite_eq_left_of_eq_true (eq_true hjk₀), Category.assoc,
      ← Category.assoc (eqToHom _) (A.sheafifyD α dPre j) _,
      ← Category.assoc (A.sheafifyD α dPre i) _ _,
      comp_eqToHom_comp (A.sheafifyD α dPre) hij',
      ← Category.assoc (A.sheafifyD α dPre i) (A.sheafifyD α dPre (i - 1)) _,
      hzero]
    simp

/-- The term of `sheafifyChain` in degree `n` is the degree-`n` piece. -/
theorem sheafifyChain_X (hsq : ∀ n : ℤ, dPre n ≫ dPre (n - 1) = 0) (n : ℤ) :
    (A.sheafifyChain α dPre hsq).X n = (A.sheafify α).piece n := rfl

/-- Up to the identifications `DCAG.GradedAlgebra.sheafifyChain_X`, the differential of
`DCAG.GradedAlgebra.sheafifyChain` from degree `n` to degree `n - 1` is
`DCAG.GradedAlgebra.sheafifyD`. -/
theorem sheafifyChain_d (hsq : ∀ n : ℤ, dPre n ≫ dPre (n - 1) = 0) (n : ℤ) :
    eqToHom (A.sheafifyChain_X α dPre hsq n).symm ≫
        (A.sheafifyChain α dPre hsq).d n (n - 1) ≫
          eqToHom (A.sheafifyChain_X α dPre hsq (n - 1)) =
      A.sheafifyD α dPre n := by
  exact (Category.id_comp (A.sheafifyDRel α dPre n (n - 1) ≫
      𝟙 ((A.sheafify α).piece (n - 1)))).trans
    ((Category.comp_id (A.sheafifyDRel α dPre n (n - 1))).trans
      (A.sheafifyDRel_self α dPre n))

end DCAG.GradedAlgebra
