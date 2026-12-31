/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/TotalSingleRow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex

/-!
# The total complex of a double complex with one row

Let `W` be a cochain complex in an additive category. The total complex of the double complex with
the single row `W` in degree `q` is `W⟦-q⟧`.

## Main definitions

* `DCAG.TotalSingleRow.singleRow`: the double complex with the single row `W` in degree `q`.
* `DCAG.TotalSingleRow.totalSingleRowUnit`: the morphism from `W⟦-q⟧` to its total complex.

## Main results

* `DCAG.TotalSingleRow.isIso_totalSingleRowUnit`: this morphism is an isomorphism.
* `DCAG.TotalSingleRow.acyclic_total_singleRow`: if `W` is acyclic, then so is the total complex.

## Implementation notes

The differential of the total complex is that of `W`, and the one of `W⟦-q⟧` is `(-1)^q` times it.
The isomorphism is therefore multiplied by `(-1)^(qn)` in degree `n`.

## References

* [Stacks Project, Tag 012Z](https://stacks.math.columbia.edu/tag/012Z)
* [Stacks Project, Tag 06YQ](https://stacks.math.columbia.edu/tag/06YQ)
-/

@[expose] public section

open CategoryTheory Limits HomologicalComplex

namespace DCAG.TotalSingleRow

noncomputable section

variable {A : Type*} [Category A] [Preadditive A]

/-- The differential of a total complex on a summand, with variables for the successors of the
degrees. -/
lemma ιTotal_d_up_ℤ' (Z : HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [Z.HasTotal (ComplexShape.up ℤ)] (p p' r r' n n' : ℤ)
    (hp : p + 1 = p') (hr : r + 1 = r') (h : p + r = n) (hn : n + 1 = n') :
    Z.ιTotal (ComplexShape.up ℤ) p r n h ≫ (Z.total (ComplexShape.up ℤ)).d n n' =
      (Z.d p p').f r ≫ Z.ιTotal (ComplexShape.up ℤ) p' r n' (by dsimp; lia) +
        p.negOnePow • ((Z.X p).d r r' ≫
          Z.ιTotal (ComplexShape.up ℤ) p r' n' (by dsimp; lia)) := by
  rw [Z.total_d, Preadditive.comp_add, Z.ι_D₁, Z.ι_D₂,
    Z.d₁_eq (ComplexShape.up ℤ) (i₁ := p) (i₁' := p') hp r n' (by dsimp; lia),
    Z.d₂_eq (ComplexShape.up ℤ) p (i₂ := r) (i₂' := r') hr n' (by dsimp; lia)]
  simp

/-- The product of an isomorphism with a unit of `ℤ` is an isomorphism. -/
lemma isIso_units_zsmul {X Y : A} (u : ℤˣ) (f : X ⟶ Y) [IsIso f] : IsIso (u • f) := by
  refine ⟨(u⁻¹ : ℤˣ) • inv f, ?_, ?_⟩ <;>
    simp [Units.smul_def, smul_smul, ← Units.val_mul]

section Naturality

variable {B' D' : Type*} [Category B'] [Category D'] [Preadditive B'] [Preadditive D']
  [HasZeroObject B'] [HasZeroObject D']

/-- The isomorphism `HomologicalComplex.singleMapHomologicalComplex` is natural in the functor. -/
lemma singleMapHomologicalComplex_naturality {Φ Ψ : B' ⥤ D'} [Φ.Additive] [Ψ.Additive]
    (α : Φ ⟶ Ψ) (q : ℤ) (M : B') :
    ((HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.up ℤ) q).app M).hom ≫
        (HomologicalComplex.single D' (ComplexShape.up ℤ) q).map (α.app M) =
      (NatTrans.mapHomologicalComplex α (ComplexShape.up ℤ)).app
          ((HomologicalComplex.single B' (ComplexShape.up ℤ) q).obj M) ≫
        ((HomologicalComplex.singleMapHomologicalComplex Ψ (ComplexShape.up ℤ) q).app
          M).hom := by
  refine HomologicalComplex.hom_ext _ _ (fun r ↦ ?_)
  by_cases hr : r = q
  · obtain rfl := hr.symm
    have hnat := α.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q M).hom
    simp only [HomologicalComplex.comp_f, Iso.app_hom,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, NatTrans.mapHomologicalComplex_app_f,
      Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hnat]
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) q (Ψ.obj M) r
      hr).eq_of_tgt _ _

end Naturality

variable [HasZeroObject A]

/-- The double complex with the single row `W` in degree `q`. -/
noncomputable abbrev singleRow (W : CochainComplex A ℤ) (q : ℤ) :
    HomologicalComplex₂ A (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((HomologicalComplex.single A (ComplexShape.up ℤ) q).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj W

variable (W : CochainComplex A ℤ) (q : ℤ)

/-- The double complex `singleRow W q` is zero outside the row `q`. -/
lemma isZero_singleRow_X_X (p r : ℤ) (hr : r ≠ q) : IsZero (((singleRow W q).X p).X r) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) q (W.X p) r hr

section HasTotal

variable [(singleRow W q).HasTotal (ComplexShape.up ℤ)]

/-- The projection of the total complex of `singleRow W q` in degree `n` to `W^(n-q)`. -/
noncomputable def totalSingleRowDesc (n : ℤ) :
    ((singleRow W q).total (ComplexShape.up ℤ)).X n ⟶
      ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-q)).obj W).X n :=
  (singleRow W q).totalDesc (fun p r h ↦
    if hr : r = q then
      eqToHom (by
        have h' : p + r = n := h
        obtain rfl := hr.symm
        obtain rfl : p = n + -q := by lia
        rfl) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + -q))).hom
    else (isZero_singleRow_X_X W q p r hr).to_ _)

/-- The composite of the inclusion of the summand of bidegree `(n - q, q)` with `totalSingleRowDesc`
is the isomorphism of this summand with `W^(n-q)`. -/
@[reassoc]
lemma ι_totalSingleRowDesc (n : ℤ) :
    (singleRow W q).ιTotal (ComplexShape.up ℤ) (n + -q) q n (by dsimp; lia) ≫
        totalSingleRowDesc W q n =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + -q))).hom := by
  rw [totalSingleRowDesc, HomologicalComplex₂.ι_totalDesc]
  simp

/-- The inclusion of the summand of bidegree `(n - q, q)` commutes with the differentials of `W` and
of the total complex. -/
private lemma inv_comp_ιTotal_d (n : ℤ) :
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + -q))).inv ≫
        (singleRow W q).ιTotal (ComplexShape.up ℤ) (n + -q) q n (by dsimp; lia)) ≫
        ((singleRow W q).total (ComplexShape.up ℤ)).d n (n + 1) =
      W.d (n + -q) (n + 1 + -q) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + 1 + -q))).inv ≫
          (singleRow W q).ιTotal (ComplexShape.up ℤ) (n + 1 + -q) q (n + 1) (by dsimp; lia) := by
  have hd2 : ((singleRow W q).X (n + -q)).d q (q + 1) = 0 :=
    HomologicalComplex.single_obj_d _ _ _ _ _
  have hd1 : ((singleRow W q).d (n + -q) (n + 1 + -q)).f q =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + -q))).hom ≫
        W.d (n + -q) (n + 1 + -q) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + 1 + -q))).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [Category.assoc,
    ιTotal_d_up_ℤ' (singleRow W q) (n + -q) (n + 1 + -q) q (q + 1) n (n + 1)
      (by lia) rfl (by lia) rfl,
    hd1, hd2, zero_comp, smul_zero, add_zero]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The morphism from `W⟦-q⟧` to the total complex of the double complex with the single row `W` in
degree `q`. -/
noncomputable def totalSingleRowUnit :
    (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (-q)).obj W ⟶
      (singleRow W q).total (ComplexShape.up ℤ) where
  f n := (q * n).negOnePow •
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q (W.X (n + -q))).inv ≫
      (singleRow W q).ιTotal (ComplexShape.up ℤ) (n + -q) q n (by dsimp; lia))
  comm' n n' hnn' := by
    obtain rfl : n + 1 = n' := hnn'
    have hsign : (q * n).negOnePow = (-q).negOnePow * (q * (n + 1)).negOnePow := by
      rw [← Int.negOnePow_add, mul_add, mul_one, add_comm (q * n) q, neg_add_cancel_left]
    rw [Linear.units_smul_comp, inv_comp_ιTotal_d, CochainComplex.shiftFunctor_obj_d',
      Linear.units_smul_comp, Linear.comp_units_smul, smul_smul, ← hsign]

/-- The morphism `totalSingleRowUnit` is an isomorphism in each degree. -/
lemma isIso_totalSingleRowUnit_f (n : ℤ) : IsIso ((totalSingleRowUnit W q).f n) := by
  have h : IsIso ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) q
      (W.X (n + -q))).inv ≫
      (singleRow W q).ιTotal (ComplexShape.up ℤ) (n + -q) q n (by dsimp; lia)) := by
    refine ⟨totalSingleRowDesc W q n, ?_, ?_⟩
    · rw [Category.assoc, ι_totalSingleRowDesc]
      simp
    · refine HomologicalComplex₂.total.hom_ext (ComplexShape.up ℤ) (fun p r h ↦ ?_)
      by_cases hr : r = q
      · have h' : p + r = n := h
        obtain rfl := hr.symm
        obtain rfl : p = n + -q := by lia
        rw [Category.comp_id, ← Category.assoc, ι_totalSingleRowDesc, ← Category.assoc,
          Iso.hom_inv_id, Category.id_comp]
      · exact (isZero_singleRow_X_X W q p r hr).eq_of_src _ _
  exact isIso_units_zsmul _ _

/-- The morphism `totalSingleRowUnit` is an isomorphism. -/
lemma isIso_totalSingleRowUnit : IsIso (totalSingleRowUnit W q) := by
  have := isIso_totalSingleRowUnit_f W q
  exact HomologicalComplex.Hom.isIso_of_components _

end HasTotal

end

section Acyclic

noncomputable section

variable {A : Type*} [Category A] [Abelian A]

/-- If `W` is acyclic, then so is the total complex of the double complex with the single row `W` in
degree `q`. -/
lemma acyclic_total_singleRow (W : CochainComplex A ℤ) (q : ℤ)
    [(singleRow W q).HasTotal (ComplexShape.up ℤ)] (hW : W.Acyclic) :
    ((singleRow W q).total (ComplexShape.up ℤ)).Acyclic := by
  have := isIso_totalSingleRowUnit W q
  intro n
  refine HomologicalComplex.ExactAt.of_iso ?_ (asIso (totalSingleRowUnit W q))
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (hW (-q + n))).of_iso
    ((CochainComplex.ShiftSequence.shiftIso A (-q) n (-q + n) rfl).app W)

end

end Acyclic

end DCAG.TotalSingleRow

end
