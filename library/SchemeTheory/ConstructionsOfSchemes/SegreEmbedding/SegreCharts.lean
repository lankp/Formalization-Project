/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SegreEmbedding/SegreCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.SegrePresentation

/-!
# The standard charts of `Proj` of the Segre product

The loci `D₊(x_i y_j)` are affine and cover `Proj` of the Segre product.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace DCAG.AlgebraicGeometry.SegreCharts

universe v u

variable (R : Type u) [CommRing R] (X Y : Type v)
  [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)]

/-- The generator `x_i * y_j`, as an element of the Segre product. -/
noncomputable def genSub (p : X × Y) :
    DCAG.RingTheory.SegreProduct.segre R X Y :=
  ⟨DCAG.RingTheory.SegreProduct.gen R X Y p,
    DCAG.RingTheory.SegreProduct.gen_mem_segre R X Y p⟩

omit [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
/-- The generator `x_i * y_j` lies in degree one of the Segre product. -/
theorem genSub_mem_grading_one (p : X × Y) :
    genSub R X Y p ∈ DCAG.RingTheory.SegreProduct.grading R X Y 1 :=
  DCAG.RingTheory.SegreProduct.gen_mem R X Y p

/-! ### The standard charts cover `Proj` of the Segre product -/

open DCAG.RingTheory.SegreProduct in
/-- A product of generators, as an element of the Segre product. -/
noncomputable def genSubProd (l : List (X × Y)) : segre R X Y :=
  (l.map (genSub R X Y)).prod

omit [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
open DCAG.RingTheory.SegreProduct in
/-- A product of generators of the Segre product is, in the ambient polynomial ring, the
corresponding product of the polynomials `x_i * y_j`. -/
theorem val_genSubProd (l : List (X × Y)) :
    ((genSubProd R X Y l : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      (l.map (gen R X Y)).prod := by
  rw [show ((genSubProd R X Y l : segre R X Y) : MvPolynomial (X ⊕ Y) R) =
      (segre R X Y).val (genSubProd R X Y l) from rfl, genSubProd, map_list_prod,
    List.map_map]
  rfl

omit [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
open DCAG.RingTheory.SegreProduct in
/-- A nonempty product of generators lies in the ideal they generate. -/
theorem genSubProd_cons_mem_span (p : X × Y) (l : List (X × Y)) :
    genSubProd R X Y (p :: l) ∈ Ideal.span (Set.range (genSub R X Y)) := by
  rw [genSubProd, List.map_cons, List.prod_cons]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨p, rfl⟩)

omit [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
open DCAG.RingTheory.SegreProduct in
/-- Every element of positive degree of the Segre product lies in the image of the ideal generated
by the `x_i * y_j`. -/
theorem gradePiece_le_map_span (d : ℕ) (hd : 0 < d) :
    gradePiece R X Y d ≤
      Submodule.map (segre R X Y).val.toLinearMap
        (Submodule.restrictScalars R (Ideal.span (Set.range (genSub R X Y)))) := by
  classical
  intro a ha
  have key : ∑ α ∈ a.support,
      (MvPolynomial.monomial α (a.coeff α) : MvPolynomial (X ⊕ Y) R) ∈
        Submodule.map (segre R X Y).val.toLinearMap
          (Submodule.restrictScalars R (Ideal.span (Set.range (genSub R X Y)))) := by
    refine Submodule.sum_mem _ fun α hα ↦ ?_
    have hne := MvPolynomial.mem_support_iff.mp hα
    obtain ⟨l, hlen, hl⟩ :=
      exists_list_prod_eq_monomial R X Y d α (ha.1 hne) (ha.2 hne)
    rcases l with _ | ⟨q, l'⟩
    · rw [List.length_nil] at hlen
      lia
    refine ⟨algebraMap R (segre R X Y) (a.coeff α) *
      genSubProd R X Y (q :: l'), Ideal.mul_mem_left _ _
        (genSubProd_cons_mem_span R X Y q l'), ?_⟩
    rw [AlgHom.toLinearMap_apply, map_mul, AlgHom.commutes, Subalgebra.coe_val,
      val_genSubProd, ← hl, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
  rwa [← a.as_sum] at key

omit [GradedAlgebra (DCAG.RingTheory.SegreProduct.grading R X Y)] in
open DCAG.RingTheory.SegreProduct in
/-- Every element of a positive-degree component of the Segre product lies in the ideal generated
by the `x_i * y_j`. -/
theorem mem_span_genSub_of_mem_grading {d : ℕ} (hd : 0 < d)
    {s : segre R X Y} (hs : s ∈ grading R X Y d) :
    s ∈ Ideal.span (Set.range (genSub R X Y)) := by
  obtain ⟨t, ht, hts⟩ := gradePiece_le_map_span R X Y d hd hs
  exact Subtype.ext hts ▸ ht

open DCAG.RingTheory.SegreProduct in
/-- The generators `x_i * y_j` generate the irrelevant ideal. -/
theorem irrelevant_le_span_genSub :
    (HomogeneousIdeal.irrelevant (grading R X Y)).toIdeal ≤
      Ideal.span (Set.range (genSub R X Y)) :=
  (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr fun _ hi _ hs ↦
    mem_span_genSub_of_mem_grading R X Y hi hs

open DCAG.RingTheory.SegreProduct in
/-- The standard charts `D₊(x_i y_j)` cover `Proj` of the Segre product. -/
theorem iSup_basicOpen_genSub_eq_top :
    ⨆ p : X × Y, AlgebraicGeometry.Proj.basicOpen (grading R X Y) (genSub R X Y p) = ⊤ :=
  AlgebraicGeometry.Proj.iSup_basicOpen_eq_top _ _ (irrelevant_le_span_genSub R X Y)

end DCAG.AlgebraicGeometry.SegreCharts
