/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.BundleChartPoint
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.DeterminantalPartners.UniversalSolutions

/-!
# A point of the determinantal partners outside the coordinate planes

Over an algebraically closed field in which $2$ is not zero, both determinantal partners have a
point whose image in $\mathbf{P}^3$ has no zero coordinate: the point over $(c : 1 : 1 : 1)$ with
$c^3 = -2$.

## Main results

* `DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen`: the first surface.
* `DCAG.DeterminantalPartners.exists_forall_mem_coordinateOpen_transpose`: the second one.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.RelativeProj

universe u

namespace DCAG.DeterminantalPartners

section Solution

variable {k : Type u} [Field k] {N E Q : (projectiveThreeSpace (Spec (.of k))).Modules}
  [Q.IsQuasicoherent] {σ : N ⟶ E}
  {A : Matrix (Fin 2) (Fin 2) (MvPolynomial CoordinateIndex.{u} ℤ)}
  (hA : HasCoordinateMatrix σ A) (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0)
  (hv : IsColimit (CokernelCofork.ofπ v w))

include hA w hv in
/-- A solution over the field gives a point of the projective bundle over the point of the
projective space with the coordinates of the solution. -/
private theorem exists_forall_mem_coordinateOpen_of_solution {j : CoordinateIndex.{u}} {i : Fin 2}
    {B : Type u} [CommRing B] {s : k →+* B} {x : CoordinateIndex.{u} → B} {l : Fin 2 → B}
    (h : IsUniversalSolution A j i s x l) (x' : CoordinateIndex.{u} → k) (l' : Fin 2 → k)
    (hxj : x' j = 1) (hli : l' i = 1) (hx' : ∀ n, x' n ≠ 0)
    (hr : ∀ r, evalMatrix A x' r 0 * l' 0 + evalMatrix A x' r 1 * l' 1 = 0) :
    ∃ y : projectiveBundle _ Q, ∀ j', projectiveBundleToBase _ Q y ∈
      coordinateOpen (Spec (.of k)) j' := by
  obtain ⟨m, hf, -, -, -, hc⟩ := exists_spec_isOpenImmersion_bundleChart hA v w hv j h
  obtain ⟨φ, ⟨-, hφ, -⟩, -⟩ := h.univ (RingHom.id k) x' l' hxj hli hr
  let a : Spec (.of k) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom φ)
  have hgf : Set.range (a ≫ m ≫ projectiveBundleToBase _ Q).base ⊆
      coordinateOpen (Spec (.of k)) j := by
    rintro _ ⟨t, rfl⟩
    exact hf ⟨_, rfl⟩
  have hcoord (n : CoordinateIndex.{u}) : pointCoordinate _ j hgf n = x' n := by
    rw [pointCoordinate, affineCoordinate_comp j _ _ hf hgf, hc n, ← hφ n]
    exact congrArg (fun f ↦ f.hom (x n)) (show (Scheme.ΓSpecIso (.of B)).inv ≫
      a.appTop ≫ (Scheme.ΓSpecIso (.of k)).hom = _ by
        rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc])
  exact ⟨(a ≫ m) (IsLocalRing.closedPoint k), fun j' ↦
    range_subset_coordinateOpen_of_pointCoordinate_ne_zero _ j hgf j' (hcoord j' ▸ hx' j')
      ⟨IsLocalRing.closedPoint k, rfl⟩⟩

end Solution

variable {k : Type u} [Field k] [IsAlgClosed k] (h₂ : (2 : k) ≠ 0)
  {N E Q : (projectiveThreeSpace (Spec (.of k))).Modules} [Q.IsQuasicoherent] {σ : N ⟶ E}
  (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0) (hv : IsColimit (CokernelCofork.ofπ v w))
include h₂ w hv

omit w hv in
/-- There is a nonzero cube root of $-2$. -/
private theorem exists_pow_three_eq_neg_two : ∃ c : k, c ≠ 0 ∧ c ^ 3 = -2 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : k) three_pos
  refine ⟨c, ?_, hc⟩
  rintro rfl
  exact h₂ (by linear_combination hc)

/-- The first surface has a point whose image in $\mathbf{P}^3$ has no zero coordinate. -/
theorem exists_forall_mem_coordinateOpen (hA : HasCoordinateMatrix σ partnerMatrix) :
    ∃ y : projectiveBundle _ Q, ∀ j, projectiveBundleToBase _ Q y ∈
      coordinateOpen (Spec (.of k)) j := by
  obtain ⟨c, hc0, hc⟩ := exists_pow_three_eq_neg_two h₂
  refine exists_forall_mem_coordinateOpen_of_solution hA v w hv
    (isUniversalSolution_singularChart k) (coordinateVector c 1 1 1) ![2 / c, 1] rfl rfl ?_ ?_
  · rw [forall_coordinateIndex]
    exact ⟨hc0, one_ne_zero, one_ne_zero, one_ne_zero⟩
  · rw [partnerMatrix_relations_iff]
    simp only [coordinateVector, Matrix.cons_val]
    constructor
    · field_simp
      ring
    · field_simp
      linear_combination hc

/-- The second surface has a point whose image in $\mathbf{P}^3$ has no zero coordinate. -/
theorem exists_forall_mem_coordinateOpen_transpose
    (hA : HasCoordinateMatrix σ partnerMatrix.transpose) :
    ∃ y : projectiveBundle _ Q, ∀ j, projectiveBundleToBase _ Q y ∈
      coordinateOpen (Spec (.of k)) j := by
  obtain ⟨c, hc0, hc⟩ := exists_pow_three_eq_neg_two h₂
  refine exists_forall_mem_coordinateOpen_of_solution hA v w hv
    (isUniversalSolution_transposeChart k) (coordinateVector c 1 1 1) ![-1 / c, 1] rfl rfl ?_ ?_
  · rw [forall_coordinateIndex]
    exact ⟨hc0, one_ne_zero, one_ne_zero, one_ne_zero⟩
  · rw [partnerMatrix_transpose_relations_iff]
    simp only [coordinateVector, Matrix.cons_val]
    constructor
    · field_simp
      ring
    · field_simp
      linear_combination hc

end DCAG.DeterminantalPartners
