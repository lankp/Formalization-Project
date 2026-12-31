/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.CoordinateMatrixChart

/-!
# Points of the projective bundle of a cokernel on the projective space

Let $Q$ be the cokernel, on the projective space over a scheme, of a morphism given by a two by two
matrix $A$ of polynomials in the coordinates. A point of $\mathbf{P}(Q)$ with values in a field is a
point $x$ of the projective space with a nonzero solution of $A(x) l = 0$, up to scalars.

## Main definitions

* `DCAG.RelativeProj.pointCoordinate`: the coordinates of a point of the projective space.
* `DCAG.RelativeProj.IsNormalizedSolution`: a nonzero solution with a coordinate equal to `1`.

## Main results

* `DCAG.RelativeProj.exists_isNormalizedSolution`: the solution of a point.
* `DCAG.RelativeProj.exists_mem_bundleChart`: the open subsets $l_0 \ne 0$ and $l_1 \ne 0$ cover
  the inverse image of $x_j \ne 0$.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial

universe u

namespace DCAG.RelativeProj

/-- `l` is a nonzero solution of $A(x) l = 0$ over a field, normalized so that a coordinate is `1`.
-/
def IsNormalizedSolution {F : Type*} [Field F] {I : Type*}
    (A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)) (x : I → F) (l : Fin 2 → F) : Prop :=
  (l 0 = 1 ∨ l 1 = 1) ∧ ∀ r, evalMatrix A x r 0 * l 0 + evalMatrix A x r 1 * l 1 = 0

variable {S : Scheme.{u}} {I : Type u} [DecidableEq I]
  {N E Q : (projectiveBundle S (freeModule (T := S) I)).Modules} [Q.IsQuasicoherent]
  {σ : N ⟶ E} {A : Matrix (Fin 2) (Fin 2) (MvPolynomial I ℤ)} (hA : HasCoordinateMatrix σ A)
  (v : E ⟶ Q) [Epi v] (w : σ ≫ v = 0)

section

variable {F : Type u} [Field F]

/-- The coordinates $x_n/x_j$ of a point with values in a field. -/
def pointCoordinate (f : Spec (.of F) ⟶ projectiveBundle S (freeModule (T := S) I)) (j : I)
    (hf : Set.range f.base ⊆ coordinateOpen S j) (n : I) : F :=
  (Scheme.ΓSpecIso (.of F)).hom (affineCoordinate j f hf n)

/-- A function on the spectrum of a field with nonzero value is a unit. -/
private theorem isUnit_of_hom_ne_zero (a : Γ(Spec (.of F), ⊤))
    (h : (Scheme.ΓSpecIso (.of F)).hom a ≠ 0) : IsUnit a := by
  have h1 : IsUnit ((Scheme.ΓSpecIso (.of F)).hom a : F) := IsUnit.mk0 _ h
  have h2 := h1.map (Scheme.ΓSpecIso (.of F)).inv.hom
  have h3 : (Scheme.ΓSpecIso (.of F)).inv ((Scheme.ΓSpecIso (.of F)).hom a) = a :=
    congrArg (fun φ ↦ φ.hom a) (Scheme.ΓSpecIso (.of F)).hom_inv_id
  exact h3 ▸ h2

theorem pointCoordinate_self (f : Spec (.of F) ⟶ projectiveBundle S (freeModule (T := S) I)) (j : I)
    (hf : Set.range f.base ⊆ coordinateOpen S j) : pointCoordinate f j hf j = 1 := by
  rw [pointCoordinate, affineCoordinate_self]
  exact map_one (Scheme.ΓSpecIso (.of F)).hom.hom

/-- A point at which $x_{j'}/x_j$ is not zero is in the open subset $x_{j'} \ne 0$. -/
theorem range_subset_coordinateOpen_of_pointCoordinate_ne_zero
    (f : Spec (.of F) ⟶ projectiveBundle S (freeModule (T := S) I)) (j : I)
    (hf : Set.range f.base ⊆ coordinateOpen S j) (j' : I) (h : pointCoordinate f j hf j' ≠ 0) :
    Set.range f.base ⊆ coordinateOpen S j' :=
  range_subset_coordinateOpen_of_isUnit j f hf j' (isUnit_of_hom_ne_zero _ h)

variable (g : Spec (.of F) ⟶ projectiveBundle _ Q)

include w in
/-- A point of $\mathbf{P}(Q)$ gives a normalized solution at the coordinates of its image; it is in
the chart of each coordinate that is not zero. -/
theorem exists_isNormalizedSolution (j : I)
    (hf : Set.range (g ≫ projectiveBundleToBase _ Q).base ⊆ coordinateOpen S j) :
    ∃ l : Fin 2 → F, IsNormalizedSolution A (pointCoordinate _ j hf) l ∧
      ∀ i, l i ≠ 0 → Set.range g.base ⊆ bundleChart hA v j i := by
  obtain ⟨l, h1, h2, h3⟩ := exists_solution_of_range_subset hA v w j g hf
  let ε := (Scheme.ΓSpecIso (.of F)).hom.hom
  refine ⟨fun i ↦ ε (l i), ⟨?_, fun r ↦ ?_⟩, fun i hi ↦ h3 i (isUnit_of_hom_ne_zero _ hi)⟩
  · exact h1.imp (fun h ↦ (congrArg ε h).trans (map_one ε))
      (fun h ↦ (congrArg ε h).trans (map_one ε))
  · have := congrArg ε (h2 r)
    rw [map_add, map_mul, map_mul, map_evalMatrix, map_evalMatrix, map_zero] at this
    exact this

end

include w in
/-- The two charts $l_0 \ne 0$ and $l_1 \ne 0$ of the projective line cover the inverse image of
$x_j \ne 0$. -/
theorem exists_mem_bundleChart (y : projectiveBundle _ Q) (j : I)
    (hy : projectiveBundleToBase _ Q y ∈ coordinateOpen S j) :
    ∃ i, y ∈ bundleChart hA v j i := by
  let g := (projectiveBundle _ Q).fromSpecResidueField y
  have hg (s) : g s = y := (projectiveBundle _ Q).fromSpecResidueField_apply y s
  have hf : Set.range (g ≫ projectiveBundleToBase _ Q).base ⊆ coordinateOpen S j := by
    rintro _ ⟨s, rfl⟩
    exact (congrArg (fun t ↦ projectiveBundleToBase _ Q t ∈ coordinateOpen S j) (hg s)).mpr hy
  obtain ⟨l, h1, h2⟩ := exists_isNormalizedSolution hA v w g j hf
  have h (i : Fin 2) (hi : l i = 1) : y ∈ bundleChart hA v j i :=
    h2 i (hi ▸ one_ne_zero) ⟨IsLocalRing.closedPoint _, hg _⟩
  exact h1.1.elim (fun hi ↦ ⟨0, h 0 hi⟩) fun hi ↦ ⟨1, h 1 hi⟩

end DCAG.RelativeProj
