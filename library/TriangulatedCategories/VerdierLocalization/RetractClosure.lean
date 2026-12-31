/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import Preliminaries.DerivedCategories.Quotient

/-!
# Direct summands of the objects of a triangulated subcategory

Let `P` be a triangulated subcategory of a triangulated category.  The direct summands of its
objects form the smallest thick subcategory containing `P`.  If `X` is a direct summand of an object
of `P`, then `X ⊞ X⟦1⟧` lies in `P`.

## Main results

* `CategoryTheory.ObjectProperty.isLeast_retractClosure`: the smallest thick subcategory.
* `CategoryTheory.ObjectProperty.isRetractDense_iff_eq_top_of_isLeast`: `P` is dense if and only if
  this subcategory is everything.
* `CategoryTheory.ObjectProperty.prop_biprod_shift_of_prop_biprod`,
  `CategoryTheory.ObjectProperty.IsRetractDense.prop_biprod_shift`: the objects `X ⊞ X⟦1⟧`.

## References

* [Lan26m] P. Lank, Lemma 3.3.
* [Stacks] The Stacks Project, Tags 05QS and 05RK.

## Tags

triangulated category, thick subcategory, direct summand, dense subcategory
-/

public section

namespace CategoryTheory

open Limits Pretriangulated

namespace Pretriangulated

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The cone of the zero endomorphism of `X` is `X ⊞ X⟦1⟧`. -/
theorem nonempty_iso_biprod_shift_of_distTriang_zero {X Z : C} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (0 : X ⟶ X) g h ∈ distTriang C) : Nonempty (Z ≅ X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (rot_of_distTriang _ hT)
    (show -(0 : X ⟶ X)⟦(1 : ℤ)⟧' = 0 by simp)
  exact ⟨e⟩

/-- The direct sum of the triangles of `0 : X ⟶ X` and of `𝟙 Y`: if `Z` is a cone of the
endomorphism `0 ⊞ 𝟙` of `X ⊞ Y`, then `Z` is isomorphic to `X ⊞ X⟦1⟧` ([Stacks, Tag 05QS],
Mathlib's `CategoryTheory.Pretriangulated.productTriangle_distinguished`). -/
theorem nonempty_iso_biprod_shift_of_distTriang_map {X Y Z : C} {g : X ⊞ Y ⟶ Z}
    {h : Z ⟶ (X ⊞ Y)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (biprod.map (0 : X ⟶ X) (𝟙 Y)) g h ∈ distTriang C) :
    Nonempty (Z ≅ X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨W, a, b, hW⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  let T : WalkingPair → Triangle C :=
    fun j ↦ WalkingPair.casesOn j (Triangle.mk (0 : X ⟶ X) a b) (contractibleTriangle Y)
  have hP := productTriangle_distinguished T fun j ↦ by
    cases j
    exacts [hW, contractible_distinguished Y]
  let e (F : WalkingPair → C) : F .left ⊞ F .right ≅ ∏ᶜ F :=
    { hom := Pi.lift fun j ↦ WalkingPair.casesOn j biprod.fst biprod.snd
      inv := biprod.lift (Pi.π F .left) (Pi.π F .right)
      hom_inv_id := by ext <;> simp
      inv_hom_id := by ext j; cases j <;> simp }
  have he {F G : WalkingPair → C} (f : ∀ j, F j ⟶ G j) :
      biprod.map (f .left) (f .right) ≫ (e G).hom = (e F).hom ≫ Limits.Pi.map f := by
    ext j <;> cases j <;> simp [e]
  obtain ⟨i⟩ := nonempty_iso_biprod_shift_of_distTriang_zero hW
  let t := isoTriangleOfIso₁₂ _ _ hT hP (e fun j ↦ (T j).obj₁) (e fun j ↦ (T j).obj₂)
    (he fun j ↦ (T j).mor₁)
  exact ⟨Triangle.π₃.mapIso t ≪≫ (e fun j ↦ (T j).obj₃).symm ≪≫
    (isoBiprodZero (isZero_zero C)).symm ≪≫ i⟩

end Pretriangulated

namespace ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)

/-- The closure under retracts consists of the direct summands of the objects of `P`. -/
theorem retractClosure_iff_exists_isoClosure_biprod (X : C) :
    P.retractClosure X ↔ ∃ Y, P.isoClosure (X ⊞ Y) := by
  exact ⟨fun ⟨Y, hY, ⟨r⟩⟩ ↦ r.exists_biprod_iso.imp fun _ ⟨e⟩ ↦ ⟨Y, hY, ⟨e.symm⟩⟩,
    fun ⟨Y, Z, hZ, ⟨e⟩⟩ ↦ ⟨Z, hZ, ⟨⟨biprod.inl ≫ e.hom, e.inv ≫ biprod.fst, by simp⟩⟩⟩⟩

/-- **Lemma 3.3** (`lem:summand`), (1): the direct summands of the objects of a triangulated
subcategory `P` form the smallest thick subcategory containing `P` ([Stacks, Tag 05RK],
AxiomMath's
`CategoryTheory.ObjectProperty.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel`).

Source statement: "Let $\mathcal{E}$ be a triangulated subcategory of a triangulated category
$\mathcal{B}$. [...] The direct summands of the objects of $\mathcal{E}$ form the smallest thick
subcategory of $\mathcal{B}$ containing $\mathcal{E}$." -/
@[paper Lan26m "lem:summand-thick"]
theorem isLeast_retractClosure [IsTriangulated C] [P.IsTriangulated] :
    IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T}
      P.retractClosure := by
  obtain ⟨h, ⟨-, ht, -, -⟩, -⟩ :=
    P.kernel_iff_exists_isoClosure_biprod_and_isLeast_kernel P.trW.Q
  have e : P.trW.Q.kernel = P.retractClosure := by
    ext X
    exact (h X).trans (P.retractClosure_iff_exists_isoClosure_biprod X).symm
  exact ⟨⟨e ▸ ht, inferInstance, P.le_retractClosure⟩, fun T ⟨_, _, hT⟩ ↦
    (monotone_retractClosure hT).trans T.retractClosure_eq_self.le⟩

/-- **Lemma 3.3** (`lem:summand`), the last claim of (1): a triangulated subcategory `P` is dense if
and only if the smallest thick subcategory `T` containing `P` is everything.

Source statement: "In particular, $\mathcal{E}$ is dense if, and only if, this thick subcategory is
$\mathcal{B}$." -/
@[paper Lan26m "lem:summand-thick" "(density)"]
theorem isRetractDense_iff_eq_top_of_isLeast [IsTriangulated C] [P.IsTriangulated]
    {T : ObjectProperty C}
    (hT : IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T} T) :
    P.IsRetractDense ↔ T = ⊤ := by
  rw [isRetractDense_iff_retractClosure_eq_top, hT.unique P.isLeast_retractClosure]

variable {P} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- **Lemma 3.3** (`lem:summand`), (2): if `X ⊞ Y` lies in a triangulated subcategory `P`, then so
does `X ⊞ X⟦1⟧`, the cone of the endomorphism `0 ⊞ 𝟙` of `X ⊞ Y`.

Source statement: "Let $b$ and $b^\prime$ be objects of $\mathcal{B}$ with $b \oplus b^\prime \in
\mathcal{E}$. Then $b \oplus b[1] \in \mathcal{E}$." -/
@[paper Lan26m "lem:summand-dense"]
theorem prop_biprod_shift_of_prop_biprod {X Y : C} (h : P (X ⊞ Y)) : P (X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨Z, a, b, hT⟩ := distinguished_cocone_triangle (biprod.map (0 : X ⟶ X) (𝟙 Y))
  obtain ⟨e⟩ := nonempty_iso_biprod_shift_of_distTriang_map hT
  exact P.prop_of_iso e (P.ext_of_isTriangulatedClosed₃ _ hT h h)

/-- **Lemma 3.3** (`lem:summand`), the last claim of (2): if a triangulated subcategory `P` is
dense, then it contains `X ⊞ X⟦1⟧` for every object `X`.

Source statement: "In particular, if $\mathcal{E}$ is dense, then $b \oplus b[1] \in \mathcal{E}$
for every object $b$ of $\mathcal{B}$." -/
@[paper Lan26m "lem:summand-dense" "(density)"]
theorem IsRetractDense.prop_biprod_shift (hP : P.IsRetractDense) (X : C) :
    P (X ⊞ X⟦(1 : ℤ)⟧) := by
  obtain ⟨Y, Z, hY, ⟨e⟩⟩ := P.isRetractDense_iff_exists_biprod_iso.1 hP X
  exact prop_biprod_shift_of_prop_biprod (P.prop_of_iso e hY)

end ObjectProperty

end CategoryTheory
