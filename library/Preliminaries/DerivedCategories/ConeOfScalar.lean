/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ConeOfScalar.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Preliminaries.DerivedCategories.Elementary

/-!
# Scalars that annihilate the cone of a morphism

Let `C` be a pretriangulated category that is linear over a commutative ring `R`, with `R`-linear
shifts.

## Main results

* `CategoryTheory.Pretriangulated.sq_eq_zero_of_comp_mor₂_eq_zero_of_comp_mor₃_eq_zero`: an
  endomorphism of the third object of a distinguished triangle whose composites with the two
  adjacent morphisms are zero has square zero.
* `CategoryTheory.Pretriangulated.sq_eq_zero_of_cone_endomorphism`: let `Z` be a cone of an
  endomorphism `f` of `X`. An endomorphism of `Z` that forms with `f` and `f` a morphism of
  triangles has square zero.
* `CategoryTheory.Pretriangulated.sq_smul_id_eq_zero_of_cone_smul_id`: the cone of the
  multiplication by `r` on `X` is annihilated by `r ^ 2`.
* `CategoryTheory.Pretriangulated.pow_smul_id_eq_zero_of_distTriang`,
  `CategoryTheory.Pretriangulated.exists_pow_smul_id_eq_zero_of_distTriang`: if powers of `r`
  annihilate two objects of a distinguished triangle, then a power of `r` annihilates the third.

## References

* [Stacks Project, Tag 05QP](https://stacks.math.columbia.edu/tag/05QP)
* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle with the morphisms `g : Y ⟶ Z` and
`h : Z ⟶ X⟦1⟧`. If an endomorphism `c` of `Z` satisfies `g ≫ c = 0` and `c ≫ h = 0`, then
`c ≫ c = 0`. -/
theorem sq_eq_zero_of_comp_mor₂_eq_zero_of_comp_mor₃_eq_zero (T : Triangle C)
    (hT : T ∈ distTriang C) (c : T.obj₃ ⟶ T.obj₃) (h₂ : T.mor₂ ≫ c = 0)
    (h₃ : c ≫ T.mor₃ = 0) : c ≫ c = 0 := by
  let φ : TriangleMorphism T.rotate T.rotate :=
    { hom₁ := 0
      hom₂ := c
      hom₃ := 0
      comm₁ := h₂.trans zero_comp.symm
      comm₂ := comp_zero.trans h₃.symm
      comm₃ := by rw [Functor.map_zero]; exact comp_zero.trans zero_comp.symm }
  exact _root_.comp_middle_zero_of_endomorphisms T.rotate (rot_of_distTriang T hT) φ φ rfl rfl

/-- An endomorphism of a distinguished triangle that is zero on the first two objects has square
zero on the third. -/
theorem sq_eq_zero_of_hom₁_eq_zero_of_hom₂_eq_zero (T : Triangle C) (hT : T ∈ distTriang C)
    (φ : TriangleMorphism T T) (h₁ : φ.hom₁ = 0) (h₂ : φ.hom₂ = 0) :
    φ.hom₃ ≫ φ.hom₃ = 0 :=
  sq_eq_zero_of_comp_mor₂_eq_zero_of_comp_mor₃_eq_zero T hT φ.hom₃
    (by simp [φ.comm₂, h₂]) (by simp [← φ.comm₃, h₁])

/-- Let `X ⟶ X ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle with the morphisms `f`, `g`, `h`, and let `c`
be an endomorphism of `Z` with `g ≫ c = f ≫ g` and `c ≫ h = h ≫ f⟦1⟧`. Then `c ≫ c = 0`. -/
theorem sq_eq_zero_of_cone_endomorphism {X Z : C} (f : X ⟶ X) (g : X ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang C) (c : Z ⟶ Z) (hc₂ : g ≫ c = f ≫ g)
    (hc₃ : c ≫ h = h ≫ f⟦(1 : ℤ)⟧') : c ≫ c = 0 :=
  sq_eq_zero_of_comp_mor₂_eq_zero_of_comp_mor₃_eq_zero (Triangle.mk f g h) hT c
    (by simpa [hc₂] using comp_distTriang_mor_zero₁₂ _ hT)
    (by simpa [hc₃] using comp_distTriang_mor_zero₃₁ _ hT)

section Linear

variable {R : Type*} [CommRing R] [CategoryTheory.Linear R C]
  [∀ n : ℤ, Functor.Linear R (shiftFunctor C n)]

/-- If `(r • 𝟙 Z) ≫ (r • 𝟙 Z) = 0`, then `r ^ 2 • 𝟙 Z = 0`. -/
private theorem smul_id_sq_eq_zero_of_comp_self_eq_zero {D : Type*} [Category D] [Preadditive D]
    [CategoryTheory.Linear R D] (r : R) {Z : D}
    (h : (r • 𝟙 Z) ≫ (r • 𝟙 Z) = 0) : r ^ 2 • 𝟙 Z = 0 := by
  rwa [CategoryTheory.Linear.smul_comp, CategoryTheory.Linear.comp_smul, Category.id_comp,
    smul_smul, ← pow_two] at h

/-- The cone `Z` of the multiplication by `r` on `X` is annihilated by `r ^ 2`. -/
theorem sq_smul_id_eq_zero_of_cone_smul_id (r : R) {X Z : C} (g : X ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (r • 𝟙 X) g h ∈ distTriang C) : r ^ 2 • 𝟙 Z = 0 := by
  exact smul_id_sq_eq_zero_of_comp_self_eq_zero r
    (sq_eq_zero_of_cone_endomorphism (r • 𝟙 X) g h hT (r • 𝟙 Z) (by simp) (by simp))

/-- If `r` annihilates the first two objects of a distinguished triangle, then `r ^ 2` annihilates
the third. -/
theorem sq_smul_id_eq_zero_of_distTriang (r : R) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : r • 𝟙 T.obj₁ = 0) (h₂ : r • 𝟙 T.obj₂ = 0) : r ^ 2 • 𝟙 T.obj₃ = 0 := by
  exact smul_id_sq_eq_zero_of_comp_self_eq_zero r <| sq_eq_zero_of_hom₁_eq_zero_of_hom₂_eq_zero T hT
    { hom₁ := r • 𝟙 T.obj₁
      hom₂ := r • 𝟙 T.obj₂
      hom₃ := r • 𝟙 T.obj₃
      comm₁ := by simp
      comm₂ := by simp
      comm₃ := by simp } h₁ h₂

/-- If `r ^ m` and `r ^ n` annihilate the first two objects of a distinguished triangle, then
`r ^ (max m n * 2)` annihilates the third. -/
theorem pow_smul_id_eq_zero_of_distTriang (r : R) (T : Triangle C) (hT : T ∈ distTriang C)
    {m n : ℕ} (h₁ : r ^ m • 𝟙 T.obj₁ = 0) (h₂ : r ^ n • 𝟙 T.obj₂ = 0) :
    r ^ (max m n * 2) • 𝟙 T.obj₃ = 0 := by
  have hk : ∀ {X : C} {a : ℕ}, r ^ a • 𝟙 X = 0 → a ≤ max m n → r ^ max m n • 𝟙 X = 0 := by
    intro X a h ha
    rw [← Nat.sub_add_cancel ha, pow_add, mul_smul, h, smul_zero]
  rw [pow_mul]
  exact sq_smul_id_eq_zero_of_distTriang (r ^ max m n) T hT (hk h₁ (le_max_left _ _))
    (hk h₂ (le_max_right _ _))

/-- If powers of `r` annihilate the first two objects of a distinguished triangle, then a power of
`r` annihilates the third. -/
theorem exists_pow_smul_id_eq_zero_of_distTriang (r : R) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : ∃ m : ℕ, r ^ m • 𝟙 T.obj₁ = 0) (h₂ : ∃ n : ℕ, r ^ n • 𝟙 T.obj₂ = 0) :
    ∃ k : ℕ, r ^ k • 𝟙 T.obj₃ = 0 :=
  let ⟨_, hm⟩ := h₁
  let ⟨_, hn⟩ := h₂
  ⟨_, pow_smul_id_eq_zero_of_distTriang r T hT hm hn⟩

end Linear

end CategoryTheory.Pretriangulated

end
