/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/Triangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus

import Preliminaries.Tags.StacksAttribute

/-!
# Bounded homotopy categories

## Main definitions

* `HomotopyCategory.minus`: the objects of the homotopy category given by complexes bounded above.

## Main results

* `HomotopyCategory.isTriangulated_strictMap_quotient`: a class of complexes that contains zero and
  is stable under shifts and mapping cones gives a triangulated subcategory.
* `HomotopyCategory.isTriangulated_minus_bounded`: `K⁻(A)` and `K^b(A)` are triangulated
  subcategories of `K(A)`.

## References

* [Stacks Project, Tag 013H](https://stacks.math.columbia.edu/tag/013H)
* [Stacks Project, Tag 014Q](https://stacks.math.columbia.edu/tag/014Q)
* [Stacks Project, Tag 014R](https://stacks.math.columbia.edu/tag/014R)
* [Stacks Project, Tag 05QX](https://stacks.math.columbia.edu/tag/05QX)
* [Stacks Project, Tag 05RQ](https://stacks.math.columbia.edu/tag/05RQ)
-/

section

@[expose] public section

-- The distinguished triangles of `K(C)` are exactly the triangles isomorphic to the triangle
-- of a termwise split exact sequence of complexes.
add_to_stacks 014Q "the distinguished triangles of the homotopy category"
  HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_sga "4½ Etat_0 1.2.2" HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_sga "6 I 1.1.5" "partial" HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_sga "4 XVII 1.1.1" "distinguished triangles"
  HomotopyCategory.Pretriangulated.distinguishedTriangles
add_to_stacks 014Q "a triangle is distinguished iff it is isomorphic to the triangle of a \
termwise split exact sequence" HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit
add_to_stacks 014Q "the triangle associated to a termwise split exact sequence"
  CochainComplex.trianglehOfDegreewiseSplit
add_to_sga "7 XIII 1.4.2" "partial" CochainComplex.trianglehOfDegreewiseSplit
add_to_sga "4½ Etat_0 1.2.4" "triangle from semi-split" CochainComplex.trianglehOfDegreewiseSplit
add_to_sga "4 XVII 1.1.1" "triangle of split seq" CochainComplex.trianglehOfDegreewiseSplit

end

end

section

@[expose] public section

open CategoryTheory Limits ZeroObject Pretriangulated HomotopicalAlgebra

namespace HomotopyCategory

variable (C D : Type*) [Category* C] [Category* D] [Preadditive C] [Preadditive D]

variable {C} in
/-- A property of complexes holds for a complex `K` if and only if its strict image in the
homotopy category holds for the image of `K`: the quotient functor is injective on objects. -/
lemma strictMap_quotient_obj_iff {ι : Type*} {c : ComplexShape ι}
    (P : ObjectProperty (HomologicalComplex C c)) (K : HomologicalComplex C c) :
    P.strictMap (quotient C c) ((quotient C c).obj K) ↔ P K := by
  refine ⟨?_, fun h ↦ ⟨_, h⟩⟩
  rw [ObjectProperty.strictMap_iff]
  rintro ⟨L, h, hL⟩
  obtain rfl : L = K := congr_arg Quotient.as hL
  exact h

variable {C} in
/-- The strict image along `HomotopyCategory.quotient` of a property of cochain
complexes that is closed under mapping cones is closed under the third object of
distinguished triangles. -/
lemma isTriangulatedClosed₃_strictMap_quotient [HasZeroObject C] [HasBinaryBiproducts C]
    (P : ObjectProperty (CochainComplex C ℤ))
    (hP : ∀ ⦃K L : CochainComplex C ℤ⦄ (f : K ⟶ L),
      P K → P L → P (CochainComplex.mappingCone f)) :
    (P.strictMap (quotient C (.up ℤ))).IsTriangulatedClosed₃ where
  ext₃' T hT h₁ h₂ := by
    obtain ⟨X₁, X₂, X₃, mor₁, mor₂, mor₃⟩ := T
    obtain ⟨K, rfl⟩ := X₁.quotient_obj_surjective
    obtain ⟨L, rfl⟩ := X₂.quotient_obj_surjective
    obtain ⟨f, rfl⟩ := (quotient _ _).map_surjective mor₁
    have hT' := mappingCone_triangleh_distinguished f
    unfold CochainComplex.mappingCone.triangleh CochainComplex.mappingCone.triangle at hT'
    rw [Functor.mapTriangle_obj] at hT'
    refine ObjectProperty.prop_isoClosure ?_
      (isoTriangleOfIso₁₂ _ _ hT hT' (Iso.refl _) (Iso.refl _) ?_).inv.hom₃
    · rw [Triangle.mk_obj₃, strictMap_quotient_obj_iff]
      exact hP f ((strictMap_quotient_obj_iff P K).1 h₁) ((strictMap_quotient_obj_iff P L).1 h₂)
    · simp

/-- The property of objects in the homotopy category represented by bounded-above
cochain complexes. -/
@[stacks 013H "(7) K⁻(A), as a property of objects of K(A)", sga "4 XVII 2.2.10" "partial"]
def minus : ObjectProperty (HomotopyCategory C (.up ℤ)) :=
  (CochainComplex.minus C).strictMap (quotient _ _)

variable {C} in
/-- The image of a cochain complex in the homotopy category is bounded above if and only if the
complex is bounded above. -/
@[simp]
lemma minus_quotient_obj_iff (K : CochainComplex C ℤ) :
    minus C ((quotient _ _).obj K) ↔ CochainComplex.minus C K := by
  unfold minus
  exact strictMap_quotient_obj_iff _ K

/-- The property `minus C` contains a zero object. -/
instance [HasZeroObject C] : (minus C).ContainsZero where
  exists_zero :=
    ⟨(quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), by
      simp only [minus_quotient_obj_iff, CochainComplex.minus_iff]
      exact ⟨0, inferInstance⟩⟩

/-- The property `minus C` is stable under the shifts by all integers. -/
instance : (minus C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK := by
        obtain ⟨K : CochainComplex _ _, rfl⟩ := K.quotient_obj_surjective
        simp only [minus_quotient_obj_iff, CochainComplex.minus_iff] at hK
        obtain ⟨q, _⟩ := hK
        rw [ObjectProperty.prop_shift_iff, shift_quotient_obj,
          minus_quotient_obj_iff, CochainComplex.minus_iff]
        exact ⟨q - n, K.isStrictlyLE_shift q n (q - n) (by lia)⟩ }

/-- The property `minus C` is closed under the third object of distinguished triangles. -/
instance [HasZeroObject C] [HasBinaryBiproducts C] :
    (minus C).IsTriangulatedClosed₃ := by
  unfold minus
  refine isTriangulatedClosed₃_strictMap_quotient _ fun K L f hK hL ↦ ?_
  rw [CochainComplex.minus_iff] at hK hL ⊢
  obtain ⟨n₁, _⟩ := hK
  obtain ⟨n₂, _⟩ := hL
  exact ⟨max n₁ n₂, CochainComplex.isStrictlyLE_mappingCone f n₁ n₂ _⟩

/-- The property `minus C` is a triangulated subcategory. -/
instance [HasZeroObject C] [HasBinaryBiproducts C] : (minus C).IsTriangulated where
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

end HomotopyCategory

end

end

section

open CategoryTheory Limits ZeroObject Pretriangulated

@[expose] public section

namespace HomotopyCategory

section

variable {C : Type*} [Category* C] [Preadditive C]

variable [HasZeroObject C] [HasBinaryBiproducts C]

/-- **The criterion of [Stacks, Tag 05QX] for the strict image in `K(C)` of a property of
cochain complexes.** If a property `P` of `ℤ`-indexed cochain complexes holds for the zero
complex, is stable under the shifts, and holds for the mapping cone of a morphism between
complexes satisfying it, then the full subcategory of `K(C)` it cuts out is a triangulated
subcategory. -/
lemma isTriangulated_strictMap_quotient (P : ObjectProperty (CochainComplex C ℤ))
    (hzero : P 0) (hshift : ∀ (K : CochainComplex C ℤ) (n : ℤ), P K → P (K⟦n⟧))
    (hcone : ∀ {K L : CochainComplex C ℤ} (f : K ⟶ L), P K → P L →
      P (CochainComplex.mappingCone f)) :
    (P.strictMap (quotient C (ComplexShape.up ℤ))).IsTriangulated := by
  have hiff := strictMap_quotient_obj_iff (c := ComplexShape.up ℤ) P
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).ContainsZero :=
    ⟨⟨(quotient _ _).obj 0, Functor.map_isZero _ (isZero_zero _), (hiff 0).2 hzero⟩⟩
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).IsStableUnderShift ℤ :=
    ⟨fun n ↦ ⟨fun X hX ↦ by
      obtain ⟨K : CochainComplex _ _, rfl⟩ := X.quotient_obj_surjective
      rw [hiff] at hX
      rw [ObjectProperty.prop_shift_iff, shift_quotient_obj, hiff]
      exact hshift _ _ hX⟩⟩
  have : (P.strictMap (quotient C (ComplexShape.up ℤ))).IsTriangulatedClosed₃ :=
    isTriangulatedClosed₃_strictMap_quotient P fun _ _ f ↦ hcone f
  exact { toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃ }

end

/-- **Stacks 05RQ.** Let `A` be an additive category. The categories `K⁻(A)` of complexes
bounded above and `K^b(A)` of bounded complexes are full triangulated subcategories of `K(A)`.
For `K⁺(A)` this is `(HomotopyCategory.plus A).IsTriangulated`. -/
@[stacks 05RQ "K⁻(A) and K^b(A); K⁺(A) is (HomotopyCategory.plus A).IsTriangulated",
  sga "6 I 1.1.5" "K^-, K^b triangulated",
  sga "4 XVII 2.2.10" "(A), special case",
  sga "4½ Etat_0 1.2.3" "(A)"]
public theorem isTriangulated_minus_bounded
    (A : Type*) [Category* A] [Preadditive A] [HasZeroObject A] [HasBinaryBiproducts A] :
    ((CochainComplex.minus A).strictMap (quotient A (ComplexShape.up ℤ))).IsTriangulated ∧
      ((CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
        (quotient A (ComplexShape.up ℤ))).IsTriangulated := by
  refine ⟨inferInstanceAs (minus A).IsTriangulated,
    isTriangulated_strictMap_quotient _ ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩ ?_ ?_⟩
  · rintro K n ⟨⟨k, _⟩, ⟨l, _⟩⟩
    exact ⟨⟨k - n, K.isStrictlyGE_shift k n _ (by lia)⟩,
      ⟨l - n, K.isStrictlyLE_shift l n _ (by lia)⟩⟩
  · rintro K L f ⟨⟨n₁, _⟩, ⟨m₁, _⟩⟩ ⟨⟨n₂, _⟩, ⟨m₂, _⟩⟩
    exact ⟨⟨min (n₁ - 1) n₂, CochainComplex.isStrictlyGE_mappingCone f n₁ n₂ _⟩,
      ⟨max (m₁ - 1) m₂, CochainComplex.isStrictlyLE_mappingCone f m₁ m₂ _⟩⟩

end HomotopyCategory

end

end

section

@[expose] public section

end

end

section

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Pretriangulated

universe v u

-- An *additive category* is a preadditive category with all finite biproducts (this provides a
-- zero object and binary biproducts, so that "inclusion of a direct summand" makes sense). We work
-- under `[Preadditive A] [HasFiniteBiproducts A]` throughout, matching the Mathlib convention for
-- additive categories.
variable {A : Type u} [Category.{v} A] [Preadditive A] [Limits.HasFiniteBiproducts A]

-- Finite biproducts give binary biproducts, needed to build the complementary summand of a
-- composite split injection as a binary biproduct `α.compl n ⊞ β.compl n`.
/-- An additive category has binary biproducts. -/
instance : Limits.HasBinaryBiproducts A := Limits.hasBinaryBiproducts_of_finite_biproducts A

/-! ### Definition 1 (Shift functor, Stacks Tag 011G)

The shift functor `[k]` on cochain complexes is `Mathlib`'s `CochainComplex.shiftFunctor A k`,
with `A[k]^n = A^{n+k}` and `d_{A[k]}^n = (-1)^k d_A^{n+k}`. On the homotopy category `K(A)` the
induced shift is the standard `HasShift (HoCat A) ℤ` instance, written `X⟦k⟧`. These satisfy the
sign and shift conventions of Tag 011G; in particular for `k = 1` one has `d_{A[1]}^n = -
d_A^{n+1}`.
-/

/-! ### Definition 4 (Termwise split exact sequence and its associated triangle, Tags 014I, 011J).
-/

/-! ### Building blocks: complementary complex and TSES from a termwise split injection.

These are the standard "kernel of the chosen retraction" constructions of Stacks Tag 014R. From a
termwise split injection `α : X → Y` (with chosen degreewise complement `α.compl n`, inclusion
`α.incl n`, projection `α.proj n`, retraction `α.retr n`) we build the complementary cochain
complex `complComplex α` (whose `n`-th object is `α.compl n` and whose differential is
`d_Q n m = incl n ≫ d_Y n m ≫ proj m`), the surjection `projHom α : Y → complComplex α`, and the
termwise split exact sequence `0 → X → Y → complComplex α → 0` as a `TSES`. -/

/-! ### Definition 2 (Triangle and morphism of triangles, Stacks Tag 0144).

A triangle in `K(A)` is `Mathlib`'s `Pretriangulated.Triangle (HoCat A)` (a sextuple
`(X, Y, Z, f, g, h)` with `f : X → Y`, `g : Y → Z`, `h : Z → X⟦1⟧`). A morphism of triangles is
`Mathlib`'s `Pretriangulated.TriangleMorphism`, a triple `(a, b, c)` with the commutativity
conditions `b ∘ f = f' ∘ a`, `c ∘ g = g' ∘ b`, `a⟦1⟧ ∘ h = h' ∘ c`. -/

/-! ### TR4 sub-lemma (the octahedron verification, Stacks Tag 014R / 0145).

This is the substantive computational content of Tag 014R, isolated as a named sub-lemma to be
discharged in the formal phase. With the canonical witnesses built above
(`Q₁ = complComplex α`, `Q₂ = complComplex (splitInj_comp α β)`, `Q₃ = complComplex β`,
`pᵢ = Q(projHom …)`, `dᵢ = Q(delta …) ≫ commShiftIso`), TR4 requires:

* **The maps `a : Q(Q₁) → Q(Q₂)` and `b : Q(Q₂) → Q(Q₃)`.** Degreewise, with the identifications
  `B^n = A^n ⊕ Q₁^n`, `C^n = B^n ⊕ Q₃^n = A^n ⊕ Q₁^n ⊕ Q₃^n` and `Q₂^n = Q₁^n ⊕ Q₃^n` (the latter
  is the chosen biproduct in `splitInj_comp`), `a^n : Q₁^n → Q₂^n` is the biproduct inclusion
  `biprod.inl` of the first summand and `b^n : Q₂^n → Q₃^n` is the biproduct projection
  `biprod.snd` onto the second summand. Both are chain maps (they commute with the differentials
  induced by `d_B`, `d_C` on the complementary summands — a direct biproduct computation using the
  block form of the differentials) and we take `a := Q(â)`, `b := Q(b̂)` for these complex maps
  `â : Q₁ → Q₂`, `b̂ : Q₂ → Q₃`.

* **TR4(i): the triangle `(Q₁, Q₂, Q₃, a, b, p₁⟦1⟧ ∘ d₃)` is distinguished.** The sequence
  `0 → Q₁ →(â) Q₂ →(b̂) Q₃ → 0` is termwise split exact: in each degree it is the split biproduct
  `Q₂^n = Q₁^n ⊕ Q₃^n` with section `Q₃^n → Q₂^n = biprod.inr` and retraction
  `Q₂^n → Q₁^n = biprod.fst`. Assemble these into a `TSES` `Soct` (a routine biproduct check, like
  `tsesOfSplitInj`). Its associated triangle `Soct.triangle` has closing morphism `Q(Soct.delta) ≫
  commShiftIso`. The required closing morphism is `d₃ ≫ p₁⟦1⟧` (i.e. `p₁⟦1⟧ ∘ d₃`), the composite
  `Q₃ →(d₃) B⟦1⟧ →(p₁⟦1⟧ = Q(projHom α)⟦1⟧) Q₁⟦1⟧`. The key identity to verify is the equality (in
  `K(A)`, i.e. up to homotopy — here even on the nose) of the two connecting maps:
  `Soct.delta = projHom α ∘ (delta of the C-row restricted to Q₃) ∘ (section)`, which unwinds to
  the degreewise computation `biprod.fst ∘ d_{Q₂} ∘ biprod.inr = α.proj ∘ d_C ∘ (Q₃ section)` after
  transport across `commShiftIso`. This is the equality of connecting morphisms of the bottom row
  of the 3×3 diagram of Tag 014R. Then TR4(i) is `⟨Soct, ⟨e⟩⟩` where `e` is the triangle
  isomorphism identifying the closing maps (identity on `Q₁, Q₂, Q₃`, using the connecting-map
  identity for the third square).

* **TR4(ii): `(id_{Q(A)}, Q(β), a)` is a morphism of triangles `T₁ → T₂`.** The three squares:
  `Q(β) ∘ Q(α) = Q(β∘α) ∘ id` (functoriality), `a ∘ p₁ = p₂ ∘ Q(β)` (degreewise:
  `biprod.inl ∘ α.proj = (splitInj_comp).proj ∘ β.hom` — i.e. the first component is `α.proj` and
  the second `β.proj ∘ β.hom = 0`-after-projection; holds by the block form), and
  `id⟦1⟧ ∘ d₁ = d₂ ∘ a` (the connecting maps agree, top two rows of the 3×3 diagram). Build the
  `TriangleMorphism` with `hom₁ = id`, `hom₂ = Q(β)`, `hom₃ = a` and discharge the three `comm`
  fields by `Q`-functoriality and the degreewise biproduct identities.

* **TR4(iii): `(Q(α), id_{Q(C)}, b)` is a morphism of triangles `T₂ → T₃`.** Symmetric to (ii):
  `id ∘ Q(β∘α) = Q(β) ∘ Q(α)`, `b ∘ p₂ = p₃ ∘ id` (degreewise `biprod.snd ∘ (splitInj_comp).proj =
  β.proj`), and `Q(α)⟦1⟧ ∘ d₂ = d₃ ∘ b` (connecting maps, bottom two rows). Build the
  `TriangleMorphism` with `hom₁ = Q(α)`, `hom₂ = id`, `hom₃ = b`.

All three reduce to (a) chain-map / biproduct identities in `A` and (b) functoriality of `Q` and
naturality of `commShiftIso`; no homotopies beyond equalities of complex maps are needed because
the construction is strict (the 3×3 diagram commutes on the nose). The lemma is left unproved for
the formal phase. -/

end

end

add_to_sga "4 XVII 1.1.1" "distinguished <=> split"
  HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit

add_to_sga "4½ Etat_0 1.2.4" "ρ essentially surjective"
  HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit

add_to_stacks 013H "(1) Comp(A), the category of cochain complexes" CochainComplex

add_to_stacks 013H "(2) bounded below complexes" CochainComplex.plus

add_to_stacks 013H "(5) Comp⁺(A), the full subcategory of bounded below complexes"
  CochainComplex.Plus

add_to_stacks 013H "(6) K(A), with homotopy classes of maps as morphisms (at `ComplexShape.up ℤ`)"
  HomotopyCategory

add_to_stacks 013H "(7) K⁺(A), as a property of objects of K(A)" HomotopyCategory.plus

add_to_stacks 013H "(7) K⁺(A)" HomotopyCategory.Plus
