/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/CechComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Čech complex of a family of objects, degreewise

The complex `CategoryTheory.cechComplexFunctor` of a family `U : ι → C` and a presheaf
`P : Cᵒᵖ ⥤ A` has in degree `n` the product of the `P (U (x 0) × ⋯ × U (x n))` over the tuples
`x : Fin (n + 1) → ι`, and its differential is the alternating sum of the restrictions. The
products are taken in `C`, so this is the complex of a covering of the terminal object.

## Main definitions

* `DCAG.CategoryTheory.CechComplex.inter U x`: the product of the `U (x a)`.
* `DCAG.CategoryTheory.CechComplex.interMap U x h`: the reindexing map
  `inter U x ⟶ inter U (x ∘ h)`.
* `DCAG.CategoryTheory.CechComplex.π U P n x`: the projection of the term of degree `n` to the
  factor of `x`.
* `DCAG.CategoryTheory.CechComplex.face U P n i`: the `i`-th restriction map from degree `n` to
  degree `n + 1`.

## Main results

* `DCAG.CategoryTheory.CechComplex.isLimitFan`: the term of degree `n` is the product.
* `DCAG.CategoryTheory.CechComplex.d_eq` and `DCAG.CategoryTheory.CechComplex.d_comp_π`: the
  formula for the differential.
* `DCAG.CategoryTheory.CechComplex.inter_eq_iInf`: in a complete lattice the products are infima.

## Implementation notes

The term of degree `n` is a product only by unfolding, so the basic lemmas are the lemmas on
products up to definitional equality.

## References

* [Stacks Project, Tag 01FG](https://stacks.math.columbia.edu/tag/01FG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v v' u u'

namespace DCAG.CategoryTheory.CechComplex

variable {C : Type u} [Category.{v} C] {A : Type u'} [Category.{v'} A]
  [HasProducts.{w} A] [HasFiniteProducts C] {ι : Type w} (U : ι → C)

/-- The product of the objects `U (x a)`. For open subsets of a topological space it is their
intersection. -/
noncomputable def inter {m : ℕ} (x : Fin m → ι) : C :=
  ∏ᶜ fun a ↦ U (x a)

/-- The projection of `inter U x` to `U (x a)`. -/
noncomputable def interπ {m : ℕ} (x : Fin m → ι) (a : Fin m) : inter U x ⟶ U (x a) :=
  Pi.π _ a

/-- The morphism to `inter U x` given by morphisms to the `U (x a)`. -/
noncomputable def interLift {m : ℕ} {x : Fin m → ι} {T : C} (f : ∀ a, T ⟶ U (x a)) :
    T ⟶ inter U x :=
  Pi.lift f

/-- The morphism `inter U x ⟶ inter U (x ∘ h)` given by a map of index sets `h : Fin m' → Fin m`. -/
noncomputable def interMap {m m' : ℕ} (x : Fin m → ι) (h : Fin m' → Fin m) :
    inter U x ⟶ inter U (x ∘ h) :=
  interLift U fun a ↦ interπ U x (h a)

variable [Preadditive A] (P : Cᵒᵖ ⥤ A)

omit [HasProducts.{w} A] [HasFiniteProducts C] in
/-- The differential of the alternating coface map complex of a cosimplicial object is the
alternating sum of its coface maps. -/
@[sga "4 XVII 5.5.3" "partial"]
theorem alternatingCofaceMapComplex_obj_d (X : CosimplicialObject A) (n : ℕ) :
    ((AlgebraicTopology.alternatingCofaceMapComplex A).obj X).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • X.δ i := by
  simp [AlgebraicTopology.alternatingCofaceMapComplex,
    AlgebraicTopology.AlternatingCofaceMapComplex.obj]

/-- The projection of the term of degree `n` of the Čech complex to the sections of `P` over `inter
U x`. -/
noncomputable def π (n : ℕ) (x : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).obj P).X n ⟶ P.obj (op (inter U x)) :=
  Pi.π _ x

/-- The term of degree `n` of the Čech complex is the product over the tuples `x : Fin (n + 1) → ι`
of the sections of `P` over `inter U x`. -/
noncomputable def isLimitFan (n : ℕ) :
    IsLimit (Fan.mk (((cechComplexFunctor U).obj P).X n) (π U P n)) :=
  productIsProduct _

/-- Two morphisms to the term of degree `n` of the Čech complex are equal if their composites with
all projections are. -/
@[ext]
theorem hom_ext {n : ℕ} {T : A} {f g : T ⟶ ((cechComplexFunctor U).obj P).X n}
    (h : ∀ x, f ≫ π U P n x = g ≫ π U P n x) : f = g :=
  Pi.hom_ext _ _ h

/-- The morphism to the term of degree `n` of the Čech complex given by morphisms to the sections of
`P` over the `inter U x`. -/
noncomputable def lift {n : ℕ} {T : A}
    (f : ∀ x : Fin (n + 1) → ι, T ⟶ P.obj (op (inter U x))) :
    T ⟶ ((cechComplexFunctor U).obj P).X n :=
  Pi.lift f

/-- The composite of `lift U P f` with the projection of index `x` is `f x`. -/
@[reassoc (attr := simp)]
theorem lift_comp_π {n : ℕ} {T : A} (f : ∀ x : Fin (n + 1) → ι, T ⟶ P.obj (op (inter U x)))
    (x : Fin (n + 1) → ι) : lift U P f ≫ π U P n x = f x :=
  Pi.lift_comp_π _ _

/-- The `i`-th restriction map from degree `n` to degree `n + 1` of the Čech complex. Its component
at `y` is the restriction from `inter U (y ∘ i.succAbove)`, where the `i`-th index is omitted, to
`inter U y`. -/
noncomputable def face (n : ℕ) (i : Fin (n + 2)) :
    ((cechComplexFunctor U).obj P).X n ⟶ ((cechComplexFunctor U).obj P).X (n + 1) :=
  lift U P fun y ↦ π U P n (y ∘ i.succAbove) ≫ P.map (interMap U y i.succAbove).op

/-- The component of `face U P n i` at `y` is the restriction from `inter U (y ∘ i.succAbove)` to
`inter U y`. -/
@[reassoc (attr := simp)]
theorem face_comp_π (n : ℕ) (i : Fin (n + 2)) (y : Fin (n + 2) → ι) :
    face U P n i ≫ π U P (n + 1) y =
      π U P n (y ∘ i.succAbove) ≫ P.map (interMap U y i.succAbove).op :=
  lift_comp_π U P _ y

/-- The component at `y` of the `i`-th coface map is the restriction from `inter U (y ∘
i.succAbove)` to `inter U y`. -/
theorem δ_comp_π (n : ℕ) (i : Fin (n + 2)) (y : Fin (n + 2) → ι) :
    ((FormalCoproduct.cosimplicialObjectFunctor
        (FormalCoproduct.mk _ U).cech).obj P).δ i ≫ π U P (n + 1) y =
      π U P n (y ∘ i.succAbove) ≫ P.map (interMap U y i.succAbove).op := by
  simp only [CosimplicialObject.δ, FormalCoproduct.cosimplicialObjectFunctor_obj_map]
  exact Pi.lift_comp_π _ _

/-- The coface maps of the cosimplicial object of the Čech complex are the restriction maps `face`.
-/
theorem δ_eq_face (n : ℕ) (i : Fin (n + 2)) :
    ((FormalCoproduct.cosimplicialObjectFunctor
        (FormalCoproduct.mk _ U).cech).obj P).δ i = face U P n i :=
  hom_ext U P (n := n + 1) fun y ↦
    (δ_comp_π U P n i y).trans (face_comp_π U P n i y).symm

/-- The Čech differential is the alternating sum of the restriction maps. -/
theorem d_eq (n : ℕ) :
    ((cechComplexFunctor U).obj P).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face U P n i :=
  (alternatingCofaceMapComplex_obj_d
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P) n).trans
    (Finset.sum_congr rfl fun i _ ↦
      congrArg (fun z ↦ (-1 : ℤ) ^ (i : ℕ) • z) (δ_eq_face U P n i))

/-- The component at `y` of the Čech differential is the alternating sum of the restrictions from
the `inter U (y ∘ i.succAbove)`. -/
@[stacks 01EE "the components of the Čech differential, for a presheaf with values in a
preadditive category on a category with finite products"]
theorem d_comp_π (n : ℕ) (y : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj P).d n (n + 1) ≫ π U P (n + 1) y =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (π U P n (y ∘ i.succAbove) ≫ P.map (interMap U y i.succAbove).op) := by
  rw [d_eq, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Preadditive.zsmul_comp, face_comp_π]

/-- The component at `y` of the Čech differential in degree `0` is the restriction from `U (y 1)`
minus the restriction from `U (y 0)`. -/
theorem d_zero_comp_π (y : Fin 2 → ι) :
    ((cechComplexFunctor U).obj P).d 0 1 ≫ π U P 1 y =
      π U P 0 (fun _ ↦ y 1) ≫ P.map (interMap U y fun _ ↦ 1).op -
        π U P 0 (fun _ ↦ y 0) ≫ P.map (interMap U y fun _ ↦ 0).op := by
  have h₀ : (0 : Fin 2).succAbove = fun _ : Fin 1 ↦ (1 : Fin 2) :=
    funext (Fin.forall_fin_one.2 rfl)
  have h₁ : (1 : Fin 2).succAbove = fun _ : Fin 1 ↦ (0 : Fin 2) :=
    funext (Fin.forall_fin_one.2 rfl)
  rw [d_comp_π, Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg, Function.comp_def]

section CompleteLattice

variable {L : Type u} [CompleteLattice L]

variable [HasFiniteProducts L] {ι : Type w} (V : ι → L)

/-- In a complete lattice `inter V x` is the infimum of the `V (x a)`. -/
theorem inter_eq_iInf {m : ℕ} (x : Fin m → ι) : inter V x = ⨅ a, V (x a) :=
  le_antisymm (le_iInf fun a ↦ leOfHom (interπ V x a))
    (leOfHom (interLift V fun a ↦ homOfLE (iInf_le _ a)))

/-- In a complete lattice `inter V x` is `V (x 0)` for a single index. -/
theorem inter_eq_single (x : Fin 1 → ι) : inter V x = V (x 0) :=
  (inter_eq_iInf V x).trans (iInf_unique _)

/-- In a complete lattice `inter V y` is `V (y 0) ⊓ V (y 1)` for a pair of indices. -/
theorem inter_eq_inf (y : Fin 2 → ι) : inter V y = V (y 0) ⊓ V (y 1) :=
  (inter_eq_iInf V y).trans
    (le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
      (le_iInf (Fin.forall_fin_two.2 ⟨inf_le_left, inf_le_right⟩)))

end CompleteLattice

end DCAG.CategoryTheory.CechComplex
