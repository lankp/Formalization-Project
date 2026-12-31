/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/Monoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
public import Mathlib.CategoryTheory.Localization.Monoidal.Braided
public import Mathlib.Algebra.Homology.Localization
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.KoszulBraiding
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.Tags.StacksAttribute

/-!
# The total tensor product of cochain complexes

Let `R` be a commutative ring. The category of cochain complexes of `R`-modules carries a
tensor product: the total complex of the degreewise tensor-product double complex, with the
Koszul sign convention in the differential. It is a symmetric
monoidal structure.

## Main results

* `TotalTensorComplex.cochainComplex_symmetricMonoidalCategory`: cochain complexes of
  `R`-modules are symmetric monoidal under the total tensor product, with braiding given on
  the summand of bidegree `(p, q)` by the ordinary symmetry times the Koszul sign `(-1)^(p*q)`.
* `TotalTensorComplex.tensor_isStrictlyLE`: the total tensor product of complexes bounded
  above by `a` and `b` is bounded above by `a + b`.
* `TotalTensorComplex.tleft_isTriangulated` and `TotalTensorComplex.tright_isTriangulated`:
  tensoring on either side and totalizing is an exact functor of triangulated categories.

## References

* [The Stacks Project, Tag 0FNI](https://stacks.math.columbia.edu/tag/0FNI)
* [The Stacks Project, Tag 064I](https://stacks.math.columbia.edu/tag/064I)
* [The Stacks Project, Tag 0GWP](https://stacks.math.columbia.edu/tag/0GWP)
* [The Stacks Project, Tag 064J](https://stacks.math.columbia.edu/tag/064J)
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CategoryTheory.Localization

universe u

namespace TotalTensorComplex

/-- The category of cochain complexes of modules over a commutative ring, with tensor product
given by the total complex of the degreewise tensor product, is symmetric monoidal. On the
summand of bidegree `(p, q)`, its braiding is the ordinary symmetry of tensor products multiplied
by the Koszul sign `(-1)^(p*q)`. -/
@[stacks 0FNI, stacks 0GWR]
theorem cochainComplex_symmetricMonoidalCategory (R : Type u) [CommRing R] :
    ∃ s : SymmetricCategory (CochainComplex (ModuleCat R) ℤ),
      ∀ (K L : CochainComplex (ModuleCat R) ℤ) (p q n : ℤ) (h : p + q = n),
        HomologicalComplex.ιTensorObj K L p q n h ≫
            (s.toBraidedCategory.braiding K L).hom.f n =
          ((p * q).negOnePow : ℤˣ) •
            ((β_ (K.X p) (L.X q)).hom ≫
              HomologicalComplex.ιTensorObj L K q p n (by simpa [add_comm] using h)) :=
  ⟨CochainComplex.Koszul.koszulSymmetric R,
    CochainComplex.Koszul.koszulSymmetric_braiding_ιTensorObj R⟩

/-- The total tensor product of two homotopy equivalences of complexes is a homotopy
equivalence.  Both homotopies are the ones `HomologicalComplex.mapBifunctorMapHomotopy`
produces for the total complex, composed in the two variables. -/
noncomputable def tensorHomotopyEquiv
    {R : Type u} [CommRing R]
    {K₁ K₂ L₁ L₂ : CochainComplex (ModuleCat.{u} R) ℤ}
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (K₁ ⊗ K₂) (L₁ ⊗ L₂) where
  hom := e₁.hom ⊗ₘ e₂.hom
  inv := e₁.inv ⊗ₘ e₂.inv
  homotopyHomInvId := by
    rw [tensorHom_comp_tensorHom]
    exact (((HomologicalComplex.mapBifunctorMapHomotopy₁ e₁.homotopyHomInvId
        (e₂.hom ≫ e₂.inv) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 K₁) e₂.homotopyHomInvId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ))).trans
      (Homotopy.ofEq (id_tensorHom_id K₁ K₂)))
  homotopyInvHomId := by
    rw [tensorHom_comp_tensorHom]
    exact (((HomologicalComplex.mapBifunctorMapHomotopy₁ e₁.homotopyInvHomId
        (e₂.inv ≫ e₂.hom) (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ)).trans
      (HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 L₁) e₂.homotopyInvHomId
        (curriedTensor (ModuleCat.{u} R)) (ComplexShape.up ℤ))).trans
      (Homotopy.ofEq (id_tensorHom_id L₁ L₂)))

section Triangulated

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)]

/-! ### Degreewise boundedness -/

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- The total tensor product of a complex concentrated in degrees `≤ a` with one concentrated
in degrees `≤ b` is concentrated in degrees `≤ a + b`: the summand of bidegree `(p, q)` with
`p + q > a + b` has one of its two factors zero. -/
lemma tensor_isStrictlyLE (P Q : CochainComplex C ℤ) (a b : ℤ)
    [P.IsStrictlyLE a] [Q.IsStrictlyLE b] :
    CochainComplex.IsStrictlyLE (HomologicalComplex.tensorObj P Q) (a + b) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q hpq
  have hz : IsZero (P.X p ⊗ Q.X q) := by
    by_cases hp : a < p
    · exact (tensorRight (Q.X q)).map_isZero (P.isZero_of_isStrictlyLE a p hp)
    · exact (tensorLeft (P.X p)).map_isZero
        (Q.isZero_of_isStrictlyLE b q (by dsimp at hpq; lia))
  exact hz.eq_of_src _ _

/-! ### Exactness -/

/-- Tensoring on the left with a fixed complex and totalizing is an exact functor of
triangulated categories on the homotopy category. -/
@[stacks 064J]
theorem tleft_isTriangulated (G : CochainComplex C ℤ) :
    ∃ e : (CochainComplex.tleft G).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (CochainComplex.tleft G) e _ _ _ _ _ _ _ _ :=
  CochainComplex.exists_isTriangulated_tleft G

/-- Tensoring on the right with a fixed complex and totalizing is an exact functor of
triangulated categories on the homotopy category. -/
@[stacks 064J]
theorem tright_isTriangulated (G : CochainComplex C ℤ) :
    ∃ e : (CochainComplex.tright G).CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (CochainComplex.tright G) e _ _ _ _ _ _ _ _ :=
  CochainComplex.exists_isTriangulated_tright G

end Triangulated

end TotalTensorComplex
