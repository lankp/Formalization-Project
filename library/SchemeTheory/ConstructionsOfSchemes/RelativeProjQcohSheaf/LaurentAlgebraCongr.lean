/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/LaurentAlgebraCongr.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.LaurentCongr
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionPullback

/-!
# The Laurent algebra is functorial in the module

Let `L` be an invertible module on a scheme `T`.  Its Laurent algebra is the sum of the
tensor powers `L^{⊗ n}` over all integers `n`.  An isomorphism `L ≅ L'` of invertible modules gives
an isomorphism of graded algebras of the Laurent algebras.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr.laurentCongrIso`: the
  isomorphism of graded algebras.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr.laurentCongrIso_app_one`: its
  component of degree one.

## References

* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NX](https://stacks.math.columbia.edu/tag/01NX)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

open AlgebraicGeometry DCAG.RingedSpace DCAG.PullbackTensorCoherence
open DCAG.SheafOfModules.TensorPower

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr

open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentPullback
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentCongr

attribute [local instance] DCAG.PullbackGradedAlgebra.monoidalCategory

variable {T : Scheme.{u}}
  {L L' : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L']

/-- The isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}` are multiplicative. -/
theorem congrIso_mulSheaf (e : L ≅ L') (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j ≫ (congrIso e (i + j)).hom =
      ((congrIso e i).hom ⊗ₘ (congrIso e j).hom) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent L') i j := by
  rw [mulSheaf_laurent, mulSheaf_laurent]
  exact congrIso_mul e i j

/-- The isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}`, as a homomorphism of graded algebras. -/
def laurentCongrHom (e : L ≅ L') : laurent L ⟶ laurent L' :=
  homOfMulSheaf _ _ (fun n ↦ (congrIso e n).hom) (congrIso_mulSheaf e)

/-- The components of `laurentCongrHom e`. -/
@[simp] theorem laurentCongrHom_app (e : L ≅ L') (n : ℤ) :
    (laurentCongrHom e).app n = (congrIso e n).hom := rfl

/-- If `u ≫ b = a ≫ v` and `a' ≫ a` is the identity, then `v ≫ b⁻¹ = a' ≫ u`. -/
private theorem inv_square {C : Type*} [Category C] {A B A' B' : C}
    (u : A ⟶ B) (v : A' ⟶ B') (a : A ⟶ A') (a' : A' ⟶ A) (b : B ≅ B')
    (haa : a' ≫ a = CategoryStruct.id A') (h : u ≫ b.hom = a ≫ v) :
    v ≫ b.inv = a' ≫ u := by
  rw [← Category.id_comp (v ≫ b.inv), ← haa, Category.assoc, ← Category.assoc a v,
    ← h, Category.assoc, b.hom_inv_id, Category.comp_id]

/-- The inverses of the isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}` are multiplicative. -/
theorem congrIso_inv_mulSheaf (e : L ≅ L') (i j : ℤ) :
    SheafOfModules.GradedAlgebra.mulSheaf (laurent L') i j ≫ (congrIso e (i + j)).inv =
      ((congrIso e i).inv ⊗ₘ (congrIso e j).inv) ≫
        SheafOfModules.GradedAlgebra.mulSheaf (laurent L) i j := by
  exact inv_square _ _ _ _ (congrIso e (i + j))
    (MonoidalCategory.tensorIso (congrIso e i) (congrIso e j)).inv_hom_id (congrIso_mulSheaf e i j)

/-- The inverses of the isomorphisms `L^{⊗ n} ≅ (L')^{⊗ n}`, as a homomorphism of graded algebras.
-/
def laurentCongrInv (e : L ≅ L') : laurent L' ⟶ laurent L :=
  homOfMulSheaf _ _ (fun n ↦ (congrIso e n).inv) (congrIso_inv_mulSheaf e)

/-- The components of `laurentCongrInv e`. -/
@[simp] theorem laurentCongrInv_app (e : L ≅ L') (n : ℤ) :
    (laurentCongrInv e).app n = (congrIso e n).inv := rfl

/-- The isomorphism of Laurent algebras given by an isomorphism `e : L ≅ L'`. -/
def laurentCongrIso (e : L ≅ L') : laurent L ≅ laurent L' where
  hom := laurentCongrHom e
  inv := laurentCongrInv e
  hom_inv_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ (congrIso e n).hom_inv_id
  inv_hom_id := SheafOfModules.GradedAlgebra.Hom.ext fun n ↦ (congrIso e n).inv_hom_id

/-- The morphism of `laurentCongrIso e` is `laurentCongrHom e`. -/
@[simp] theorem laurentCongrIso_hom (e : L ≅ L') :
    (laurentCongrIso e).hom = laurentCongrHom e := rfl

/-- The components of `laurentCongrIso e`. -/
@[simp] theorem laurentCongrIso_app (e : L ≅ L') (n : ℤ) :
    (laurentCongrIso e).hom.app n = (congrIso e n).hom := rfl

/-- The component of degree one of `laurentCongrIso e` is `e`, up to `L^{⊗ 1} ≅ L`. -/
theorem laurentCongrIso_app_one (e : L ≅ L') :
    (laurentCongrIso e).hom.app 1 =
      (oneIsoL L).hom ≫ e.hom ≫ (oneIsoL L').inv := by
  refine Eq.trans (laurentCongrIso_app e 1) ?_
  rw [← Category.assoc]
  exact (Iso.eq_comp_inv (oneIsoL L')).mpr (congrIso_oneIso e).symm

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.LaurentAlgebraCongr
