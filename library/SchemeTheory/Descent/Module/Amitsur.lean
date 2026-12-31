/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/Amitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Preliminaries.SimplicialMethods.SimplicialObject.CechConerve

/-!
# The Amitsur complex

For an `R`-algebra `A` and an `R`-module `M`, the Amitsur complex is
`M → A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`.

## Main definitions

* `AlgebraicTopology.extendedAlternatingCofaceMapComplex`: the alternating coface map complex of an
  augmented cosimplicial object, with the augmentation.
* `AlgebraicTopology.amitsurExtendedCochainComplex`: the Amitsur complex.

## References

* [Stacks Project, Tag 023L](https://stacks.math.columbia.edu/tag/023L)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Arrow

universe u v w

namespace AlgebraicTopology

private lemma augmentation_condition {C : Type u} [Category.{v} C] [Preadditive C]
    (X : CosimplicialObject.Augmented C) :
    X.hom.app (.mk 0) ≫ ((alternatingCofaceMapComplex C).obj X.right).d 0 1 = 0 := by
  rw [show ((alternatingCofaceMapComplex C).obj X.right).d 0 1 =
      AlternatingCofaceMapComplex.objD X.right 0 by
    change (CochainComplex.of _ _ (AlternatingCofaceMapComplex.d_squared X.right)).d
      0 (0 + 1) = _
    exact CochainComplex.of_d (fun n : ℕ ↦ X.right.obj (.mk n))
      (AlternatingCofaceMapComplex.objD X.right) 0]
  simp only [AlternatingCofaceMapComplex.objD]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_zsmul]
  dsimp only [CosimplicialObject.δ]
  have h₀ : X.hom.app (.mk 0) ≫ X.right.map (SimplexCategory.δ (0 : Fin 2)) =
      X.hom.app (.mk 1) := by
    simpa using (X.hom.naturality (SimplexCategory.δ (0 : Fin 2))).symm
  have h₁ : X.hom.app (.mk 0) ≫ X.right.map (SimplexCategory.δ (1 : Fin 2)) =
      X.hom.app (.mk 1) := by
    simpa using (X.hom.naturality (SimplexCategory.δ (1 : Fin 2))).symm
  calc
    _ = (X.hom.app (.mk 0) ≫ X.right.map (SimplexCategory.δ (0 : Fin 2))) +
        -(X.hom.app (.mk 0) ≫ X.right.map (SimplexCategory.δ (1 : Fin 2))) :=
      (Preadditive.comp_add _ _ _ _ _ _).trans (congrArg (_ + ·) (Preadditive.comp_neg _ _))
    _ = 0 := by rw [h₀, h₁, add_neg_cancel]

/-- The alternating coface map complex of an augmented cosimplicial object `X`, extended on the left
by a morphism `e` to the augmentation. -/
def extendedAlternatingCofaceMapComplex {C : Type u} [Category.{v} C] [Preadditive C]
    (X : CosimplicialObject.Augmented C) (Y : C) (e : Y ⟶ X.left) :
    CochainComplex C ℕ :=
  CochainComplex.augment ((alternatingCofaceMapComplex C).obj X.right)
    (e ≫ X.hom.app (.mk 0)) (by
      calc
        (e ≫ X.hom.app (.mk 0)) ≫ _ =
            e ≫ (X.hom.app (.mk 0) ≫ _) := Category.assoc _ _ _
        _ = e ≫ 0 := congrArg (e ≫ ·) (augmentation_condition X)
        _ = 0 := comp_zero)

variable (R : Type u) (A : Type v) (M : Type w) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- The functor `S ↦ S ⊗[R] M` from commutative `R`-algebras to `R`-modules. -/
def tensorModuleFunctor : CommAlgCat.{v} R ⥤ ModuleCat.{max v w} R where
  obj S := ModuleCat.of R (TensorProduct R S M)
  map f := ModuleCat.ofHom (LinearMap.rTensor M f.hom.toLinearMap)
  map_id S := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext s m
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    ext s m
    rfl

/-- The algebra map `R → A`, with both rings lifted to one universe. -/
def algebraMapArrow : Arrow (CommAlgCat.{max u v} (ULift.{v} R)) := by
  letI : Algebra (ULift.{v} R) (ULift.{u} A) := ULift.algebra' R (ULift.{u} A)
  exact Arrow.mk (CommAlgCat.ofHom (Algebra.ofId (ULift.{v} R) (ULift.{u} A)))

/-- The augmented cosimplicial `R`-module given by the Čech conerve of `R → A` tensored with `M`. -/
noncomputable def amitsurAugmentation :
    CosimplicialObject.Augmented (ModuleCat.{max u v w} R) :=
  (CosimplicialObject.Augmented.whiskeringObj _ _
    (tensorModuleFunctor (ULift.{v} R) M ⋙
      ModuleCat.restrictScalars (algebraMap R (ULift.{v} R)))).obj
    (algebraMapArrow R A).augmentedCechConerve

/-- The Amitsur complex `M → A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`, up to universe lifts. -/
noncomputable def amitsurExtendedCochainComplex :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  extendedAlternatingCofaceMapComplex (amitsurAugmentation R A M)
    (ModuleCat.of R (ULift.{max u v} M))
    ((ModuleCat.restrictScalars (algebraMap R (ULift.{v} R))).map
      (ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{max u v} M ≃ₗ[ULift.{v} R] M).trans
        (TensorProduct.lid (ULift.{v} R) M).symm).toLinearMap))

end AlgebraicTopology
