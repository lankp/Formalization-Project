/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Module/Amitsur.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import Mathlib.AlgebraicTopology.CechNerve
public import Preliminaries.SimplicialMethods.SimplicialObject.Homotopy.Cosimplicial
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SimplicialMethods.ConstantCofaceMapComplex

/-!
# Exactness of the Amitsur complex for a split algebra

For a commutative algebra `A` over `R` and an `R`-module `M`, we form the augmented
Amitsur cochain complex by applying `- ⊗[R] M` to the augmented Čech conerve of
`R → A` and then taking the alternating coface-map complex.

## Main definitions

* `AlgebraicTopology.amitsurExtendedCochainComplex`: the extended Amitsur cochain complex.
* `AlgebraicTopology.extendedAlternatingCofaceMapComplex`: the alternating coface-map complex
  of an augmented cosimplicial object, extended on the left.

## Implementation notes

The rings and coefficient module have independent universes. We lift `R` and `A`
to a common universe to form the Čech conerve over the lifted `R`, tensor with `M`,
and restrict scalars back to `R`. The initial term is `ULift M`, identified with
the tensor of the lifted `R` and `M` by the canonical lift equivalence and left
unitor. Thus, up to these canonical identifications, the complex is indexed in
nonnegative degrees as
`M → A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`; this shifts the source's nonzero
terms by one. Exactness is expressed by `HomologicalComplex.Acyclic`.

The retraction supplied by the section induces a map from the Čech conerve to the constant
cosimplicial object on the base; it and its compatibilities with the augmentation are the
general facts in `CategoryTheory.Arrow.cechSectionMap` and its neighbours, so the argument here
only has to transport them along the coefficient functor and compare homology.  The exactness in
positive degrees of the Moore complex of that constant cosimplicial object — its differentials
being `0, 1, 0, 1, …` — is
`AlgebraicTopology.constantAlternatingCofaceMapComplex_exactAt` of
`library/Preliminaries/SimplicialMethods/ConstantCofaceMapComplex.lean`, where it is proved for an
arbitrary abelian category; it used to be four private lemmas here.

## References

* [Stacks, Tag 023L](https://stacks.math.columbia.edu/tag/023L)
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

/-- The alternating coface-map complex of an augmented cosimplicial object, extended on
the left along a morphism to its augmentation object. -/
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

/-- Tensor an algebra with a coefficient module, allowing independent universes. -/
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

/-- The algebra map, with both rings lifted to a common universe. -/
def algebraMapArrow : Arrow (CommAlgCat.{max u v} (ULift.{v} R)) := by
  letI : Algebra (ULift.{v} R) (ULift.{u} A) := ULift.algebra' R (ULift.{u} A)
  exact Arrow.mk (CommAlgCat.ofHom (Algebra.ofId (ULift.{v} R) (ULift.{u} A)))

/-- The augmented cosimplicial `R`-module obtained from the Čech conerve of `R → A` by
tensoring with the coefficient module. -/
noncomputable def amitsurAugmentation :
    CosimplicialObject.Augmented (ModuleCat.{max u v w} R) :=
  (CosimplicialObject.Augmented.whiskeringObj _ _
    (tensorModuleFunctor (ULift.{v} R) M ⋙
      ModuleCat.restrictScalars (algebraMap R (ULift.{v} R)))).obj
    (algebraMapArrow R A).augmentedCechConerve

/-- The extended Amitsur cochain complex
`M → A ⊗[R] M → A ⊗[R] A ⊗[R] M → ⋯`, up to canonical universe lifts. -/
noncomputable def amitsurExtendedCochainComplex :
    CochainComplex (ModuleCat.{max u v w} R) ℕ :=
  extendedAlternatingCofaceMapComplex (amitsurAugmentation R A M)
    (ModuleCat.of R (ULift.{max u v} M))
    ((ModuleCat.restrictScalars (algebraMap R (ULift.{v} R))).map
      (ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{max u v} M ≃ₗ[ULift.{v} R] M).trans
        (TensorProduct.lid (ULift.{v} R) M).symm).toLinearMap))

end AlgebraicTopology
