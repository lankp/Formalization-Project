/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedTensorMap.Defs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ConvolutionAssociativity

/-!
# Derived tensor products of morphisms on schemes

For morphisms $a \colon A \to A'$ and $b \colon B \to B'$ in the derived category of a scheme let
$a \otimes^{\mathbf L} b$ be the induced morphism of derived tensor products.  The commutativity and
the associativity of the derived tensor product, its compatibility with derived pullbacks and the
morphism of the projection formula are natural in every variable.

## Main results

* `AlgebraicGeometry.dtenBraidIso_commSq`, `AlgebraicGeometry.dtenAssocIso_commSq`:
  the naturality of the commutativity and of the associativity.
* `AlgebraicGeometry.derivedPullbackTensorIso_commSq`: the naturality of
  $\mathbf Lp^*(A \otimes^{\mathbf L} B) \cong \mathbf Lp^*A \otimes^{\mathbf L} \mathbf Lp^*B$.
* `AlgebraicGeometry.projectionFormulaMap_commSq`: the naturality of
  $\mathbf Rp_*E \otimes^{\mathbf L} A \to
  \mathbf Rp_*(E \otimes^{\mathbf L} \mathbf Lp^*A)$.

## References

* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open CategoryTheory
open DCAG.DerivedTensor.RingedSite
open scoped CategoryTheory.Prod MonoidalCategory

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {V W : Scheme.{u}}

section Functoriality

variable {A A' A'' B B' B'' : DerivedCategory W.Modules}

/-- The morphism $\mathrm{id}_A \otimes^{\mathbf L} \mathrm{id}_B$ is the identity. -/
@[simp]
theorem dtenMap_id (A B : DerivedCategory W.Modules) :
    dtenMap (𝟙 A) (𝟙 B) = 𝟙 (((derivedTensor W).flip.obj B).obj A) :=
  (Functor.uncurry.obj (derivedTensorProductFunctor W.toRingedSpace.sheaf)).map_id (A, B)

/-- The tensor product of composites is the composite of the tensor products: $(a' a)
\otimes^{\mathbf L} (b' b) = (a' \otimes^{\mathbf L} b') (a \otimes^{\mathbf L} b)$. -/
@[reassoc]
theorem dtenMap_comp (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') (b' : B' ⟶ B'') :
    dtenMap (a ≫ a') (b ≫ b') = dtenMap a b ≫ dtenMap a' b' :=
  (Functor.uncurry.obj (derivedTensorProductFunctor W.toRingedSpace.sheaf)).map_comp
    (a ×ₘ b) (a' ×ₘ b')

/-- The morphism $a \otimes^{\mathbf L} b$ is $a \otimes^{\mathbf L} B$ followed by
$A' \otimes^{\mathbf L} b$. -/
theorem dtenMap_eq (a : A ⟶ A') (b : B ⟶ B') :
    dtenMap a b = ((derivedTensor W).flip.obj B).map a ≫
      ((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj A').map b :=
  rfl

/-- The morphism $a \otimes^{\mathbf L} \mathrm{id}_B$ is the value at $a$ of the functor $-
\otimes^{\mathbf L} B$. -/
theorem dtenMap_id_right (a : A ⟶ A') (B : DerivedCategory W.Modules) :
    dtenMap a (𝟙 B) = ((derivedTensor W).flip.obj B).map a :=
  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ B)).trans (Category.comp_id _)

/-- The morphism $\mathrm{id}_A \otimes^{\mathbf L} b$ is the value at $b$ of the functor $A
\otimes^{\mathbf L} -$. -/
theorem dtenMap_id_left (A : DerivedCategory W.Modules) (b : B ⟶ B') :
    dtenMap (𝟙 A) b = ((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj A).map b :=
  (congrArg (· ≫ _) (((derivedTensor W).flip.obj B).map_id A)).trans (Category.id_comp _)

/-- A morphism in the first factor alone may be composed before or after. -/
@[reassoc]
theorem dtenMap_comp_map (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') :
    dtenMap a b ≫ ((derivedTensor W).flip.obj B').map a' = dtenMap (a ≫ a') b := by
  rw [← dtenMap_id_right, ← dtenMap_comp, Category.comp_id]

/-- A morphism in the first factor alone may be composed before. -/
@[reassoc]
theorem map_comp_dtenMap (a : A ⟶ A') (a' : A' ⟶ A'') (b : B ⟶ B') :
    ((derivedTensor W).flip.obj B).map a ≫ dtenMap a' b = dtenMap (a ≫ a') b := by
  rw [← dtenMap_id_right, ← dtenMap_comp, Category.id_comp]

/-- A commutative square in the first factor. -/
theorem dtenMap_commSq_left {A₁ A₁' : DerivedCategory W.Modules} {a : A ⟶ A'} {e : A ⟶ A₁}
    {e' : A' ⟶ A₁'} {a₁ : A₁ ⟶ A₁'} (h : CommSq a e e' a₁) (b : B ⟶ B') :
    CommSq (dtenMap a b) (((derivedTensor W).flip.obj B).map e)
      (((derivedTensor W).flip.obj B').map e') (dtenMap a₁ b) :=
  ⟨by rw [dtenMap_comp_map, h.w, map_comp_dtenMap]⟩

/-- A commutative square in the second factor. -/
theorem dtenMap_commSq_right {B₁ B₁' : DerivedCategory W.Modules} {b : B ⟶ B'} {e : B ⟶ B₁}
    {e' : B' ⟶ B₁'} {b₁ : B₁ ⟶ B₁'} (a : A ⟶ A') (h : CommSq b e e' b₁) :
    CommSq (dtenMap a b)
      (((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj A).map e)
      (((derivedTensorProductFunctor W.toRingedSpace.sheaf).obj A').map e') (dtenMap a b₁) :=
  ⟨by rw [← dtenMap_id_left, ← dtenMap_id_left, ← dtenMap_comp, ← dtenMap_comp, h.w,
    Category.comp_id, Category.id_comp]⟩

end Functoriality

section Constraints

variable {A A' B B' C C' : DerivedCategory W.Modules}

/-- The commutativity of the derived tensor product is natural in both factors. -/
theorem dtenBraidIso_commSq (a : A ⟶ A') (b : B ⟶ B') :
    CommSq (dtenMap a b) ((dtenBraidIso W B).hom.app A) ((dtenBraidIso W B').hom.app A')
      (dtenMap b a) := by
  let : MonoidalCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal W.toRingedSpace.sheaf
  let : SymmetricCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric W.toRingedSpace.sheaf
  have h {A A' B B' : DerivedCategory W.Modules} (a : A ⟶ A') (b : B ⟶ B') :
      dtenMap a b = a ⊗ₘ b := (MonoidalCategory.tensorHom_def a b).symm
  rw [h, h]
  exact ⟨BraidedCategory.braiding_inv_naturality a b⟩

/-- The associativity of the derived tensor product is natural in the three factors. -/
theorem dtenAssocIso_commSq (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :
    CommSq (dtenMap (dtenMap a b) c) ((dtenAssocIso W B C).hom.app A)
      ((dtenAssocIso W B' C').hom.app A') (dtenMap a (dtenMap b c)) := by
  let : MonoidalCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal W.toRingedSpace.sheaf
  have h {A A' B B' : DerivedCategory W.Modules} (a : A ⟶ A') (b : B ⟶ B') :
      dtenMap a b = a ⊗ₘ b := (MonoidalCategory.tensorHom_def a b).symm
  rw [h, h, h, h]
  exact ⟨MonoidalCategory.associator_naturality a b c⟩

end Constraints

section Morphisms

variable (p : V ⟶ W)

/-- The compatibility of derived pullbacks with derived tensor products is natural in both
factors. -/
theorem derivedPullbackTensorIso_commSq {A A' B B' : DerivedCategory W.Modules} (a : A ⟶ A')
    (b : B ⟶ B') :
    CommSq ((derivedPullback p).map (dtenMap a b)) ((derivedPullbackTensorIso p B).hom.app A)
      ((derivedPullbackTensorIso p B').hom.app A')
        (dtenMap ((derivedPullback p).map a) ((derivedPullback p).map b)) :=
  ⟨(DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    p.toLRSHom.toShHom).hom.naturality (a ×ₘ b)⟩

/-- The morphism of the projection formula is natural in both complexes. -/
theorem projectionFormulaMap_commSq {E E' : DerivedCategory V.Modules}
    {A A' : DerivedCategory W.Modules} (e : E ⟶ E') (a : A ⟶ A') :
    CommSq (dtenMap ((derivedPushforward p).map e) a)
      (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap p.toLRSHom.toShHom E A)
      (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap p.toLRSHom.toShHom E' A')
      ((derivedPushforward p).map (dtenMap e ((derivedPullback p).map a))) := by
  have h₁ := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_left
    p.toLRSHom.toShHom e A
  have h₂ := DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_natural_right
    p.toLRSHom.toShHom E' a
  exact ⟨(Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((derivedPushforward p).map_comp _ _).symm)))))⟩

end Morphisms

end AlgebraicGeometry
