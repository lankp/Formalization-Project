/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MapHomologicalComplexExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exactness, opcycles and augmentations under an additive functor

Let `F : C ⥤ D` be an additive functor between preadditive categories.

## Main definitions

* `CategoryTheory.Functor.mapHomologicalComplexOpcyclesFunctorIso`: if `F` preserves homology, it
  commutes with opcycles.
* `CochainComplex.mapHomologicalComplexAugmentIso`: `F` commutes with the augmentation of a cochain
  complex.

## Main results

* `HomologicalComplex.ExactAt.map`: if `F` preserves homology, it preserves exactness in a degree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D]

/-- An additive functor that preserves homology preserves exactness of a complex in a degree. -/
lemma ExactAt.map {K : HomologicalComplex C c} {i : ι} (hK : K.ExactAt i) (F : C ⥤ D)
    [F.Additive] [F.PreservesHomology] :
    ((F.mapHomologicalComplex c).obj K).ExactAt i :=
  ShortComplex.Exact.map hK F

end HomologicalComplex

namespace CategoryTheory.Functor

variable {ι : Type*} (c : ComplexShape ι) {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [CategoryWithHomology C] [CategoryWithHomology D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (i : ι)

/-- For an additive functor `F` that preserves homology, the natural isomorphism between the
opcycles in degree `i` of `F(K)` and the image under `F` of those of `K`. -/
def mapHomologicalComplexOpcyclesFunctorIso :
    F.mapHomologicalComplex c ⋙ HomologicalComplex.opcyclesFunctor D c i ≅
      HomologicalComplex.opcyclesFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K ↦ (K.sc i).mapOpcyclesIso F)
    (fun φ ↦ ShortComplex.mapOpcyclesIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C c i).map φ) F)

/-- The components of `Functor.mapHomologicalComplexOpcyclesFunctorIso` are the isomorphisms
`ShortComplex.mapOpcyclesIso`. -/
@[simp]
lemma mapHomologicalComplexOpcyclesFunctorIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexOpcyclesFunctorIso c i).hom.app K =
      ((K.sc i).mapOpcyclesIso F).hom :=
  rfl

end CategoryTheory.Functor

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  (K : CochainComplex C ℕ) {X : C} (f : X ⟶ K.X 0) (w : f ≫ K.d 0 1 = 0)

include w

/-- If the composition of `f : X ⟶ K.X 0` with the differential of `K` is zero, then so is that of
`F(f)` with the differential of `F(K)`. -/
lemma map_augment_w (F : C ⥤ D) [F.Additive] :
    F.map f ≫ ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K).d 0 1 = 0 := by
  simp [← F.map_comp, w]

/-- The image under an additive functor `F` of the complex `K` augmented by `f` is `F(K)` augmented
by `F(f)`. The components of the isomorphism are identities. -/
def mapHomologicalComplexAugmentIso (F : C ⥤ D) [F.Additive] :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (augment K f w) ≅
      augment ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj K) (F.map f)
        (map_augment_w K f w F) where
  hom :=
    { f := fun | 0 => 𝟙 _ | _ + 1 => 𝟙 _
      comm' := fun i j _ ↦ by rcases j with (_ | _ | j) <;> cases i <;> aesop }
  inv :=
    { f := fun | 0 => 𝟙 _ | _ + 1 => 𝟙 _
      comm' := fun i j _ ↦ by rcases j with (_ | _ | j) <;> cases i <;> aesop }
  hom_inv_id := by ext i; cases i <;> simp
  inv_hom_id := by ext i; cases i <;> simp

end CochainComplex
