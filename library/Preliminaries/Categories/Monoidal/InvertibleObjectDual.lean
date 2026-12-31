/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InvertibleObjectDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.Categories.Monoidal.RigidAdjunction

/-!
# An invertible object and its inverse form an exact pairing

Let `L` be an object of a monoidal category `C` with isomorphisms `L ⊗ L' ≅ 𝟙_ C` and
`L' ⊗ L ≅ 𝟙_ C`. Then `L'` is a left dual of `L`: the inverse of the first isomorphism is the
coevaluation of an exact pairing. Its evaluation differs in general from the second isomorphism.

## Main results

* `CategoryTheory.MonoidalCategory.HasInverse.tensorRightAdjunction`: the adjunction
  `- ⊗ L ⊣ - ⊗ L'`
* `CategoryTheory.MonoidalCategory.HasInverse.isTensorCompatible`: it is compatible with tensor
  products
* `CategoryTheory.MonoidalCategory.HasInverse.exactPairing`: the exact pairing of `L` and `L'`
* `CategoryTheory.MonoidalCategory.IsInvertible.exists_exactPairing`: an invertible object has a
  left dual

## References

* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
* [Stacks Project, Tag 0FFR](https://stacks.math.columbia.edu/tag/0FFR)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

namespace CategoryTheory.MonoidalCategory

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace HasInverse

variable {L : C} (h : HasInverse L)

/-- The inverse of an invertible object is invertible, with inverse the object itself. -/
def hasInverseInv : HasInverse h.inv where
  inv := L
  isoLeft := h.isoRight
  isoRight := h.isoLeft

/-- Tensoring on the right by the inverse of an invertible object is an equivalence. -/
theorem isEquivalence_tensorRight_inv : (tensorRight h.inv).IsEquivalence :=
  h.hasInverseInv.tensorRightEquivalence.isEquivalence_functor

/-- The full faithfulness of `- ⊗ L'`, which makes `f ↦ f ▷ L'` a bijection on hom-sets. -/
def fullyFaithfulTensorRightInv : (tensorRight h.inv).FullyFaithful :=
  have := h.isEquivalence_tensorRight_inv
  .ofFullyFaithful _

/-- The unit isomorphism `A ≅ (A ⊗ L) ⊗ L'` of the two-sided inverse: the right unitor followed
by the inverse of `L ⊗ L' ≅ 𝟙_ C` and the associator. -/
def unitIso (A : C) : A ≅ (A ⊗ L) ⊗ h.inv :=
  (ρ_ A).symm ≪≫ whiskerLeftIso A h.isoLeft.symm ≪≫ (α_ A L h.inv).symm

/-- The forward map of `unitIso A` is `(ρ_ A).inv ≫ A ◁ h.isoLeft.inv ≫ (α_ A L h.inv).inv`. -/
theorem unitIso_hom (A : C) :
    (h.unitIso A).hom = (ρ_ A).inv ≫ A ◁ h.isoLeft.inv ≫ (α_ A L h.inv).inv :=
  rfl

/-- The isomorphism `unitIso` is natural. -/
theorem unitIso_naturality {A B : C} (f : A ⟶ B) :
    f ≫ (h.unitIso B).hom = (h.unitIso A).hom ≫ (f ▷ L) ▷ h.inv := by
  simp only [unitIso_hom, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left]

/-- The isomorphism `unitIso` at `W ⊗ A` followed by the associator is `W` tensored with `unitIso`
at `A`. -/
theorem unitIso_whiskerLeft (W A : C) :
    (h.unitIso (W ⊗ A)).hom ≫ (α_ W A L).hom ▷ h.inv
      = W ◁ (h.unitIso A).hom ≫ (α_ W (A ⊗ L) h.inv).inv := by
  simp only [unitIso_hom, whiskerLeft_comp, Category.assoc]
  rw [show (ρ_ (W ⊗ A)).inv = W ◁ (ρ_ A).inv ≫ (α_ W A (𝟙_ C)).inv from by monoidal,
    Category.assoc, ← associator_inv_naturality_right_assoc,
    show (α_ W A (L ⊗ h.inv)).inv ≫ (α_ (W ⊗ A) L h.inv).inv ≫ (α_ W A L).hom ▷ h.inv
      = W ◁ (α_ A L h.inv).inv ≫ (α_ W (A ⊗ L) h.inv).inv from by monoidal]

/-- The hom-set bijection `Mor(A ⊗ L, B) ≃ Mor(A, B ⊗ L')` of a two-sided inverse: compose the
unit isomorphism with the image under the fully faithful functor `- ⊗ L'`. -/
def homEquiv (A B : C) : (A ⊗ L ⟶ B) ≃ (A ⟶ B ⊗ h.inv) :=
  (h.fullyFaithfulTensorRightInv.homEquiv (X := A ⊗ L) (Y := B)).trans
    (Iso.homCongr (h.unitIso A).symm (Iso.refl (B ⊗ h.inv)))

/-- The bijection `homEquiv` sends `f : A ⊗ L ⟶ B` to `(unitIso A).hom ≫ f ▷ L'`. -/
theorem homEquiv_apply (A B : C) (f : A ⊗ L ⟶ B) :
    h.homEquiv A B f = (h.unitIso A).hom ≫ f ▷ h.inv := by
  simp [homEquiv, fullyFaithfulTensorRightInv, Functor.FullyFaithful.homEquiv,
    Iso.homCongr]

/-- The adjunction `- ⊗ L ⊣ - ⊗ L'` of an object `L` with inverse `L'`. -/
def tensorRightAdjunction : tensorRight L ⊣ tensorRight h.inv :=
  Adjunction.mkOfHomEquiv
    { homEquiv := h.homEquiv
      homEquiv_naturality_left_symm := fun {A' A B} f g ↦ by
        rw [Equiv.symm_apply_eq, h.homEquiv_apply]
        change _ = (h.unitIso A').hom ≫ (f ▷ L ≫ (h.homEquiv A B).symm g) ▷ h.inv
        rw [comp_whiskerRight, ← Category.assoc, ← h.unitIso_naturality, Category.assoc,
          ← h.homEquiv_apply, Equiv.apply_symm_apply]
      homEquiv_naturality_right := fun {A B B'} f g ↦ by
        simp only [h.homEquiv_apply]
        change _ = ((h.unitIso A).hom ≫ f ▷ h.inv) ≫ g ▷ h.inv
        rw [comp_whiskerRight, Category.assoc] }

/-- The hom-set bijection of `tensorRightAdjunction` is `homEquiv`. -/
theorem tensorRightAdjunction_homEquiv (A B : C) :
    (h.tensorRightAdjunction).homEquiv A B = h.homEquiv A B := by
  rw [tensorRightAdjunction, Adjunction.mkOfHomEquiv_homEquiv]

/-- The adjunction `- ⊗ L ⊣ - ⊗ L'` is compatible with tensor products from the left. -/
theorem isTensorCompatible : (h.tensorRightAdjunction).IsTensorCompatible := by
  intro W Z Z' f
  rw [h.tensorRightAdjunction_homEquiv, h.tensorRightAdjunction_homEquiv, h.homEquiv_apply,
    h.homEquiv_apply, comp_whiskerRight, ← Category.assoc, h.unitIso_whiskerLeft,
    whiskerLeft_comp]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle]

/-- An object `L` and its inverse `L'` form an exact pairing: `L'` is a left dual of `L`. -/
@[instance_reducible]
def exactPairing : ExactPairing L h.inv :=
  h.isTensorCompatible.exactPairing

/-- **The coevaluation of the pairing is the given isomorphism `𝟙_ C ≅ L ⊗ L'`.** This pins the
pairing down on the coevaluation side: it is not an unconstrained morphism of its type, but the
inverse of the isomorphism the `HasInverse` datum carries. The evaluation is *not* `h.isoRight`;
see the module docstring. -/
theorem coevaluation_exactPairing :
    letI := h.exactPairing
    (η_ L h.inv : 𝟙_ C ⟶ L ⊗ h.inv) = h.isoLeft.inv := by
  let := h.exactPairing
  change h.tensorRightAdjunction.tensorCoevaluation = _
  rw [Adjunction.tensorCoevaluation_def, h.tensorRightAdjunction_homEquiv, h.homEquiv_apply,
    unitIso_hom, Category.assoc, Category.assoc,
    show (α_ (𝟙_ C) L h.inv).inv ≫ (λ_ L).hom ▷ h.inv = (λ_ (L ⊗ h.inv)).hom from by monoidal,
    leftUnitor_naturality, unitors_equal, Iso.inv_hom_id_assoc]

end HasInverse

/-- An invertible object of a monoidal category has a left dual. -/
theorem IsInvertible.exists_exactPairing {L : C} (h : IsInvertible L) :
    ∃ N : C, Nonempty (ExactPairing L N) :=
  h.elim fun h ↦ ⟨h.inv, ⟨h.exactPairing⟩⟩

/-! ### Non-vacuity of the hypothesis

`HasInverse` and `IsInvertible` are the hypotheses of the two results above, so their content
depends on those data having inhabitants. The unit object supplies one over every monoidal
category, assuming nothing.
-/

/-- The unit object is its own inverse. -/
def hasInverseUnit : HasInverse (𝟙_ C) where
  inv := 𝟙_ C
  isoLeft := λ_ (𝟙_ C)
  isoRight := λ_ (𝟙_ C)

/-- The unit object of a monoidal category is invertible. -/
theorem isInvertible_unit : IsInvertible (𝟙_ C) := ⟨hasInverseUnit⟩

end CategoryTheory.MonoidalCategory

end
