/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ReseatFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.Reseat

/-!
# Monoidal functors and re-seated monoidal structures

A functor that is monoidal for two given structures is monoidal for their transports by
`CategoryTheory.MonoidalCategory.reseat`.
-/

@[expose] public noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MC : MonoidalCategory C] {T : C ⥤ C ⥤ C} {U : C}

/-- The identity functor is monoidal from a monoidal structure to its re-seating. -/
@[instance_reducible]
def reseatMonoidalInverse (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) :
    @Functor.Monoidal C _ MC C _ (reseat e ε) (𝟭 C) :=
  @Equivalence.inverseMonoidal C _ (reseat e ε) C _ MC (Equivalence.refl)
    (MonoidalCategory.reseatMonoidal e ε)

variable {D : Type u₂} [Category.{v₂} D] [MD : MonoidalCategory D] {T' : D ⥤ D ⥤ D} {U' : D}

/-- A monoidal functor is monoidal for re-seatings of the monoidal structures of its source and
target. -/
@[instance_reducible]
def Functor.monoidalReseat (F : C ⥤ D) [F.Monoidal] (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    (e' : curriedTensor D ≅ T') (ε' : 𝟙_ D ≅ U') :
    @Functor.Monoidal C _ (reseat e ε) D _ (reseat e' ε') F :=
  @Functor.Monoidal.instComp C _ (reseat e ε) C _ MC D _ (reseat e' ε') (𝟭 C) (F ⋙ 𝟭 D)
    (MonoidalCategory.reseatMonoidal e ε)
    (@Functor.Monoidal.instComp C _ MC D _ MD D _ (reseat e' ε') F (𝟭 D) _
      (reseatMonoidalInverse e' ε'))

end CategoryTheory.MonoidalCategory
