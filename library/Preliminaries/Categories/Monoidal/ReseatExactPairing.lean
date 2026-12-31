/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/ReseatExactPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.Categories.Monoidal.ReseatFunctor
public import Preliminaries.Categories.Monoidal.Rigid

/-!
# Exact pairings for two monoidal structures on one category

Let `e : curriedTensor C ≅ T` and `ε : 𝟙_ C ≅ U` be isomorphisms, and give `C` the monoidal
structure with tensor product `T` and unit object `U`. The identity functor is monoidal for the two
structures, in both directions. Hence two objects form an exact pairing for one structure if and
only if they do for the other.

## Main definitions

* `CategoryTheory.MonoidalCategory.reseatMonoidalInverse`: the identity as a monoidal functor to the
  new structure
* `CategoryTheory.MonoidalCategory.exactPairingReseat`,
  `CategoryTheory.MonoidalCategory.exactPairingOfReseat`: exact pairings for the two structures
* `CategoryTheory.MonoidalCategory.exactPairingReseatOfReseat`: exact pairings for two new
  structures

## References

* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {T T' : C ⥤ C ⥤ C} {U : C}

/-- An exact pairing in `C` is an exact pairing for the structure given by `e` and `ε`. -/
@[instance_reducible]
def exactPairingReseat (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X Y : C) [ExactPairing X Y] :
    @ExactPairing C _ (reseat e ε) X Y :=
  @ExactPairing.map C C _ _ _ (reseat e ε) (𝟭 C) (reseatMonoidalInverse e ε) X Y inferInstance

/-- An exact pairing for the structure given by `e` and `ε` is an exact pairing in `C`. -/
@[instance_reducible]
def exactPairingOfReseat (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U) (X Y : C)
    (p : @ExactPairing C _ (reseat e ε) X Y) : ExactPairing X Y :=
  @ExactPairing.map C C _ _ (reseat e ε) _ (𝟭 C) (reseatMonoidal e ε) X Y p

/-- An exact pairing for the structure given by `e` and `ε` is one for the structure given by `e'`
and `ε`. -/
@[instance_reducible]
def exactPairingReseatOfReseat (e : curriedTensor C ≅ T) (e' : curriedTensor C ≅ T')
    (ε : 𝟙_ C ≅ U) (X Y : C) (p : @ExactPairing C _ (reseat e ε) X Y) :
    @ExactPairing C _ (reseat e' ε) X Y :=
  @exactPairingReseat C _ _ T' U e' ε X Y (exactPairingOfReseat e ε X Y p)

end CategoryTheory.MonoidalCategory

end
