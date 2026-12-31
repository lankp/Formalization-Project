/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistedSheaf/BaseCase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import SchemeTheory.Varieties.TwistedSheaf.Descent

/-!
# Twists of a sheaf that is unchanged by invertible sheaves

If `𝒢 ⊗ M ≅ 𝒢` for every invertible sheaf `M`, then all twists of `𝒢` by powers of invertible
sheaves are isomorphic to `𝒢`. If moreover `𝒢` is coherent on a proper scheme over a field, then all
twists have the Euler characteristic of `𝒢`.

## Main definitions

* `AlgebraicGeometry.twistListIsoOfTensorInvertibleIso`: the twists of such a sheaf along a list of
  indices are isomorphic to it.
* `AlgebraicGeometry.twistedSheafIsoOfTensorInvertibleIso`: the twists of such a sheaf are
  isomorphic to it.

## Main results

* `AlgebraicGeometry.eulerCharacteristic_twistedSheaf_eq_of_tensorInvertibleIso`: the twists of such
  a sheaf have the same Euler characteristic.

## References

* [Stacks Project, Tag 0BEM](https://stacks.math.columbia.edu/tag/0BEM)
* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0BEJ](https://stacks.math.columbia.edu/tag/0BEJ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace
open DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules.TensorPower (tensorPower isInvertible_tensorPower)

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {r : ℕ} (L : Fin r → X.Modules)
  [∀ i, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L i)]

/-- The tensor product of two sheaves of modules on `X`. -/
local macro:70 M:term:70 " ⊗ₛ " N:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, Presheaf.isSheaf_of_isSheaf_comp _
    X.presheaf (forget₂ CommRingCat RingCat) X.ringCatSheaf.2⟩).obj $M).obj $N)

/-- If `𝒢 ⊗ M ≅ 𝒢` for every invertible sheaf `M`, then the twist of `𝒢` along a list is
isomorphic to `𝒢`. -/
def twistListIsoOfTensorInvertibleIso (e : Fin r → ℤ) (G : X.Modules)
    (h : ∀ M : X.Modules, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M →
      ((G ⊗ₛ M : X.Modules) ≅ G)) :
    ∀ l : List (Fin r), twistList L e l G ≅ G
  | [] => Iso.refl _
  | i :: t =>
    twistListIso L e t
      (h _ (DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.presheaf X.ringCatSheaf.2
        (L i) (e i))) ≪≫
      twistListIsoOfTensorInvertibleIso e G h t

/-- If `𝒢 ⊗ M ≅ 𝒢` for every invertible sheaf `M`, then every twist of `𝒢` is isomorphic to `𝒢`. -/
def twistedSheafIsoOfTensorInvertibleIso (G : X.Modules)
    (h : ∀ M : X.Modules, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M →
      ((G ⊗ₛ M : X.Modules) ≅ G))
    (n : Fin r → ℤ) : twistedSheaf G L n ≅ G :=
  twistListIsoOfTensorInvertibleIso L n G h (List.finRange r)

attribute [local instance] twistedSheaf_isCoherent

section EulerCharacteristic

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k)) [IsProper f]

/-- If `𝒢` is a coherent sheaf on a proper scheme over a field and `𝒢 ⊗ M ≅ 𝒢` for every invertible
sheaf `M`, then every twist of `𝒢` has the Euler characteristic of `𝒢`. -/
theorem eulerCharacteristic_twistedSheaf_eq_of_tensorInvertibleIso (G : X.Modules)
    (hG : SheafOfModules.IsCoherent G)
    (h : ∀ M : X.Modules, DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M →
      ((G ⊗ₛ M : X.Modules) ≅ G))
    (n : Fin r → ℤ) :
    eulerCharacteristic k f (twistedSheaf G L n) = eulerCharacteristic k f G :=
  eulerCharacteristic_eq_of_iso k f (twistedSheafIsoOfTensorInvertibleIso L G h n)

end EulerCharacteristic

end AlgebraicGeometry

end
