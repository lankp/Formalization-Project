/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/ProductIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The ideal of the complement of a product of opens

Let `X` and `Y` be schemes over `S`, and `U ⊆ X` and `V ⊆ Y` opens with complements of ideals `I`
and `I'`.  The ideal `pr₁^* I · pr₂^* I'` on `X ×_S Y` has the complement of `U ×_S V` as support.

## Main definitions

* `complementIdeal`: the ideal of the reduced closed subscheme on the complement of an open.
* `externalProduct`: the ideal `pr₁^* I · pr₂^* I'`.

## Main results

* `coe_support_externalProduct_eq_compl`: the support of the product.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0FZ0
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y S : Scheme.{u}}

/-- The complement of an open, as a closed subset. -/
def complAsCloseds (U : X.Opens) : Closeds X :=
  ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩

/-- The underlying set of the complement of `U`. -/
@[simp]
lemma coe_complAsCloseds (U : X.Opens) : (complAsCloseds U : Set X) = (U : Set X)ᶜ := rfl

/-- The ideal of the reduced closed subscheme on the complement of an open. -/
@[ega "III 2.6.2.5"]
noncomputable def complementIdeal (U : X.Opens) : X.IdealSheafData :=
  vanishingIdeal (complAsCloseds U)

/-- The support of the ideal of the complement of `U` is the complement of `U`. -/
@[simp]
lemma coe_support_complementIdeal (U : X.Opens) :
    ((complementIdeal U).support : Set X) = (U : Set X)ᶜ := by
  simp [complementIdeal]

/-- The ideal `pr₁^* I · pr₂^* I'` on `X ×_S Y`. -/
noncomputable def externalProduct (f : X ⟶ S) (g : Y ⟶ S)
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) : (pullback f g).IdealSheafData :=
  I.comap (pullback.fst f g) * I'.comap (pullback.snd f g)

/-- The support of `pr₁^* I · pr₂^* I'` is the union of the inverse images of the supports of `I`
and `I'`. -/
lemma coe_support_externalProduct (f : X ⟶ S) (g : Y ⟶ S)
    (I : X.IdealSheafData) (I' : Y.IdealSheafData) :
    ((externalProduct f g I I').support : Set ↥(pullback f g)) =
      (pullback.fst f g).base ⁻¹' (I.support : Set X) ∪
        (pullback.snd f g).base ⁻¹' (I'.support : Set Y) := by
  simp [externalProduct]

/-- If `I` and `I'` have the complements of `U` and `V` as supports, then `pr₁^* I · pr₂^* I'` has
the complement of `U ×_S V` as support. -/
theorem coe_support_externalProduct_eq_compl (f : X ⟶ S) (g : Y ⟶ S)
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {U : X.Opens} {V : Y.Opens}
    (hI : (I.support : Set X) = (U : Set X)ᶜ) (hI' : (I'.support : Set Y) = (V : Set Y)ᶜ) :
    ((externalProduct f g I I').support : Set ↥(pullback f g)) =
      ((pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V :
        (pullback f g).Opens) : Set ↥(pullback f g))ᶜ := by
  rw [coe_support_externalProduct, hI, hI', Set.preimage_compl, Set.preimage_compl,
    ← Set.compl_inter]
  rfl

/-- If the closed set `Z` is the complement of `W`, then `W` is the complement of `Z`. -/
private theorem compl_eq_of_coe_eq_compl {T : Scheme.{u}} {Z : Closeds T} {W : T.Opens}
    (h : (Z : Set T) = (W : Set T)ᶜ) : Z.compl = W :=
  Opens.ext <| by rw [show (Z.compl : Set T) = (Z : Set T)ᶜ from rfl, h, compl_compl]

/-- If `I` and `I'` have the complements of `U` and `V` as supports, then the complement of the
support of `pr₁^* I · pr₂^* I'` is `U ×_S V`. -/
theorem support_externalProduct_compl (f : X ⟶ S) (g : Y ⟶ S)
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {U : X.Opens} {V : Y.Opens}
    (hI : (I.support : Set X) = (U : Set X)ᶜ) (hI' : (I'.support : Set Y) = (V : Set Y)ᶜ) :
    ((externalProduct f g I I').support.compl : (pullback f g).Opens) =
      pullback.fst f g ⁻¹ᵁ U ⊓ pullback.snd f g ⁻¹ᵁ V :=
  compl_eq_of_coe_eq_compl (coe_support_externalProduct_eq_compl f g hI hI')

end AlgebraicGeometry.Scheme.IdealSheafData
