/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PullbackSections/Stalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Schemes.PullbackSections.Affine

/-!
# The sections of a quasi-coherent pullback to the spectrum of a stalk are the stalk

Let `ℱ` be a quasi-coherent `𝒪_Y`-module and `y` a point of `Y`. The canonical morphism
`Spec 𝒪_{Y,y} ⟶ Y` lies over every open neighbourhood of `y`, so a section of `ℱ` over an open
`U ∋ y` can be pulled back to a global section of `(Y.fromSpecStalk y)^* ℱ`, and

  `Γ(Spec 𝒪_{Y,y}, (Y.fromSpecStalk y)^* ℱ) ≅ ℱ_y`

as `𝒪_{Y,y}`-modules, the comparison carrying the pullback of a section to its germ at `y`.

For an affine open `U ∋ y`, both sides are the localisation of `Γ(ℱ, U)` at the prime of
`Γ(Y, U)` corresponding to `y`.

## Main results

* `AlgebraicGeometry.fromSpecStalk_appLE_top`: the map on sections of `Spec 𝒪_{Y,y} ⟶ Y` from `U`
  to the whole of `Spec 𝒪_{Y,y}` is the germ map followed by `Scheme.ΓSpecIso`.
* `AlgebraicGeometry.isLocalization_sections_fromSpecStalk`: `Γ(Spec 𝒪_{Y,y}, ⊤)` is the
  localisation of `Γ(Y, U)` at the prime corresponding to `y`.

## Implementation notes

`AlgebraicGeometry.affinePullbackSectionsBaseChangeIso` is made locally irreducible. Its source is
a tensor product whose `Module Γ(X, U) Γ(Z, V)` instance is `Module.compHom`, while the tensor
product `Γ(Z, V) ⊗ Γ(F, U)` written with the algebra structure of
`AlgebraicGeometry.Scheme.Hom.appLE` carries `Algebra.toModule`; the two are definitionally equal,
but identifying `1 ⊗ₜ a` across that boundary inside an application of the comparison unfolds the
comparison and exhausts the recursion budget unless the comparison is opaque.

The module structures on `Γ(f^*F, V)` and on the stalk are supplied explicitly throughout:
typeclass resolution does not find a module structure on the stalk of an `X.Modules` over the
stalk of the structure sheaf.

`AlgebraicGeometry.exists_fromSpecStalkSectionsStalkLinearEquiv` states the comparison and its
normalisation together, as an existential, rather than as a definition plus a `simp` lemma: the
type of `AlgebraicGeometry.fromSpecStalkSectionsStalkEquiv` carries the two module structures as
`let`s, and a `let`-headed function type is not seen through by the coercion to a function, so that
definition cannot be applied to an argument inside a statement.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01HX](https://stacks.math.columbia.edu/tag/01HX)
-/

@[expose] public noncomputable section

open CategoryTheory TensorProduct Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry

attribute [local irreducible] affinePullbackSectionsBaseChangeIso

/-! ### The spectrum of a stalk -/

/-- **The whole of `Spec 𝒪_{Y,y}` lies over every open neighbourhood of `y`.** The range of
`Spec 𝒪_{Y,y} ⟶ Y` is the set of points specialising to `y`. -/
public theorem le_preimage_fromSpecStalk_of_mem {Y : Scheme.{u}} (y : Y) (U : Y.Opens)
    (hy : y ∈ U) :
    (⊤ : (Spec (Y.presheaf.stalk y)).Opens) ≤ Y.fromSpecStalk y ⁻¹ᵁ U := by
  intro p _
  have hmem : (Y.fromSpecStalk y).base p ∈ Set.range (Y.fromSpecStalk y).base := ⟨p, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hmem
  exact hmem.mem_open U.isOpen hy

/-- **The map on sections of `Spec 𝒪_{Y,y} ⟶ Y`, from an open neighbourhood of `y` to the whole of
`Spec 𝒪_{Y,y}`, is the germ map at `y`** followed by the identification of `𝒪_{Y,y}` with the
global functions on its spectrum. -/
public theorem fromSpecStalk_appLE_top {Y : Scheme.{u}} (y : Y) {U : Y.Opens} (hy : y ∈ U) :
    (Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy) =
      Y.presheaf.germ U y hy ≫ (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv := by
  rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hy]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [show ((homOfLE le_top : (Y.fromSpecStalk y) ⁻¹ᵁ U ⟶ ⊤)).op ≫
      (homOfLE (le_preimage_fromSpecStalk_of_mem y U hy)).op
      = (𝟙 (op (⊤ : (Spec (Y.presheaf.stalk y)).Opens))) from Subsingleton.elim _ _]
  simp

/-- `AlgebraicGeometry.fromSpecStalk_appLE_top` read on an element. -/
public theorem fromSpecStalk_appLE_top_apply {Y : Scheme.{u}} (y : Y) {U : Y.Opens} (hy : y ∈ U)
    (r : Γ(Y, U)) :
    ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom r =
      (Scheme.ΓSpecIso (Y.presheaf.stalk y)).inv.hom ((Y.presheaf.germ U y hy).hom r) :=
  (ConcreteCategory.congr_hom (fromSpecStalk_appLE_top y hy) r).trans
    (CommRingCat.comp_apply _ _ r)

/-- **The global functions on `Spec 𝒪_{Y,y}` are the localisation of the functions on an affine
neighbourhood of `y` at the prime of `y`.** -/
public theorem isLocalization_sections_fromSpecStalk {Y : Scheme.{u}} (y : Y) {U : Y.Opens}
    (hU : IsAffineOpen U) (hy : y ∈ U) :
    letI : Algebra Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) :=
      ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom.toAlgebra
    IsLocalization (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      Γ(Spec (Y.presheaf.stalk y), ⊤) := by
  let : Algebra Γ(Y, U) (Y.presheaf.stalk y) := (Y.presheaf.germ U y hy).hom.toAlgebra
  let : Algebra Γ(Y, U) Γ(Spec (Y.presheaf.stalk y), ⊤) :=
    ((Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk_of_mem y U hy)).hom.toAlgebra
  let : IsLocalization.AtPrime (Y.presheaf.stalk y) (hU.primeIdealOf ⟨y, hy⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hy⟩
  exact (IsLocalization.isLocalization_iff_of_algEquiv _
    (AlgEquiv.ofRingEquiv
      (f := (Scheme.ΓSpecIso (Y.presheaf.stalk y)).symm.commRingCatIsoToRingEquiv)
      fun r => (fromSpecStalk_appLE_top_apply y hy r).symm)).mp inferInstance

end AlgebraicGeometry

end
