/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentMayerVietorisStageCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentMayerVietoris

/-!
# The single Mayer--Vietoris cover of the union step of Tag 0DI7, read at the stages

The union step of Stacks 0DI7 compares the four systems of derived morphism sets attached to
`U₀`, `V₀`, `U₀ ∩ V₀` and `U₀ ∪ V₀` of a relative descent situation. The Mayer--Vietoris
sequence of Stacks 08BW that relates them is instantiated **once**, on the single scheme
`U₀ ∪ V₀` covered by the two opens cut out there by `U₀` and by `V₀`, and then pushed to each
stage and to the limit by the derived pullback, which is a triangulated functor. Instantiating
it once is what makes the connecting homomorphism usable: each stage's connecting map is the
image of one fixed map under a functor, so its compatibility with the transition maps is the
cocycle identity of Tag 0D5S rather than a comparison of two independently chosen connecting
maps on two different spaces.

This file supplies the geometry and the shift bookkeeping that the push-forward needs: the two
opens of `U₀ ∪ V₀` and the fact that they cover it, the identification of the opens they cut out
at a stage with the open ranges along which
`AlgebraicGeometry.RelativeDescentSituation.homRestrictToSmaller` restricts, and the
identification of the derived morphism sets of a shifted second argument with the shifted
morphism sets the Mayer--Vietoris sequence is stated in.

## Main definitions

* `AlgebraicGeometry.RelativeDescentSituation.restrictSupOpenLeft` and `restrictSupOpenRight`:
  the two opens of `U₀ ∪ V₀` cut out by `U₀` and by `V₀`.

## Main results

* `AlgebraicGeometry.RelativeDescentSituation.restrictSupOpenLeft_sup_restrictSupOpenRight`:
  **the two opens cover `U₀ ∪ V₀`**, which is the hypothesis `U ⊔ V = ⊤` of Stacks 08BW.

## Implementation notes

The two opens are `(U₀ ⊔ V₀).ι ⁻¹ᵁ U₀` and `(U₀ ⊔ V₀).ι ⁻¹ᵁ V₀`, so that they cover by
`AlgebraicGeometry.Scheme.Opens.ι_preimage_self` and their intersection is the open cut out by
`U₀ ⊓ V₀` by `AlgebraicGeometry.Scheme.Hom.preimage_inf`, both on the nose. Taking instead the
opens abstractly isomorphic to `U₀` and `V₀` over `U₀ ∪ V₀` would make the cover a transported
equality and every later comparison carry that transport.

The shift isomorphism is the composite of the commutation of the two derived pullbacks with the
shift, which is `DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift`, the first
clause of Stacks 06YJ. No flatness and no boundedness enters.

## References

* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace AlgebraicGeometry.RelativeDescentSituation

variable {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)] (D : RelativeDescentSituation.{u, u} I)

attribute [local implicit_reducible] restrict

variable (K₀ : DerivedCategory (SheafOfModules.{u} (structureSheafRing D.X₀.left.toRingedSpace)))

/-! ### The two opens of the union -/

section Cover

variable (U₀ V₀ : D.X₀.left.Opens)

/-- The open of `U₀ ∪ V₀` cut out by `U₀`. -/
abbrev restrictSupOpenLeft : (U₀ ⊔ V₀ : D.X₀.left.Opens).toScheme.Opens :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι ⁻¹ᵁ U₀

/-- The open of `U₀ ∪ V₀` cut out by `V₀`. -/
abbrev restrictSupOpenRight : (U₀ ⊔ V₀ : D.X₀.left.Opens).toScheme.Opens :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι ⁻¹ᵁ V₀

/-- **The two opens cut out by `U₀` and by `V₀` cover `U₀ ∪ V₀`.** This is the hypothesis
`U ⊔ V = ⊤` under which the Mayer--Vietoris sequence of Stacks 08BW is available, and it holds
on the nose because the two opens are taken as preimages. -/
theorem restrictSupOpenLeft_sup_restrictSupOpenRight :
    D.restrictSupOpenLeft U₀ V₀ ⊔ D.restrictSupOpenRight U₀ V₀ = ⊤ :=
  (U₀ ⊔ V₀ : D.X₀.left.Opens).ι_preimage_self

end Cover

end AlgebraicGeometry.RelativeDescentSituation

end
