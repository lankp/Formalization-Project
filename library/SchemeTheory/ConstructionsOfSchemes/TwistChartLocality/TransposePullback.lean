/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistChartLocality/TransposePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist

/-!
# Applying a further left adjoint to an inverse adjoint transpose

Let `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` be adjunctions, so that `L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁`. A
morphism `g : X ⟶ R₁.obj Y` has an inverse adjoint transpose `θ : L₁.obj X ⟶ Y` along the first
adjunction, and `L₂.map θ` is then a morphism out of `(L₁ ⋙ L₂).obj X`. This file identifies it
as an inverse adjoint transpose along the composite adjunction: it is the transpose of `g`
followed by `R₁` applied to the unit of the second adjunction.

The geometric case this is written for is `L₁ = h^*` for a morphism of schemes `h` and
`L₂ = (-)|_V` the restriction to an open `V`, where it says that the restriction to `V` of the
comparison map `θ` of Tag 01MY is again an inverse adjoint transpose, of a morphism built from
the adjoint comparison `DCAG.AlgebraicGeometry.ProjTwistCompare.twistPushforwardMap`, which
does have a formula on sections. That is what makes the restriction of `θ` to a chart accessible
at all: `θ` itself has no formula on sections, and neither does its restriction, but both are
determined by a morphism that does.

## Main results

* `DCAG.AlgebraicGeometry.TwistChartLocality.map_homEquiv_symm`: **the identification.**

## Implementation notes

The proof is the triangle-free half of the adjunction calculus: apply the composite `homEquiv`
to both sides, expand it with `CategoryTheory.Adjunction.comp_unit_app`, and use naturality of
the unit of the second adjunction at `θ`. No triangle identity is needed.

`DCAG.AlgebraicGeometry.TwistChartLocality.restrictFunctor_map_twistTranspose` is stated with
the composite adjunction `(pullbackPushforwardAdjunction (mapHom 𝒜 ℬ ψ)).comp
(restrictAdjunction V.ι)` rather than with the adjunction of the composite morphism
`V.ι ≫ mapHom 𝒜 ℬ ψ`. The two left adjoints are isomorphic, but so are their right adjoints
only, so passing between them is a conjugation rather than a rewriting; keeping the composite
adjunction leaves that conjugation to the consumer, which is where the morphism it is applied
to is known.

It is also stated on the transpose rather than on `θ n` itself, which is that transpose followed
by `DCAG.AlgebraicGeometry.ProjTwistCompare.restrictFunctorIsoPullback` at `𝒪_{Proj ℬ}(n)`.
Writing it on `θ n` requires unfolding `twistMap`, and with the local reducibility attributes of
`Proj` in force the resulting definitional check exhausts the heartbeat budget; the final
isomorphism is left for the consumer to compose, which costs nothing.

## References

* [Stacks Project, Tag 01MY](https://stacks.math.columbia.edu/tag/01MY)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjShared DCAG.AlgebraicGeometry.ProjTwistChain
open DCAG.AlgebraicGeometry.ProjTwistCompare

namespace DCAG.AlgebraicGeometry.TwistChartLocality

/-! ### The abstract identification -/

section Abstract

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- **A further left adjoint applied to an inverse adjoint transpose is again one.** For
`g : X ⟶ R₁.obj Y`, the image under `L₂` of the transpose of `g` along `adj₁` is the transpose,
along the composite adjunction, of `g` followed by `R₁` applied to the unit of `adj₂`. -/
public theorem map_homEquiv_symm {X : C} {Y : D} (g : X ⟶ R₁.obj Y) :
    L₂.map ((adj₁.homEquiv X Y).symm g) =
      ((adj₁.comp adj₂).homEquiv X (L₂.obj Y)).symm
        (g ≫ R₁.map (adj₂.unit.app Y)) := by
  rw [Equiv.eq_symm_apply, Adjunction.comp_homEquiv]
  simp [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit]

end Abstract

end DCAG.AlgebraicGeometry.TwistChartLocality

end
