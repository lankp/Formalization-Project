/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjMorphismFromSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartCocycle
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled

/-!
# The morphism `r_{L, ψ} : U(ψ) ⟶ Proj_S(𝒜)` into a relative Proj

Let `S` be a scheme and `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN), let
`f : X ⟶ S` be a morphism of schemes, `L` an invertible module on `X` and `ψ` a graded map from
`f^*𝒜` to the powers of `L`. **Tag 01O9** produces, on the open `U(ψ) ⊆ X` where `ψ` generates,
a morphism

`r_{L, ψ} : U(ψ) ⟶ Proj_S(𝒜)`

over `S`, together with a homomorphism `θ` of graded `𝒪_{U(ψ)}`-algebras from the pullback of
`⨁_{d ≥ 0} 𝒪(d)` to `⨁_{d ≥ 0} L^{⊗ d}|_{U(ψ)}`, and asserts that the pair is characterized by
three properties:

1. for every open `V ⊆ S` and every `d ≥ 0` the square relating the two readings of `ψ` on
   `𝒜_d(V)` — one into `Γ(f^{-1}(V), L^{⊗ d})`, one into `Γ(π^{-1}(V), 𝒪(d))` followed by `θ`
   and restriction to `f^{-1}(V) ∩ U(ψ)` — commutes;
2. on an open `W ⊆ X` where `ψ|_W` is surjective onto `L^{⊗ d}|_W`, the restriction of
   `r_{L, ψ}` is the morphism `W ⟶ Proj_S(𝒜)` of Definition 27.16.7 (Tag 01O0);
3. for an affine open `V ⊆ S` the restriction of the triple `(U(ψ), r_{L, ψ}, θ)` to
   `U(ψ) ∩ f^{-1}(V)` matches, through the chart `i_V` of Tag 01NQ, the triple
   `(U(ψ'), r_{L, ψ'}, θ')` of Lemma 27.14.1 (**Tag 01NK**) for the induced map
   `ψ' : A = 𝒜(V) → Γ_*(f^{-1}(V), L)`.

The source's proof is: build `(r, θ)` locally on `S` by property (3), and glue, the local pieces
agreeing by the uniqueness in Lemma 27.14.1. "Details omitted."

This file carries out the **affine-local** half of that for the **morphism**. The absolute Lemma
27.14.1 is available as `DCAG.AlgebraicGeometry.ProjChartFullGraded.GradedSections.glued`;
composing it with the chart of Tag 01NQ gives `r_{L, ψ}` over an affine open of the base, and
that composite — with its restriction property, its preimage computation and its uniqueness — is
what the four tagged declarations below state, unconditionally. The glueing of those local
morphisms into a global `r_{L, ψ}` is also carried out, but only from local data that is *given*
rather than derived from a global `(L, ψ)`, and only under a *hypothesis* that the local
morphisms agree on the overlaps; those four declarations therefore carry **no** project tag. See
"The glued morphism of this file" below for what that glueing does and does not say, and for
where the global `r_{L, ψ}` of a global datum is delivered instead.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjFromSections.chartIsOpenImmersion`: a chart of the
  relative Proj is an open immersion, being the base change of the inclusion of its affine open.

## The glued morphism of this file

`glued`, `homOfLE_glued`, `eq_glued_of_homOfLE_eq` and `existsUnique_glued` glue local triples
indexed by a family of affine opens of the base, and take the agreement of the local morphisms on
the overlaps, `hagree`, as an argument; for unrelated local triples that agreement is false, so
they are a glueing step at that shape, not the tag. The morphism `r_{ℒ,ψ}` of a global datum is
`…RelativeProjInvertibleMorphism.GradedPowerMap.globalMorphism`, glued over the preimages of the
affine opens of the base with no overlap condition, and the whole statement of
[Stacks, Tag 01O9] is `DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism.tag01O9`.

## Implementation notes

The cover and the glued morphism are introduced as named definitions, and the cover's structure
maps are identified with the inclusions of opens by `totalCover_f`, which holds by `rfl`. Doing
the glueing inline instead — applying `AlgebraicGeometry.Scheme.Cover.glueMorphisms` to
`AlgebraicGeometry.Scheme.Opens.iSupOpenCover` at the point of use — makes the unifier unfold
the image opens `(f^{-1}(V_i)).ι ''ᵁ U(ψ_i)` while matching the cover's `X` and `f` fields, and
does not terminate within the default heartbeat budget. The same discipline is what the library's
Tag 01NK uses for its own cover.

A local piece is `(f^{-1}(V_i)).ι ''ᵁ U(ψ_i)`, the image in `X` of the open `U(ψ_i)` of
`f^{-1}(V_i)`, and `localChart` is `relativeChart` precomposed with
`AlgebraicGeometry.Scheme.Hom.isoImage`, the canonical isomorphism of an open of an open with
its image. That is what puts the local morphisms, which are defined on opens of different
schemes, on opens of the one scheme `X` so that they can be glued.

## References

* [Stacks Project, Tag 01O9](https://stacks.math.columbia.edu/tag/01O9)
* [Stacks Project, Tag 01NK](https://stacks.math.columbia.edu/tag/01NK)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01O0](https://stacks.math.columbia.edu/tag/01O0)
* [Stacks Project, Tag 01O8](https://stacks.math.columbia.edu/tag/01O8)
* [Stacks Project, Tag 0D2Y](https://stacks.math.columbia.edu/tag/0D2Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.NonvanishingOpen (nonvanishingOpen)
open DCAG.TensorPowers (natTensorPow)
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u v

namespace DCAG.AlgebraicGeometry.RelativeProjFromSections

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-! ### The morphism over one affine open of the base -/

section Affine

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S} (rp : RelativeProjData A)
  (V : S.Opens) (hV : IsAffineOpen V) {T : Scheme.{u}} {L : T.Modules}
  [DCAG.Ample.IsInvertibleModule T L]

/-- A chart of the relative homogeneous spectrum is an open immersion: by Tag 01NQ it is the
base change of the inclusion `V ⊆ S` of its affine open along the structure morphism, and open
immersions are stable under base change. -/
instance chartIsOpenImmersion : IsOpenImmersion (rp.chart V hV) :=
  MorphismProperty.of_isPullback (rp.chart_isPullback V hV).flip (P := @IsOpenImmersion)
    (by infer_instance)

end Affine

end DCAG.AlgebraicGeometry.RelativeProjFromSections

end
