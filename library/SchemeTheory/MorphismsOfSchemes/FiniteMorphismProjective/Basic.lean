/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteMorphismProjective/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.ChartAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.IsIso
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stacks Tag 0B3I over an affine base: a finite morphism is H-projective

[Stacks, Tag 0B3I] says that a finite morphism `f : X ⟶ S` is projective: there is a closed
immersion `X ⟶ 𝐏(f_*𝒪_X)` over `S`. Its proof is local on the base except for one step — the
passage from the local closed immersions into `𝐏ⁿ` to a single closed immersion into the
projective bundle of `f_*𝒪_X`. **Over an affine base that step is not needed, and what the
argument gives there is stronger than the tag's conclusion**: a closed immersion into `𝐏ⁿ_S`,
which is `DCAG.HProjective.IsHProjective`, the H-projective reading of Tag 01W8. In the source
H-projectivity implies projectivity because `𝐏ⁿ_S = 𝐏(𝒪_S^{n+1})`; in this repository that
implication is blocked by a named missing comparison, recorded under "What is not done".

## The route, and where it is the source's

The source's proof of Tag 0B3I, after reducing to an affine base, reads: write `X = Spec A`,
`S = Spec R`, choose `a₁, …, aₙ ∈ A` generating `A` as an `R`-module, note that
`R[T₀, …, Tₙ] → Sym^*_R(A)` with `T₀ ↦ 1`, `Tᵢ ↦ aᵢ` is surjective, check that the image of the
morphism lands in `D₊(T₀) ≅ 𝐀ⁿ_S` and that `X → 𝐀ⁿ_S` corresponds to the surjection
`R[x₁, …, xₙ] → A`, `xᵢ ↦ aᵢ`, and finally that the resulting immersion is a closed immersion
because `X` is finite over `S`. Each step below is one of those.

* `X` is affine and `Γ(X, 𝒪_X)` is a finite `Γ(S, 𝒪_S)`-module: Mathlib's
  `AlgebraicGeometry.isAffine_of_isAffineHom` and `AlgebraicGeometry.Scheme.Hom.finite_appTop`.
* The surjection is `DCAG.FiniteMorphismProjective.awayEval_surjective` of
  `SchemeTheory.MorphismsOfSchemes.FiniteMorphismProjective.ChartAlgebra`: the degree-zero
  homogeneous localization `R[T]_{(T₀)}` is the polynomial ring on the affine coordinates `T_j / T₀`
  (`DCAG.AlgebraicGeometry.ProjPolyChart.chartEquiv`), and evaluating those at the generators
  is surjective. The source's `R[T] → Sym^*_R(A)` is not formed: the only consequence it has in
  the argument is this surjection onto the chart, which is obtained directly.
* `Spec` of the surjection is a closed immersion into the chart
  (`AlgebraicGeometry.IsClosedImmersion.spec_of_surjective`), and `AlgebraicGeometry.Proj.awayι`
  embeds the chart as the open `D₊(T₀)`, so the composite is an immersion:
  `DCAG.FiniteMorphismProjective.isImmersion_chartImmersion`. This replaces the source's
  verification that the image lands in `D₊(T₀)` — the morphism is *built* through the chart, so
  there is nothing to check.
* `Proj R[T₀, …, Tₙ]` is `𝐏ⁿ` over `Spec R`
  (`DCAG.AlgebraicGeometry.ProjBaseChange.isIso_projCompare`), and `𝐏ⁿ` over isomorphic bases
  is isomorphic (`DCAG.FiniteMorphismProjective.baseTransport`), which carries the immersion to
  one into `𝐏ⁿ_S` for the given affine `S`, compatibly with the structure morphisms.
* The immersion is a closed immersion because `f` is finite and `𝐏ⁿ_S ⟶ S` is separated:
  `DCAG.FiniteMorphismProjective.isClosedImmersion_of_isImmersion` of
  `StacksFrontier.AlgebraicGeometry.FiniteMorphismProjective.Separated`, which is the source's last
  paragraph.

## Main definitions

* `DCAG.FiniteMorphismProjective.baseTransport`: the comparison of projective spaces over
isomorphic bases.

## Main results

* `DCAG.FiniteMorphismProjective.isIso_baseTransport`: the comparison over isomorphic bases is an
isomorphism.

## Implementation notes

**The generators are indexed by the nonzero variables, not by `Fin n`.** The chart identification
of `DCAG.AlgebraicGeometry.ProjPolyChart` is stated for the subtype `{j : Fin (n + 1) // j ≠ i}`
of the variables other than the one inverted, so the generating family is reindexed along
`Fin.pred` rather than a bijection with `Fin n` being chosen; the reindexing is surjective onto
the generators, which is all the spanning hypothesis needs.

**The algebra structure on `Γ(X, 𝒪_X)` is the one attached to `f`**, by
`RingHom.toAlgebra` applied to the ring map of global sections. It is introduced inside the proof,
so no statement of this file carries it, and `DCAG.FiniteMorphismProjective.chartImmersion` is
stated for an arbitrary `R`-algebra `A` instead.

**Projective space is a pullback, so the base comparison is a lift.** `𝐏ⁿ_S` is
`AlgebraicGeometry.projectiveSpaceOver`, a fibre product of `S` and the integral model over the
terminal scheme, so an isomorphism of bases induces one of projective spaces by the universal
property, with the two triangles holding by `Limits.pullback.lift_fst` and `lift_snd`.

## Relation to Tag 0B3I over an arbitrary base

The statements here carry a hypothesis the tag does not: the base is affine, or the conclusion is
about the restriction of `f` over an affine open. Over an arbitrary base the tag is
`DCAG.FiniteMorphismProjective.isProjective_of_isFinite`, whose closed immersion into
`𝐏(f_*𝒪_X)` is `DCAG.FiniteMorphismProjective.embedding`; it is built from the same chart
argument, read directly in the charts of the projective bundle rather than in `𝐏ⁿ_S`.

## References

* [Stacks Project, Tag 0B3I](https://stacks.math.columbia.edu/tag/0B3I)
* [Stacks Project, Tag 01W8](https://stacks.math.columbia.edu/tag/01W8)
* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MvPolynomial HomogeneousLocalization
open DCAG.AlgebraicGeometry.ProjPolyChart

namespace DCAG.FiniteMorphismProjective

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Projective space is functorial in isomorphisms of the base -/

/-- The comparison of projective spaces over isomorphic bases. -/
public def baseTransport (n : ℕ) {S T : Scheme.{u}} (e : S ≅ T) :
    projectiveSpaceOver n S ⟶ projectiveSpaceOver n T :=
  pullback.lift (pullback.fst _ _ ≫ e.hom) (pullback.snd _ _) (terminal.hom_ext _ _)

@[reassoc (attr := simp)] public theorem baseTransport_fst (n : ℕ) {S T : Scheme.{u}}
    (e : S ≅ T) :
    baseTransport n e ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e.hom :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] public theorem baseTransport_snd (n : ℕ) {S T : Scheme.{u}}
    (e : S ≅ T) :
    baseTransport n e ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

public instance isIso_baseTransport (n : ℕ) {S T : Scheme.{u}} (e : S ≅ T) :
    IsIso (baseTransport n e) := by
  refine ⟨baseTransport n e.symm, ?_, ?_⟩ <;>
    refine pullback.hom_ext ?_ ?_ <;>
    simp

end DCAG.FiniteMorphismProjective

end
