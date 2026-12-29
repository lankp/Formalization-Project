/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ProjectiveSpaceTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Assembled
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne

/-!
# The hyperplane sheaf across the comparison of `ℙⁿ_X` with the projective bundle

`library/SchemeTheory/ConstructionsOfSchemes/SheafSymmetricAlgebra/ProjectiveSpaceMorphism.lean`
builds the
isomorphism of [Stacks, Tag 01OE] — projective `n`-space `ℙⁿ_X` over an arbitrary base scheme is
the projective bundle `𝐏(𝒪_X^{n+1}) = Proj_X(Sym(𝒪_X^{n+1}))`, over `X`. That file mentions no
twist. This one carries the hyperplane sheaf across the isomorphism as far as it goes.

The two `𝒪(1)`'s are built along different routes:

* `DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n X` is **defined** as the
  inverse image along `AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n X` of the
  twisting sheaf `𝒪(1)` of the integral model `ℙⁿ_ℤ`;
* `DCAG.VeryAmpleTwist.twistOne E` is the **glueing** of the degree-one twists of the affine
  charts of `Proj_X(Sym(E))` along [Stacks, Tag 01NO]'s comparisons.

What is unconditional here is the transport: the inverse image of the first along the Tag 01OE
isomorphism is the inverse image of the *integral* `𝒪(1)` along the descent
`DCAG.SymGraded.projectiveBundleToIntegralModel` of the chart comparisons. That is one
`AlgebraicGeometry.Scheme.Modules.pullbackComp` followed by one
`AlgebraicGeometry.Scheme.Modules.pullbackCongr`, exactly as in
`DCAG.ProjectiveCohomology.pullbackProjModelIsoHomProjectiveTwistingSheafIso` for the other
pair of models, and nothing in it is special to the degree `1`.

What remains — the comparison of that inverse image with the glued twist — is carried as the
named hypothesis `DCAG.SymGraded.HasFreeBundleTwistOne`, and the two readings of the module
half of Tag 01OE are proved equivalent to it. **Over an affine base that hypothesis is exactly
its chartwise form**, because the relative homogeneous spectrum over an affine base is its own
chart over `⊤`: there is nothing to glue. The chartwise form is then a theorem, in
`StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ChartTwistOne.lean`, which also discharges
`HasFreeBundleTwistOne` over an affine base.

## Main results

* `DCAG.SymGraded.projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse`: the
  Tag 01OE isomorphism carries the projection of `ℙⁿ_X` to the integral model to
  `DCAG.SymGraded.projectiveBundleToIntegralModel`.

## Implementation notes

**The projective bundle has two spellings and they agree by `rfl`.**
`DCAG.SymGraded.freeProjectiveBundle n` is the relative `Proj` of
`DCAG.SymGraded.freeSymGradedAlgebra (coordIndex n)`, while
`DCAG.VeryAmpleTwist.twistOne` is indexed by the relative `Proj` of
`DCAG.RelativeVeryAmpleTwist.symAlgebra E`. Both are
`DCAG.SymGraded.schemeSheafGradedAlgebra (freeModule (coordIndex n)) _` with a proof of the
`Prop` `DCAG.SymGraded.IsQuasicoherentPieces`, so they are definitionally equal and
`DCAG.SymGraded.freeProjectiveBundle_eq` records it.

**`HasFreeBundleTwistOne` is a hypothesis in this file, but it is no longer undischarged: both
it and `HasChartTwistOne` are proved in
`StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ChartTwistOne.lean`**
(`DCAG.SymGraded.hasChartTwistOne` at every scheme and every `n`,
`DCAG.SymGraded.hasFreeBundleTwistOne` over an affine base). It is the module half of
Tag 01OE. Restricted along the chart of an affine open `U` of `X` the glued twist is the absolute
twist `𝒪(1)` of `Proj Γ(U, Sym(𝒪_X^{n+1}))`
(`DCAG.VeryAmpleTwist.twistOneChartIso`), and that graded ring is the polynomial ring
`Γ(X, U)[T₀, …, Tₙ]`; the inverse image of the integral `𝒪(1)` restricts on the same chart to the
inverse image along the coefficient change `ULift ℤ → Γ(X, U)`
(`DCAG.SymGraded.chart_comp_projectiveBundleToIntegralModel`). The proof does not route through
`DCAG.ProjectiveCohomology.HasPolyTwistTransport`, which would need the transport of that
statement along the identification of `Γ(U, Sym(𝒪_X^{n+1}))` with the polynomial ring: it inverts
[Stacks, Tag 01MY]'s comparison map at the homogeneous coordinates directly, factoring them
through `DCAG.SymGraded.chartGradedHom`, which **is** that identification and is a graded
isomorphism. Beyond the chartwise statement the hypothesis would need the chart isomorphisms to
be compatible with Tag 01NO's transitions, which is the gluing that
`DCAG.AlgebraicGeometry.ChartCocycleRigidity` performs for the twists themselves and not for a
comparison with an inverse image; that is why only the affine base is discharged.

**Over an affine base only the chartwise statement is owed.** `⊤` is then one of the affine
opens and its chart is an isomorphism
(`DCAG.AlgebraicGeometry.RelativeProjAffineBase.isIso_chart_top`), so
`DCAG.SymGraded.hasFreeBundleTwistOne_of_hasChartTwistOne` discharges
`HasFreeBundleTwistOne` from `HasChartTwistOne` with no compatibility condition at all. Since
[Stacks, Tag 01VT] hypothesises an affine base, that is the form its conditions (3) and (4)
actually need.

**No `stacks` attribute is attached.** The two assertions of Tag 01OE that are theorems already
carry it, on `DCAG.SymGraded.projectiveBundleIsoProjectiveSpace` and
`DCAG.SymGraded.projectiveBundleIsoProjectiveSpace_hom_comp_fst`; the module half is a
hypothesis here, so it has no covering set, and the unconditional result below is a comparison of
two inverse images rather than an assertion of the tag.

## References

* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01N2](https://stacks.math.columbia.edu/tag/01N2)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.SymGraded

variable {X : Scheme.{u}} (n : ℕ)

/-! ### Transporting the hyperplane sheaf along the Tag 01OE isomorphism -/

/-- **The Tag 01OE isomorphism carries the projection of `ℙⁿ_X` to the integral model to the
descent of the chart comparisons.** This is
`DCAG.SymGraded.projectiveBundleToProjectiveSpace_snd` read through
`DCAG.SymGraded.projectiveBundleIsoProjectiveSpace`, whose underlying morphism is the
comparison itself. -/
theorem projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse :
    (projectiveBundleIsoProjectiveSpace (X := X) n).hom ≫
        AlgebraicGeometry.projectiveSpaceOver.toIntegralAtUniverse n X =
      projectiveBundleToIntegralModel n :=
  projectiveBundleToProjectiveSpace_snd n

end DCAG.SymGraded

end
