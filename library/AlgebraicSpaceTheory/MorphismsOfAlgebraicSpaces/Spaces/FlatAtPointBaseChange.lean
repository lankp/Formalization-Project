/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatAtPointBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PuncturedSpectrumFirstHalf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
import SchemeTheory.Divisors.Meromorphic.RegularSections
import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PointwiseBaseChange
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts

/-!
# Base change of flatness at a point, and the supported sections it kills

Let a cartesian square of algebraic spaces over a scheme `S` of a big fppf site be given, with
`f : X₀ ⟶ Y₀`, `g : Y₁ ⟶ Y₀`, `f' : X₁ ⟶ Y₁` and `g' : X₁ ⟶ X₀`.  If `f` is flat at the image
in `|X₀|` of a point `x'` of `|X₁|`, then its base change `f'` is flat at `x'`.

That is the first half of this file.  The second half is what it was proved for: for a
morphism `f : Y ⟶ X` of algebraic spaces and a closed subspace `D ⊆ X` whose inverse images
are effective Cartier on the étale scheme charts of `X`, if `f` is flat at every point of `|Y|`
lying over `|D|` then `𝒪_Y` has no nonzero local section supported on `|f^{-1}D|`.  Applied to
the projection `X ×_A A' ⟶ A'` of a blowup `b : A' ⟶ A` of `A` in `Z` this is the vanishing of
the ideal of supported sections that **Stacks 0865, part (1)** needs, and it is what makes
`AlgebraicGeometry.Space.strictTransformSubfunctor_eq_top_of_isFlatAt` carry the source's
hypotheses and nothing else.

This is the structure-sheaf case of Stacks 05VW.  The module case, for a module quasi-coherent
on the small étale site, is proved at a geometric point in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Spaces/FlatModuleBaseChange.lean` and at a
point of the point
space in `StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleBaseChangePoint.lean`; only its reading
for a module quasi-coherent on the étale scheme charts,
`AlgebraicGeometry.Space.IsFlatAtPointStableUnderBaseChange` of
`StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleLocusBaseChange.lean`, is not proved.  No
finiteness
hypothesis enters: in particular this is *not*
`AlgebraicGeometry.Space.isFlatAt_baseChangeOverBase_iff` of
`StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FlatLocusBaseChange.lean`, which is the
equivalence of Stacks 05X3 and consumes finite presentation and flatness of the structure
morphism of the source together with finite type of that of the target.

## Main results

* `AlgebraicGeometry.Space.exists_affine_chartPair_isRegular_span_definingIdealAt`: through
  every point of every étale chart of `Y` there is an affine chart over an affine chart of `X`
  on which `D` is cut out by a nonzerodivisor, with the inverse image cut out by its pullback.

## Implementation notes

**The route is native to algebraic spaces.**  The source proves Stacks 0865 by reducing to the
case of schemes, Stacks 080F, by étale localization — Stacks 0863, parts (2) and (3).  What
replaces it is the chart-level computation of the supported
sections as an ideal-power torsion, Stacks 0859 (2) in the form
`AlgebraicGeometry.Space.mem_supportedSectionsSubmodule_iff_mem_primaryComponent`, which needs
no comparison between the modules on a chart and the modules on the space: the structure sheaf
is quasi-coherent on the site unconditionally
(`SheafOfModules.isQuasicoherentOnSite_unit`), so the torsion statement is available for it,
and killing that torsion is then commutative algebra in the local rings of one chart scheme.
Only the structure sheaf is treated here, which is part (1).  Part (2) of Stacks 0865 is about a
module `F`, and the same route needs quasi-coherence of `pr_X^*F`, which is Stacks 03GA in the
form `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite`;
that is carried out in
`library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/Spaces/FlatModuleSupportedSections.lean`.

Most imports are not `public`: the proofs need the flat-locus and regular-section theories, but
re-exporting them would put `AlgebraicGeometry.IsRegular` of
`library/SchemeTheory/PropertiesOfSchemes/Regular.lean` into the scope of the modules above
this one, where `IsRegular` means the predicate on a ring element.

The base change statement is proved here rather than alongside the equivalence of Stacks 0CIC
that first needed it, in `StacksFrontier/AlgebraicGeometry/Stacks/FlatAtAPoint.lean`: the import
closure it asks for is the étale-chart theory alone, not the whole theory of algebraic stacks,
and that module imports it from here.  The scheme-level step it rests on is
`AlgebraicGeometry.isFlatAt_of_isPullback` of
`library/SchemeTheory/MorphismsOfSchemes/FlatMorphisms/PointwiseBaseChange.lean`, the single
home of that statement, applied at the flipped orientation `hcharts.flip`.

No `@[stacks]` attribute is carried: Stacks 05VW is a statement about modules, and this is only
its structure-sheaf case.

## References

* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 04ND](https://stacks.math.columbia.edu/tag/04ND)
* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Chart data at a point -/

/-- **An affine chart over an affine chart on which the defining ideal is generated by a
nonzerodivisor, through any point of any chart of the source.**

Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S` and let `D ⊆ X` be a closed
subspace whose inverse image is an effective Cartier divisor on every étale scheme chart of
`X`, condition (3) of Stacks 083C.  Through every point of every étale chart of `Y` there is a
commuting square of affine étale scheme charts over `f` on whose chart of `X` the defining
ideal of `D` is generated by a nonzerodivisor `a`; the defining ideal of the inverse image
`f^{-1}D` on the chart of `Y` is then generated by the pullback of `a`, by Stacks 083X in the
form `AlgebraicGeometry.Space.definingIdealAt_preimage_eq_map`.

This refines the chart data of
`AlgebraicGeometry.Space.exists_openChart_isRegular_span_definingIdealAt_of_etalePullbacks`
from one space to a morphism, in the shape the vanishing argument below consumes. -/
theorem exists_affine_chartPair_isRegular_span_definingIdealAt
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (D : ClosedSubspaces B S hS X.1)
    (hD : HasEffectiveCartierEtalePullbacks B S hS X D)
    (V : SmallEtale B S hS Y.1) (z : (BigFppfOver.toScheme B S hS).obj V.1.left) :
    ∃ (T : SmallEtale B S hS Y.1) (π : T ⟶ V) (U : SmallEtale B S hS X.1)
        (p : T.1.left ⟶ U.1.left) (a : Γ((BigFppfOver.toScheme B S hS).obj U.1.left, ⊤)),
      yoneda.map p ≫ U.1.hom = T.1.hom ≫ f.hom ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj T.1.left) ∧
      IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) ∧
      IsSMulRegular Γ((BigFppfOver.toScheme B S hS).obj U.1.left, ⊤) a ∧
      definingIdealAt B S hS Y ⟨D.1.preimage f.hom,
          isClosedSubspace_preimage B S hS f.hom D.1 X.2 Y.2 D.2⟩ (op T) =
        Ideal.span {((BigFppfOver.toScheme B S hS).map p).appTop.hom a} ∧
      ∃ w : (BigFppfOver.toScheme B S hS).obj T.1.left,
        (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map π) w = z := by
  obtain ⟨U₀, g₀, hg₀S, hg₀E⟩ := X.2.exists_atlas
  obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ :=
    exists_chart_over B S hS f V ⟨CostructuredArrow.mk g₀, hg₀E⟩ hg₀S z
  obtain ⟨U', m, a, hU'aff, hreg, hgen, y', hy'⟩ :=
    exists_openChart_isRegular_span_definingIdealAt_of_etalePullbacks B S hS X D hD
      ⟨CostructuredArrow.mk g₀, hg₀E⟩ ((BigFppfOver.toScheme B S hS).map q₁ z₁)
  obtain ⟨T₂, π₂, p₂, hp₂, -, w₂, hw₂, -⟩ :=
    exists_chart_pullback B S hS f V₁ q₁ hq₁ m z₁ y' hy'.symm
  obtain ⟨T₃, π₃, hT₃aff, w₃, hw₃⟩ := exists_affine_chart_at B S hS Y.1 T₂ w₂
  have hp₃ : yoneda.map ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂) ≫ U'.1.hom =
      T₃.1.hom ≫ f.hom := by
    rw [Functor.map_comp, Category.assoc, hp₂, ← Category.assoc]
    exact congrArg (fun φ => φ ≫ f.hom) (CostructuredArrow.w (π₃.hom))
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj U'.1.left) := hU'aff
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj T₃.1.left) := hT₃aff
  refine ⟨T₃, π₃ ≫ π₂ ≫ π₁, U', (SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂, a, hp₃,
    hT₃aff, hU'aff, hreg.left.isSMulRegular, ?_, w₃, ?_⟩
  · rw [definingIdealAt_preimage_eq_map B S hS f D U' T₃
      ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂) hp₃, hgen]
    refine (Ideal.map_span ((BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS Y.1).map π₃ ≫ p₂)).appTop.hom {a}).trans ?_
    congr 1
    exact Set.image_singleton
  · rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply,
      Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw₃, hw₂, hz₁]

end AlgebraicGeometry.Space

end
