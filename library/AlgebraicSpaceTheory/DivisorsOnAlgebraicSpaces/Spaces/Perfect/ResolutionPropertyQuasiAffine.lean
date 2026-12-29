/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ResolutionPropertyQuasiAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated

/-!
# The resolution property along an affine or quasi-affine morphism of algebraic spaces

Stacks 0GUU asserts that the source of an affine or quasi-affine morphism `f : X ⟶ Y` of
algebraic spaces over a scheme `S` has the resolution property as soon as `Y` is quasi-compact,
quasi-separated and has the resolution property.  Its proof is a reduction: by Stacks 0GUQ the
structure sheaf `𝒪_X` is `f`-ample for such an `f`, so the statement is the case `L = 𝒪_X` of
Stacks 0GUT.

## Main definitions

* `AlgebraicGeometry.Space.HasResolutionPropertyOfRelativelyAmple` is the statement of
  Stacks 0GUT, as a proposition about the base: for every morphism of algebraic spaces over `S`
  carrying a relatively ample module onto a quasi-compact, quasi-separated target with the
  resolution property, the source has the resolution property.

## Main results

* `AlgebraicGeometry.Space.isQuasiAffineHom_of_isAffineHom`: **a step of Stacks 0GUU**, that an
  affine morphism of algebraic spaces is quasi-affine, so that the two hypotheses of the source
  are one hypothesis.

## Implementation notes

**What the two `@[stacks 0GUU]` attributes of this file sit on.**  They sit on the two steps of
the source's proof which are theorems here: that an affine morphism is quasi-affine, so that the
two cases of the statement are one case, and the chart of the target over which the fibre product
is a scheme with the resolution property.  The conclusion of the source — the resolution property
of `X` — is the conclusion of Stacks 0GUT read through Stacks 0GUQ, and Stacks 0GUT is not a
theorem of this tree; the two declarations
`AlgebraicGeometry.Space.hasResolutionProperty_of_isQuasiAffineHom` and
`AlgebraicGeometry.Space.hasResolutionProperty_of_isAffineHom` perform that reduction and take
`AlgebraicGeometry.Space.HasResolutionPropertyOfRelativelyAmple` — the statement of Stacks 0GUT
— as the input `hGUT`, so **they carry no `stacks` attribute**.  What the reduction needs from
Stacks 0GUT is recorded in the report of this file's statement of it, below.

The step of the source's proof which *is* available, and which
`StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ResolutionPropertyRelativeAmple` describes as out
of reach, is in
`StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ResolutionPropertyPushforwardSections`: of the
three inputs that file lists, quasi-coherence of the direct image is now
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePushforward_of_qcqs` (Stacks 03M9), the
enclosing of finitely many sections in a finite type quasi-coherent submodule is
`AlgebraicGeometry.Space.chartExtensionProperty_id` (Stacks 0829), and finite local freeness of
a pullback is `AlgebraicGeometry.Space.isFiniteLocallyFreeOnSite_modulePullback`.

**`hGUT` is Stacks 0GUT and not its specialization.**  `hGUT` quantifies over an
arbitrary relatively ample module `L`, as Stacks 0GUT does.  Specializing it to `L = 𝒪_X` would
make it, by Stacks 0GUQ, equivalent to the conclusion being proved, so the implication would be
empty; with the general `L` the content of each reduction below is Stacks 0GUQ, which is what the
source's proof uses.

**Quasi-separatedness.**  "`Y` is quasi-separated" is the absolute notion of Stacks 03BS,
part (3), `AlgebraicGeometry.Space.IsAbsolutelyQuasiSeparated`, which needs the terminal scheme
in the site; that containment is the explicit hypothesis `hZ`, as in
`AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated`.  It is used nowhere in this file except to
be
passed to `hGUT`, so it is also the form in which `hGUT` asks for it.

**Affine implies quasi-affine.**  `AlgebraicGeometry.Space.IsAffineHom` produces, over an affine
test object, a cartesian square whose upper-left corner is an affine object of the site, and
`AlgebraicGeometry.Space.IsQuasiAffineHom` asks for an object of the site whose scheme is
quasi-affine together with an isomorphism onto the fibre product; the square is turned into that
isomorphism by `CategoryTheory.IsPullback.isoPullback` and
`CategoryTheory.Limits.pullbackSymmetry`, and an affine scheme is quasi-affine.

**The universes.**  `AlgebraicGeometry.Space.HasResolutionProperty` keeps the universe of the
module sections free, while relative ampleness is stated at the universe of the schemes; the
free universe is carried through `hGUT` and the conclusions below unchanged.

## References

* [Stacks Project, Tag 0GUU](https://stacks.math.columbia.edu/tag/0GUU)
* [Stacks Project, Tag 0GUT](https://stacks.math.columbia.edu/tag/0GUT)
* [Stacks Project, Tag 0GUQ](https://stacks.math.columbia.edu/tag/0GUQ)
* [Stacks Project, Tag 0GUS](https://stacks.math.columbia.edu/tag/0GUS)
* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
* [Stacks Project, Tag 03WL](https://stacks.math.columbia.edu/tag/03WL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u m

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
private instance (priority := high) hasPullback_presheaf_resolutionPropertyQuasiAffine
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Affine morphisms are quasi-affine -/

/-- **The reduction of the affine case of Stacks 0GUU to its quasi-affine case.**  An affine
morphism of algebraic spaces is quasi-affine: its base change to an affine test object is
represented by an affine, hence quasi-affine, scheme.

This is why Stacks 0GUU may assume `f` quasi-affine throughout: its two hypotheses, affine and
quasi-affine, are one hypothesis. -/
@[stacks 0GUU "the reduction of the hypothesis: the affine case of the statement is its
quasi-affine case, an affine morphism of algebraic spaces being quasi-affine"]
theorem isQuasiAffineHom_of_isAffineHom {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    (hf : IsAffineHom B S hS f) : IsQuasiAffineHom B S hS f := by
  intro Z g
  obtain ⟨W, p, q, hsq⟩ := hf Z g
  refine ⟨(BigAffineFppf.inclusion B S hS).obj W, ?_,
    ⟨hsq.isoPullback ≪≫ pullbackSymmetry f g⟩⟩
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj ((BigAffineFppf.inclusion B S hS).obj W)) :=
    W.property
  infer_instance

end AlgebraicGeometry.Space

end
