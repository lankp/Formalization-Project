/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FinitePresentationPullbackScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback

/-!
# Pullback of a module of finite presentation along a morphism of schemes

Specialisation of the ringed-space statement
`DCAG.SheafOfModules.modulePullback_isFinitePresentation` (Stacks 01BQ) to a morphism of
schemes, in the vocabulary of `AlgebraicGeometry.Scheme.Modules`, together with the fact that
pulling back along an *isomorphism* reflects finite presentation.

## Main results

* `DCAG.Modules.isFinitePresentation_pullback`, and its instance form
  `DCAG.Modules.instIsFinitePresentationPullbackObj`: the pullback of a module of finite
  presentation along an arbitrary morphism of schemes is of finite presentation.
* `DCAG.Modules.isQuasicoherent_of_isFinitePresentation`: a module of finite presentation is
  quasi-coherent, in the form instance search can actually use at
  `AlgebraicGeometry.Scheme.Modules`.

## Implementation notes

No mathematics happens in the first result: for a morphism of schemes `f : X ⟶ Y` the
comparison between the scheme-level and the ringed-space-level pullback is definitional, exactly
as recorded in `library/SchemeTheory/PropertiesOfSchemes/QuasicoherentPullbackScheme.lean` for the
quasi-coherent analogue (Stacks 01BG), whose shape this file copies.

The reflection along an isomorphism is a two-step pullback: pulling back along `j` and then
along `CategoryTheory.inv j` is pulling back along the identity, by
`AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackId`. Phrasing it for a general isomorphism rather than
for `Scheme.topIso` keeps every instance argument behind a variable, which is why the proof needs
no transparency device.

`DCAG.Modules.isFinitePresentation_of_restrict_eq_top` takes the hypothesis `U = ⊤` rather
than `U` being literally `⊤`, so that it applies to an open such as `f ⁻¹ᵁ ⊤` which is only
*provably* the whole space; substituting the equation first is what makes
`AlgebraicGeometry.Scheme.Opens.ι` an isomorphism without a dependent rewrite under the
`IsOpenImmersion` instance argument of `AlgebraicGeometry.Scheme.Modules.restrict`.

## References

* [Stacks Project, Tag 01BQ](https://stacks.math.columbia.edu/tag/01BQ)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **Stacks 01BQ for schemes.** The pullback of a module of finite presentation along an
arbitrary morphism of schemes is of finite presentation. This is the specialisation of
`DCAG.SheafOfModules.modulePullback_isFinitePresentation` along the definitional
identification of `AlgebraicGeometry.Scheme.Modules.pullback f` with pullback on the underlying
ringed spaces. -/
theorem isFinitePresentation_pullback (M : Y.Modules) (hM : M.IsFinitePresentation) :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  @DCAG.SheafOfModules.modulePullback_isFinitePresentation
    X.toLocallyRingedSpace.toRingedSpace Y.toLocallyRingedSpace.toRingedSpace
    f.toLRSHom.toShHom M hM

/-- **Stacks 01BQ for schemes**, in instance form, so that finite presentation of a pullback is
found by instance search. -/
instance instIsFinitePresentationPullbackObj (M : Y.Modules) [h : M.IsFinitePresentation] :
    ((Scheme.Modules.pullback f).obj M).IsFinitePresentation :=
  isFinitePresentation_pullback f M h

variable {f}

/-- A module of finite presentation on a scheme is quasi-coherent.

Mathlib records this as an instance
(`Mathlib/Algebra/Category/ModuleCat/Sheaf/Quasicoherent.lean`), but instance search does **not**
find it at `AlgebraicGeometry.Scheme.Modules` on this pin: the universe of the quasi-coherent
data is a parameter of both classes and is left undetermined by the goal. Going through
`SheafOfModules.IsFinitePresentation.exists_quasicoherentData` pins it, because the `shrink`
inside `SheafOfModules.QuasicoherentData.isQuasicoherent` fixes the universe.

The same statement is proved at a *variable* sheaf of rings as the root-level
`isQuasicoherent_of_isFinitePresentation`
(`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/CoherentFinitePresentation.lean`,
tag 01BW (2));
that file is a 2700-line chapter file, so importing it into a foundation module under
`AlgebraicGeometry/Modules/` would be an import inversion. The two statements are
duplicates. -/
theorem isQuasicoherent_of_isFinitePresentation (ℱ : X.Modules) [h : ℱ.IsFinitePresentation] :
    ℱ.IsQuasicoherent := by
  obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData ℱ (self := h)
  exact σ.isQuasicoherent

end DCAG.Modules

end
