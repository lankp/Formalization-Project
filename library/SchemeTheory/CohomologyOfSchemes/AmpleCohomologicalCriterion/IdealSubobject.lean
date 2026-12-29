/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleCohomologicalCriterion/IdealSubobject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Quasi-coherent ideal sheaves as subobjects of `𝒪_X`

The cohomological criterion for ampleness, [Stacks, Tag 0B5P], hypothesises a vanishing
`H¹(X, I ⊗ L^{⊗ n}) = 0` for **every quasi-coherent sheaf of ideals** `I ⊆ 𝒪_X`, and its proof
consumes that hypothesis at the two ideal sheaves cutting out the reduced closed subschemes on
`Z = X ∖ U` and on `Z' = Z ∪ {x}` ([Stacks, Tag 01J3]). To consume it at all one needs those two
ideal sheaves *as subobjects of the unit of `X.Modules`*, which is the spelling the hypothesis is
quantified over, and that spelling did not exist: Mathlib's
`AlgebraicGeometry.Scheme.IdealSheafData` is a family of ideals indexed by the affine opens and
carries no module structure — its own implementation notes say so — while the repository's
module-level ideal sheaf
`DCAG.ClosedImmersion.idealSheaf` is a bare `SheafOfModules` with a monomorphism into the unit.

This file supplies the bridge. For a morphism of schemes `i : W ⟶ X` the kernel of
`𝒪_X ⟶ i_* 𝒪_W` is a subobject of `𝒪_X`, quasi-coherent as soon as `i` is quasi-compact by
[Stacks, Tag 01R8] part (1); applying this to `i = I.subschemeι` turns every
`I : X.IdealSheafData` into a quasi-coherent subobject of `𝒪_X`, and applying *that* to the
vanishing ideal sheaf of a closed set gives the two inputs the proof of Tag 0B5P needs, in the
right inclusion order.

## Main definitions

* `DCAG.AmpleCohomologicalCriterion.kerSubobject i`: the kernel of `𝒪_X ⟶ i_* 𝒪_W`, as a
  subobject of `𝒪_X`.
* `DCAG.AmpleCohomologicalCriterion.idealSubobject I`: the ideal sheaf of `I : X.IdealSheafData`,
  as a subobject of `𝒪_X`. This is `kerSubobject` of the closed immersion of the subscheme `I` cuts
  out.
* `DCAG.AmpleCohomologicalCriterion.closedIdealSubobject Z`: the ideal sheaf of the reduced
  closed subscheme supported on a closed set `Z`, as a subobject of `𝒪_X`.

## Implementation notes

`DCAG.AmpleCohomologicalCriterion.unitToPushforwardObjUnit_comp` repeats a `private` lemma of
`library/SchemeTheory/MorphismsOfSchemes/Closure/ImageQuasicoherent.lean`, which is not visible
here; both are `ext U; rfl`. It is a deduplication target if that one is ever made public.

Two rewrites in `DCAG.AmpleCohomologicalCriterion.kerSubobject_le_comp` would fail.
`Scheme.Modules` is a non-reducible abbreviation for `SheafOfModules X.ringCatSheaf`, so the goal
there is not type-correct at `implicit` transparency and neither `Category.assoc` nor `zero_comp`
can be used as a rewrite — the reassociation is supplied as the term `(Category.assoc _ _ _).symm`
and the final step as the term `zero_comp`, both of which elaborate at default transparency. Only
`kernel.condition`, whose pattern is a bare composition of two named morphisms, rewrites
normally.

Monotonicity is transported along an equality of *morphisms of schemes*,
`AlgebraicGeometry.Scheme.IdealSheafData.inclusion_subschemeι`, rather than of modules. That is
why `kerSubobject` is stated for an arbitrary morphism into `X` instead of only for
`I.subschemeι`: both sides of that equality are morphisms out of `J.subscheme`, so `congrArg`
applies to the function `kerSubobject` directly and no dependent rewrite arises.

## References

* [Stacks Project, Tag 0B5P](https://stacks.math.columbia.edu/tag/0B5P)
* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.AmpleCohomologicalCriterion

variable {X : Scheme.{u}}

/-- The canonical map `𝒪_X ⟶ (f ≫ g)_* 𝒪_W` factors through `𝒪_X ⟶ g_* 𝒪_V`. -/
theorem unitToPushforwardObjUnit_comp {W V Y : Scheme.{u}} (f : W ⟶ V) (g : V ⟶ Y) :
    SheafOfModules.unitToPushforwardObjUnit (f ≫ g).toRingCatSheafHom =
      SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward g).map
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          (SheafOfModules.unit W.ringCatSheaf) := by
  ext U
  rfl

end DCAG.AmpleCohomologicalCriterion

end
