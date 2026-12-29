/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LimitMorphismAt/Dominant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Scheme-theoretic images: density and rigidity

Two facts about Mathlib's scheme-theoretic image `AlgebraicGeometry.Scheme.Hom.image` that
Mathlib itself does not record, and that any statement about inverse systems of
scheme-theoretic images needs.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_toImage`: for a quasi-compact `f`,
  the canonical morphism `X ⟶ f.image` is scheme-theoretically dominant, that is, has trivial
  kernel ideal sheaf. Mathlib has the topological statement
  (`AlgebraicGeometry.Scheme.instIsDominantToImageOfQuasiCompact`) and the class
  `AlgebraicGeometry.IsSchemeTheoreticallyDominant`, but not this instance; it is the
  scheme-theoretic form of Stacks 01R8 part (4). The resulting equation
  `AlgebraicGeometry.Scheme.Hom.ker_toImage` is in
  `library/SchemeTheory/LimitsOfSchemes/FiniteTypeSystem.lean`.

## Route

Density is the sheaf-theoretic statement that `𝒪(U)/ker → 𝒪(f⁻¹U)` is injective, which Mathlib
already has as `AlgebraicGeometry.Scheme.Hom.toImage_app_injective`; what is added here is that
the affine opens `f.imageι ⁻¹ᵁ U` for `U` affine in the target cover the image, so the local
statement glues to `ker = ⊥`.

Rigidity is the equalizer argument. For `u v : Z ⟶ W` agreeing over `g : W ⟶ T` the morphism
`CategoryTheory.Limits.pullback.lift u v : Z ⟶ Limits.pullback g g` meets the diagonal of `g`
in a subscheme of `Z` which is closed exactly because `g` is separated; a scheme-theoretically
dominant morphism factoring through a closed subscheme forces that subscheme to be the whole of
`Z`, by `AlgebraicGeometry.IsClosedImmersion.isIso_iff_ker_eq_bot`.

The auxiliary equations `AlgebraicGeometry.Scheme.Hom.ker_imageι` and
`AlgebraicGeometry.Scheme.Hom.ker_imageι_comp` record that the closed embedding of the image has
the same kernel ideal as the morphism itself, and that postcomposing it does not change that
kernel; they need neither quasi-compactness nor density.

## Universe situation

Everything is at a single scheme universe `u`, as in Mathlib's scheme-theoretic image API.

## Transparency gotchas

`AlgebraicGeometry.Scheme.Hom.image` is an `abbrev` for `f.ker.subscheme` and
`AlgebraicGeometry.Scheme.Hom.imageι` an `abbrev` for `f.ker.subschemeι`, so rewriting with
`AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι` against `f.imageι.ker` relies on that
reducibility; `ker_imageι` below names the resulting equation so that no later proof depends on
it firing.

Binding the pullback vertex and its first projection with `set` in the rigidity proof makes the
instance search for `IsClosedImmersion` run into a deterministic `whnf` timeout, since the
local definitions are unfolded repeatedly; the proof below therefore writes the projections out.

## References

* [Stacks Project, Tag 01R8](https://stacks.math.columbia.edu/tag/01R8), part (4).

## Not done here

The remaining parts of Stacks 01R8 are not proved: parts (1) and (2) are Mathlib's definition
of `AlgebraicGeometry.Scheme.Hom.image`, and part (3), compatibility of the scheme-theoretic
image with restriction to an open of the target, is not established.

Stacks 01R9, the functoriality `AlgebraicGeometry.Scheme.Hom.imageMap` of the scheme-theoretic
image, is in `library/SchemeTheory/MorphismsOfSchemes/SchemeTheoreticImage/Basic.lean`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {X Y Z W T : Scheme.{u}}

/-- The kernel of the closed embedding of the scheme-theoretic image is the kernel of `f`. -/
lemma Scheme.Hom.ker_imageι (f : X ⟶ Y) : f.imageι.ker = f.ker :=
  Scheme.IdealSheafData.ker_subschemeι _

/-- The affine opens of the scheme-theoretic image of `f` obtained by restricting an affine
open of the target along the closed embedding `AlgebraicGeometry.Scheme.Hom.imageι`. -/
noncomputable def Scheme.Hom.imageAffineOpens (f : X ⟶ Y) (U : Y.affineOpens) :
    f.image.affineOpens :=
  ⟨f.imageι ⁻¹ᵁ U.1, U.2.preimage f.imageι⟩

/-- The opens `Scheme.Hom.imageAffineOpens f U`, for `U` ranging over the affine opens of the
target, cover the scheme-theoretic image of `f`. -/
lemma Scheme.Hom.iSup_imageAffineOpens (f : X ⟶ Y) :
    ⨆ U : Y.affineOpens, (f.imageAffineOpens U).1 = ⊤ :=
  f.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top Y)

/-- The canonical morphism from the source to the scheme-theoretic image has trivial kernel:
the image is the smallest closed subscheme of the target through which `f` factors, so no
proper closed subscheme of it absorbs `f`. -/
instance Scheme.Hom.isSchemeTheoreticallyDominant_toImage (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage := by
  rw [isSchemeTheoreticallyDominant_iff]
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top f.imageAffineOpens
    f.iSup_imageAffineOpens fun U ↦ ?_
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact f.toImage_app_injective U

end AlgebraicGeometry
