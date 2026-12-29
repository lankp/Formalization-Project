/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HProjective/AffineBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.MorphismsOfSchemes.VeryAmplePowersUniformDegree.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjective

/-!
# Stacks Tag 087S part (2) over an affine base, from Stacks Tag 01VS alone

`library/SchemeTheory/MorphismsOfSchemes/HProjective/QuasiProjective.lean` proves part (2) of Stacks
Tag
087S from the hypothesis `DCAG.HProjective.ProjectiveCompactification`. That hypothesis is
**equivalent to the conclusion it is used to prove**:
`DCAG.QuasiProjectiveCompactification.projectiveCompactification_iff` derives it back from part
(2) using half 2 of Tag 07RM's own proof. So that reduction advances nothing, and part (2) needs a
hypothesis that is genuinely upstream of it.

This file supplies one over an **affine** base. The single input is Stacks Tag 01VS, in the form
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`, whose own remaining obligation is
Stacks Tag 01NE — the morphism to projective space attached to a generating family of global
sections — which is absent from this repository and from Mathlib. Tag 01VS is not equivalent to
part (2): it is a statement about *absolutely* ample modules, and nothing in either direction
connects the two.

## The route, and where the ample sheaf on the base goes

Over an affine base the ample invertible sheaf on `S` carries no information — `𝒪_S` is
ample on an affine scheme — and it is **relative** ampleness that does the work. The point is
that over an affine base relative ampleness *is* absolute ampleness:
`DCAG.RelativeAmple.IsRelativelyAmple` asserts ampleness of `L` restricted to `f⁻¹(V)` for every
affine open `V ⊆ S`, and when `S` is affine `V = ⊤` is admissible and `f⁻¹(⊤) = ⊤` on the nose. So
the ampleness hypothesis of Tag 01VS is available for `f` itself, with no covering and no glueing
step — and glueing, Stacks Tag 01VR, is exactly what the general base costs. Tag 01VR cannot even
be stated here; see
`library/SchemeTheory/MorphismsOfSchemes/VeryAmplePowersUniformDegree/Basic.lean`.

What remains is to get from ampleness on the open subscheme `⊤` to ampleness on `X`, which is
`DCAG.HProjective.isAmple_of_isAmple_restrictTop` below.

## The ⊤-restriction transport

`library/SchemeTheory/PropertiesOfSchemes/AmpleGlobalGeneration/Basic.lean` notes that transporting
a
statement across `F.restrict (⊤ : X.Opens).ι ≅ F` is not done there. For ampleness it is done
here, and it needs no new mathematics — only the observation that `(⊤ : X.Opens).ι` is
`AlgebraicGeometry.Scheme.topIso`, an **isomorphism**, so that the transport runs in the direction
the repository's pullback theorem already goes:

* `DCAG.SectionExtension.isAmple_pullbackModule` carries ampleness *forward* along a
  quasi-compact immersion. Applied to `X.topIso.inv : X ⟶ ↑⊤` — an isomorphism, hence both — it
  carries ampleness on `↑⊤` back to `X`, at the module `X.topIso.inv^* (⊤.ι^* L)`.
* `DCAG.HProjective.topPullbackIso` identifies that module with `L`, by Mathlib's
  `AlgebraicGeometry.Scheme.Modules.pullbackComp` and `pullbackId` together with
  `X.topIso.inv ≫ ⊤.ι = 𝟙 X`.
* `DCAG.RelativeVeryAmple.isAmple_congr` moves ampleness across that isomorphism.

## Main definitions

* `DCAG.HProjective.topPullbackIso`: `X.topIso.inv^* (⊤.ι^* L) ≅ L`.

## Main results

* `DCAG.HProjective.isAmple_of_isAmple_restrictTop`: **the ⊤-restriction transport of
  ampleness.** If the restriction of `L` to the open subscheme `⊤` is ample, then `L` is ample.

## Implementation notes

**No Stacks tag attribute is attached anywhere in this file, and in particular not Stacks Tag
087S.** The tag states part (2) for an arbitrary base carrying an ample invertible sheaf, and
`DCAG.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine` carries two hypotheses
the tag lacks: affineness of the base, and
`DCAG.VeryAmplePowersUniformDegree.ImmersionTwistGapUniform`.

**The two spellings of the module pullback are the same functor.** These files write the pullback
both as `AlgebraicGeometry.Scheme.Modules.pullback f` (in the ampleness-to-projective-space files)
and as `RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom` (in the relative-ampleness
files). In fact `Scheme.Modules.pullback f = modulePullback f.toLRSHom.toShHom`
holds by `rfl`, so Mathlib's functoriality isomorphisms for the first apply verbatim to the
second, and `DCAG.AmpleLocallyClosed.pullbackModule` — which is the second — needs no bridge.

**`f ⁻¹ᵁ ⊤ = ⊤` holds by `rfl`**, so no transport across an equality of open subschemes appears
in `DCAG.HProjective.isAmple_of_isRelativelyAmple_of_isAffine`; the term supplied by relative
ampleness at `V = ⊤` already has the type the transport consumes.

## References

* [Stacks Project, Tag 087S](https://stacks.math.columbia.edu/tag/087S)
* [Stacks Project, Tag 01VH](https://stacks.math.columbia.edu/tag/01VH)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.HProjective

/-! ### The ⊤-restriction transport of ampleness -/

/-- **`X.topIso.inv^* (⊤.ι^* L) ≅ L`.** The open immersion of `⊤ : X.Opens` is
`AlgebraicGeometry.Scheme.topIso`, an isomorphism, and `X.topIso.inv ≫ ⊤.ι = 𝟙 X`; so the
composite pullback is the pullback along the identity, which is the identity functor. The two
isomorphisms used are Mathlib's `AlgebraicGeometry.Scheme.Modules.pullbackComp` and
`AlgebraicGeometry.Scheme.Modules.pullbackId`. -/
def topPullbackIso (X : Scheme.{u}) (L : X.Modules) :
    DCAG.AmpleLocallyClosed.pullbackModule X.topIso.inv
      (DCAG.AmpleLocallyClosed.pullbackModule (⊤ : X.Opens).ι L) ≅ L := by
  refine (Scheme.Modules.pullbackComp X.topIso.inv (⊤ : X.Opens).ι).app L ≪≫ ?_
  refine eqToIso ?_ ≪≫ (Scheme.Modules.pullbackId X).app L
  rw [show X.topIso.inv ≫ (⊤ : X.Opens).ι = 𝟙 X from X.topIso.inv_hom_id]

/-- **The ⊤-restriction transport of ampleness.** If the restriction of `L` to the open subscheme
`⊤ : X.Opens` is ample, then `L` is ample on `X`.

`DCAG.SectionExtension.isAmple_pullbackModule` carries ampleness forward along a quasi-compact
immersion; `X.topIso.inv` is an isomorphism, so it is one, and the resulting module is identified
with `L` by `DCAG.HProjective.topPullbackIso`. -/
theorem isAmple_of_isAmple_restrictTop {X : Scheme.{u}} (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L]
    (h : DCAG.Ample.IsAmple (⊤ : X.Opens).toScheme
      (DCAG.AmpleLocallyClosed.pullbackModule (⊤ : X.Opens).ι L)) :
    DCAG.Ample.IsAmple X L :=
  (DCAG.RelativeVeryAmple.isAmple_congr _ _ (topPullbackIso X L)).mp
    (DCAG.SectionExtension.isAmple_pullbackModule X.topIso.inv _ h
      (Or.inl ⟨inferInstance, inferInstance⟩))

end DCAG.HProjective

end
