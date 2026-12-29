/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfae
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Affine.QuasiAffineStability
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom

/-!
# The affine hull of a quasi-affine scheme over an affine base, and flat base change

Let `S` be an affine scheme and let `f : X ⟶ S` be a quasi-affine morphism. Then `X` is a
quasi-affine scheme, the relative spectrum of `f_*𝒪_X` is the affine scheme `Spec Γ(X, ⊤)`, and
the canonical morphism `X ⟶ Spec Γ(X, ⊤)` is a quasi-compact open immersion over `S`. This file
records that description, and proves that the whole picture is stable under flat base change:
for an affine scheme `T` and a flat morphism `T ⟶ S`, the affine hull of `X ×_S T` is
`Spec Γ(X, ⊤) ×_S T`, and `X ×_S T ⟶ Spec Γ(X ×_S T, ⊤)` is the base change of
`X ⟶ Spec Γ(X, ⊤)`.

The second statement is the input which the proof of Stacks 0247 — effective descent for
quasi-affine morphisms along an fppf covering — takes from Stacks 02KH, flat base change for the
higher direct images, at `i = 0`. Over an affine base the sections of the pushforward are the
global sections, so no derived functor is involved, and the comparison map is Mathlib's
`AlgebraicGeometry.pushoutSection`, which
`AlgebraicGeometry.isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` proves to be an
isomorphism for a quasi-compact quasi-separated source. A quasi-affine scheme is quasi-compact
and separated, so that hypothesis is met.

Stacks 0247 reduces by Stacks 02W3 to one faithfully flat morphism `Spec(A) ⟶ Spec(R)` of affine
schemes and a descent datum `(V, φ)` on a quasi-affine `V ⟶ Spec(A)`. The statements of this
file are then applied with `Spec(A)` as the affine base, `Spec(A) ×_{Spec(R)} Spec(A)` as the
affine scheme over it, and each of the two projections as the flat morphism — both are base
changes of `Spec(A) ⟶ Spec(R)`. The two base changes of `V` along those projections are the two
sides of `φ`, so the flat base change of the affine hull, applied twice, turns `φ` into a gluing
isomorphism of the affine scheme `Spec Γ(V, ⊤)`, under which the quasi-compact open immersion
`V ⟶ Spec Γ(V, ⊤)` is a morphism of descent data.

## Main definitions

* `AlgebraicGeometry.specΓToBase` is the structure morphism `Spec Γ(X, ⊤) ⟶ S` of the affine
  hull of `X` over an affine base `S`, through which a morphism `f : X ⟶ S` factors.

## Main results

* `AlgebraicGeometry.isPushout_appTop_of_flat`: **Stacks 02KH at `i = 0` over an affine base.**
  In a Cartesian square whose base and whose right-hand column are affine, with the right-hand
  column flat, and whose left-hand column has quasi-compact quasi-separated source, the induced
  square of global sections is a pushout of rings. Concretely
  `Γ(X ×_S T, ⊤) = Γ(X, ⊤) ⊗_{Γ(S, ⊤)} Γ(T, ⊤)`.
* `AlgebraicGeometry.isQuasiAffineHom_iff_toSpecΓ`: **Stacks 01SM, part (4), over an affine
  base.** A morphism to an affine scheme is quasi-affine exactly when the canonical morphism
  from its source to the spectrum of its global sections is a quasi-compact open immersion.

## Implementation notes

`AlgebraicGeometry.isPushout_appTop_of_flat` is Mathlib's comparison map read at
`U_S = U_T = U_X = ⊤`. Mathlib states it for the sections over arbitrary opens, with the open of
the fibre product given as `pr₁ ⁻¹ U_X ⊓ pr₂ ⁻¹ U_T`; at `⊤` that open is `⊤`, and the four
`appLE ⊤ ⊤` are the four `appTop` by `DCAG.AffineAlgebraEquivalence.appLE_top_top`.

`AlgebraicGeometry.isPullback_toSpecΓ_of_flat` is deduced from it by one application of
`CategoryTheory.IsPullback.of_right`: the square to be proved Cartesian, pasted on the right
with the Cartesian square of affine hulls, is the given Cartesian square, because the canonical
morphism to the affine hull is a morphism over the base. The right-hand square is the image
under `Spec` of the pushout of global sections, with its two affine corners transported along
`AlgebraicGeometry.Scheme.isoSpec`.

Nothing here needs the base change to be *faithfully* flat: surjectivity of `T ⟶ S` enters the
proof of Stacks 0247 only after this step, when the descended open is cut out.

## References

* [Stacks Project, Tag 01SM](https://stacks.math.columbia.edu/tag/01SM)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### Stacks 01SM, part (4), over an affine base -/

/-- **Stacks Project, Tag 01SM, part (4), over an affine base.** A morphism to an affine scheme
is quasi-affine if and only if the canonical morphism from its source to the spectrum of its
global sections — the relative spectrum of the pushforward of the structure sheaf — is a
quasi-compact open immersion. -/
@[stacks 01SM "(4) over an affine base", ega "II 5.1.6" "(a)<=>(b), affine base", ega "II 5.1.8"]
theorem isQuasiAffineHom_iff_toSpecΓ [IsAffine S] (f : X ⟶ S) :
    IsQuasiAffineHom f ↔ IsOpenImmersion X.toSpecΓ ∧ QuasiCompact X.toSpecΓ := by
  rw [isQuasiAffineHom_iff_isQuasiAffine f]
  refine ⟨fun hX ↦ have := hX; ⟨inferInstance, inferInstance⟩, fun ⟨hi, hc⟩ ↦ ?_⟩
  have := hc
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace X.toSpecΓ
  have : IsImmersion X.toSpecΓ := have := hi; inferInstance
  constructor

/-! ### Flat base change -/

/-- **Stacks Project, Tag 02KH at `i = 0`, over an affine base.** Let
```
  Y ---p--→ X
  |         |
  q         π
  ↓         ↓
  T ---g--→ S
```
be a Cartesian square of schemes with `S` and `T` affine, `g` flat, and `X` quasi-compact and
quasi-separated. Then the induced square of global sections is a pushout of rings, that is,
`Γ(Y, ⊤) = Γ(X, ⊤) ⊗_{Γ(S, ⊤)} Γ(T, ⊤)`.

This is flat base change for the pushforward of the structure sheaf in degree zero: over an
affine base the sections of `π_*𝒪_X` are the global sections of `X`, and the comparison map is
Mathlib's `AlgebraicGeometry.pushoutSection` read at the total opens. -/
@[ega "III 1.4.15" "q=0, F=O_X, affine base",
  sga "3 XV 4.7" "special case",
  sga "7 VII 1.3.8" "special case"]
theorem isPushout_appTop_of_flat {Y T : Scheme.{u}} {π : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X}
    {q : Y ⟶ T} (H : IsPullback p q π g) [IsAffine S] [IsAffine T] [Flat g]
    [CompactSpace X] [QuasiSeparatedSpace X] :
    IsPushout π.appTop g.appTop p.appTop q.appTop := by
  have h₁ : (⊤ : T.Opens) ≤ g ⁻¹ᵁ (⊤ : S.Opens) := le_top
  have h₂ : (⊤ : X.Opens) ≤ π ⁻¹ᵁ (⊤ : S.Opens) := le_top
  have h₃ : (⊤ : Y.Opens) = p ⁻¹ᵁ (⊤ : X.Opens) ⊓ q ⁻¹ᵁ (⊤ : T.Opens) := by simp
  have hiso := isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H h₁ h₂ h₃
    (isAffineOpen_top S) (isAffineOpen_top T) isCompact_univ isQuasiSeparated_univ
  have h := (isIso_pushoutSection_iff H h₁ h₂ h₃).1 hiso
  rwa [DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top,
    DCAG.AffineAlgebraEquivalence.appLE_top_top] at h

/-! ### The two base changes carrying a descent datum

A descent datum for `V/X/S` relative to `f : X ⟶ S` is an isomorphism
`V ×_S X ≅ X ×_S V` over `X ×_S X` — in the shape of
`AlgebraicGeometry.DescentDatum.transitionPullbackIso`, an isomorphism
`pullback (π ≫ f) f ≅ pullback f (π ≫ f)` for `π : V ⟶ X` the structure morphism. The two sides
are the base changes of `π` along the two projections of `X ×_S X`, both of which are base
changes of `f` and so flat as soon as `f` is. The two statements below read the flat base change
of the affine hull at those two projections, which is what turns such an isomorphism into an
isomorphism of the two base changes of `Spec Γ(V, ⊤)`. -/

end AlgebraicGeometry

end
