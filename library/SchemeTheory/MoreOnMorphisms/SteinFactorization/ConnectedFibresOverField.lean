/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibresOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import SchemeTheory.MorphismsOfSchemes.MoreMorphisms.SteinFactorization.UniversallyClosed
public import SchemeTheory.Varieties.GeomConnectedFibres.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative normalization of a field in a proper scheme

Let `k` be a field and let `f : X ⟶ Spec k` be a proper morphism.  This file identifies the
relative normalization `f.normalization` of `Spec k` in `X` with `Spec Γ(X, ⊤)`, compatibly with
the canonical morphisms out of `X`, and deduces that `f.toNormalization` has geometrically
connected fibres.

The identification holds because `Γ(X, ⊤)` is already integral over `k`, so the integral closure
of `k` in `Γ(X, ⊤)` — which is what the sections of the relative normalization compute — is all
of `Γ(X, ⊤)`. This is the base-affine case of
`AlgebraicGeometry.Scheme.Hom.isIso_toNormalization_app`.

## Main results

* `DCAG.SteinFactorization.isAffine_normalization_of_isAffine`: the relative normalization of
  an affine scheme in any scheme is affine.
* `DCAG.SteinFactorization.isIso_appTop_toNormalization`: for `f` proper over a field, the
  canonical map `Γ(f.normalization, ⊤) ⟶ Γ(X, ⊤)` is an isomorphism.

The last result is the base-is-a-field case of the connectedness assertion in clause (1) of
[Stacks, Tag 03H2]; it is obtained from [Stacks, Tag 0FD1] through the identification above.
Tag 03H2 itself asserts the same over an arbitrary base.

## References

* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.SteinFactorization

/-- The relative normalization of an affine scheme in any scheme is affine, because the
morphism from the relative normalization to the base is integral, hence affine. -/
public instance isAffine_normalization_of_isAffine {X S : Scheme.{u}} (g : X ⟶ S) [IsAffine S]
    [QuasiCompact g] [QuasiSeparated g] : IsAffine g.normalization :=
  isAffine_of_isAffineHom g.fromNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- For `f : X ⟶ Spec k` proper over a field, the canonical map from the sections of the
relative normalization to the sections of `X` is an isomorphism: the sections of the relative
normalization are the integral closure of `k` in `Γ(X, ⊤)`, and `Γ(X, ⊤)` is already integral
over `k`. -/
public instance isIso_appTop_toNormalization [IsProper f] :
    IsIso f.toNormalization.appTop := by
  have h := Scheme.Hom.isIso_toNormalization_app f (isAffineOpen_top (Spec (.of k)))
  change IsIso (f.toNormalization.app ⊤)
  rwa [Scheme.Hom.preimage_top] at h

end DCAG.SteinFactorization
