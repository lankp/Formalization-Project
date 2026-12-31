/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/SteinFactorization/ConnectedFibresOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.MoreOnMorphisms.SteinFactorization.Proper
public import SchemeTheory.MorphismsOfSchemes.Normalization.UniversallyClosed
public import SchemeTheory.Varieties.GeomConnectedFibres.Basic

/-!
# The normalization of a field in a proper scheme

## Main results

* `DCAG.SteinFactorization.isAffine_normalization_of_isAffine`: the normalization of an affine
  scheme in a scheme is affine.
* `DCAG.SteinFactorization.isIso_appTop_toNormalization`: the normalization of a field in a proper
  scheme `X` has the global sections `Γ(X, ⊤)`.

## References

* [Stacks Project, Tag 03H2](https://stacks.math.columbia.edu/tag/03H2)
* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 035H](https://stacks.math.columbia.edu/tag/035H)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.SteinFactorization

/-- The normalization of an affine scheme in a scheme is affine. -/
public instance isAffine_normalization_of_isAffine {X S : Scheme.{u}} (g : X ⟶ S) [IsAffine S]
    [QuasiCompact g] [QuasiSeparated g] : IsAffine g.normalization :=
  isAffine_of_isAffineHom g.fromNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- For `X` proper over a field, the global sections of the normalization of the field in `X` are
those of `X`. -/
public instance isIso_appTop_toNormalization [IsProper f] :
    IsIso f.toNormalization.appTop := by
  have h := Scheme.Hom.isIso_toNormalization_app f (isAffineOpen_top (Spec (.of k)))
  change IsIso (f.toNormalization.app ⊤)
  rwa [Scheme.Hom.preimage_top] at h

end DCAG.SteinFactorization
