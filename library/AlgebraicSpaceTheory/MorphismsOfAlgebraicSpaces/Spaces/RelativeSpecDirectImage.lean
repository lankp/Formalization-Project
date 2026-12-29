/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeSpecDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.QuasicoherentStructureSheaf
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.NoetherianApproximation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAlgebraAntiEquivalence

/-!
# The canonical factorization through the relative spectrum of the direct image

Let `f : Y ⟶ X` be a quasi-compact, quasi-separated morphism of algebraic spaces. This file
constructs the canonical factorization

`Y ⟶ \underline{Spec}_X(f_* 𝒪_Y) ⟶ X`.

The construction takes as hypotheses an anti-equivalence `E` between algebraic spaces affine over
a base and quasi-coherent algebras on it, its base-change compatibility `C`, the quasi-coherence
`hqc` of `f_* 𝒪_Y`, and an identification `hid` of the direct image of `𝒪_Y` along the identity
of `Y` with `𝒪_Y`. The canonical `𝒪_Y`-algebra map `f^* f_* 𝒪_Y ⟶ 𝒪_Y` corresponds under `E`
and `C` to a section `Y ⟶ Y ×_X \underline{Spec}_X(f_* 𝒪_Y)` over `Y`, and composing that
section with the projection gives the factorization.

## Main definitions

* `AlgebraicGeometry.Space.idAffineOver` is `Y` itself, as an algebraic space affine over `Y`,
  and `AlgebraicGeometry.Space.unitAlgebra` is `𝒪_Y` as an `𝒪_Y`-algebra.
* `AlgebraicGeometry.Space.relativeSpec` is the algebraic space affine over `X` corresponding
  to a quasi-coherent `𝒪_X`-algebra `A` under the given anti-equivalence `E` (a parameter whose
  type is empty on any site with a space having a nonzero affine chart; Stacks 081W itself is
  `AlgebraicGeometry.Space.relativeSpectrum`).
* `AlgebraicGeometry.Space.directImageAlgebra` is `f_* 𝒪_Y` as a quasi-coherent algebra and
  `AlgebraicGeometry.Space.relativeSpecDirectImage` is its relative spectrum.
* `AlgebraicGeometry.Space.pullbackPushforwardCounit` is the canonical `𝒪_Y`-algebra map
  `f^* f_* 𝒪_Y ⟶ 𝒪_Y`, and `AlgebraicGeometry.Space.pullbackPushforwardCounitAlgebraHom` is
  that map read as a morphism of algebra sheaves into `𝒪_Y`.
* `AlgebraicGeometry.Space.relativeSpecDirectImageSection` is the resulting section
  `Y ⟶ Y ×_X \underline{Spec}_X(f_* 𝒪_Y)` over `Y`, and
  `AlgebraicGeometry.Space.relativeSpecDirectImageMap` is the canonical morphism
  `Y ⟶ \underline{Spec}_X(f_* 𝒪_Y)` over `X`.

## References

* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `Y` over itself, and `𝒪_Y` as an `𝒪_Y`-algebra -/

/-- The structure sheaf of an algebraic space, read as an algebra over itself through the
identity morphism of sheaves of rings. -/
def unitAlgebra (Y : AlgebraicSpaces B S hS) : AlgebraSheaf.{u, u} B S hS Y.1 Y.2 :=
  AlgebraSheaf.ofHom (𝟙 (structureSheaf B S hS Y.1 Y.2))

/-- `𝒪_Y` is quasi-coherent as an `𝒪_Y`-algebra. -/
theorem isQuasicoherent_unitAlgebra (Y : AlgebraicSpaces B S hS) :
    (unitAlgebra B S hS Y).IsQuasicoherent :=
  SheafOfModules.isQuasicoherentOnSite_unit _

/-! ### The direct-image algebra and its relative spectrum -/

variable {X Y : AlgebraicSpaces B S hS}

/-- The quasi-coherent algebra `f_* 𝒪_Y` of a morphism `f : Y ⟶ X`, given the quasi-coherence
`hqc` of `AlgebraicGeometry.Space.pushforwardAlgebra`. -/
def directImageAlgebra (f : Y ⟶ X)
    (hqc : (pushforwardAlgebra B S hS (Over.mk f)).IsQuasicoherent) :
    QuasicoherentAlgebra B S hS X :=
  ⟨pushforwardAlgebra B S hS (Over.mk f), hqc⟩

end AlgebraicGeometry.Space

end
