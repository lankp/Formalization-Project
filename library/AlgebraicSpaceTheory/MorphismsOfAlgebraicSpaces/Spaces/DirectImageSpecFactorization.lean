/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageSpecFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageAlgebraSectionsCutoff
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecBounded
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecUniversalProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PushforwardAlgebraQcqs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The relative spectrum of the direct image algebra

Let $f \colon Y \to X$ be a quasi-compact, quasi-separated morphism of algebraic spaces.

## Main definitions

* `AlgebraicGeometry.Space.directImageSpec`: the relative spectrum of $f_*\mathcal{O}_Y$, affine
  over `X`.
* `AlgebraicGeometry.Space.directImageSpecIso`: its direct image algebra is $f_*\mathcal{O}_Y$.
* `AlgebraicGeometry.Space.toDirectImageSpec`: the canonical morphism from `Y` over `X`.

## References

* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom)
  (hfqs : IsQuasiSeparated B S hS f.hom)

/-- The relative spectrum of the direct image of the structure sheaf along a quasi-compact,
quasi-separated morphism, affine over the target. -/
def directImageSpec : AffineOver B S hS X :=
  boundedRelativeSpec B S hS
    (directImageAlgebra B S hS f (isQuasicoherent_pushforwardAlgebra_of_qcqs B S hS f hfqc hfqs))
    (sectionsBelowCutoff_pushforwardAlgebra B S hS (Over.mk f))

/-- The direct image algebra of the relative spectrum of $f_*\mathcal{O}_Y$ is $f_*\mathcal{O}_Y$.
-/
def directImageSpecIso :
    pushforwardAlgebra B S hS (directImageSpec B S hS f hfqc hfqs).obj ≅
      pushforwardAlgebra B S hS (Over.mk f) :=
  pushforwardAlgebraBoundedRelativeSpecIso B S hS
    (directImageAlgebra B S hS f (isQuasicoherent_pushforwardAlgebra_of_qcqs B S hS f hfqc hfqs))
    (sectionsBelowCutoff_pushforwardAlgebra B S hS (Over.mk f))

/-- The canonical morphism over `X` from `Y` to the relative spectrum of $f_*\mathcal{O}_Y$: the one
whose map of direct image algebras is the isomorphism `directImageSpecIso`. -/
@[stacks 081X]
def toDirectImageSpec : Over.mk f ⟶ (directImageSpec B S hS f hfqc hfqs).obj :=
  overHomOfPushforwardAlgebraIso B S hS (directImageSpecIso B S hS f hfqc hfqs)

/-- The canonical morphism to the relative spectrum induces an isomorphism of direct image algebras.
-/
instance isIso_pushforwardRingMap_toDirectImageSpec :
    IsIso (pushforwardRingMap B S hS (toDirectImageSpec B S hS f hfqc hfqs)) :=
  isIso_pushforwardRingMap_overHomOfPushforwardAlgebraIso B S hS _

end AlgebraicGeometry.Space

end
