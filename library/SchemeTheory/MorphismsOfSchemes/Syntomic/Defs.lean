/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Syntomic/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.Tags.StacksAttribute

/-!
# Syntomic morphisms of schemes

## Main definitions

* `AlgebraicGeometry.SyntomicAt`: a morphism of schemes is syntomic at a point.
* `AlgebraicGeometry.Syntomic`: a morphism of schemes is syntomic.
* `AlgebraicGeometry.IsStandardSyntomic`: a morphism of affine schemes is standard syntomic.
* `AlgebraicGeometry.IsLocalCompleteIntersectionOverField`: a scheme over a field is a local
  complete intersection.

## Main results

* `AlgebraicGeometry.syntomicAt_iff`: the characterization by affine neighbourhoods.

## References

* [Stacks Project, Tag 01UC](https://stacks.math.columbia.edu/tag/01UC)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Stacks 01UC.** A morphism of schemes `f : X ⟶ S` is *syntomic at* `x` if there are affine open
neighbourhoods `U` of `x` and `V` of `f(x)` with `f(U) ⊆ V` for which the ring map `Γ(S, V) → Γ(X,
U)` is syntomic. -/
@[stacks 01UC "syntomic_at_point"]
def SyntomicAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ V : S.affineOpens, ∃ hUV : U.1 ≤ f ⁻¹ᵁ V.1,
    letI := (f.appLE V.1 U.1 hUV).hom.toAlgebra
    Algebra.Syntomic Γ(S, V.1) Γ(X, U.1)

/-- A morphism is syntomic at a point if and only if it is given by a syntomic ring map on affine
neighbourhoods of the point and of its image. -/
theorem syntomicAt_iff {X S : Scheme.{u}} (f : X ⟶ S) (x : X) :
    SyntomicAt f x ↔ ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ V : S.affineOpens,
      ∃ hUV : U.1 ≤ f ⁻¹ᵁ V.1,
        letI := (f.appLE V.1 U.1 hUV).hom.toAlgebra
        Algebra.Syntomic Γ(S, V.1) Γ(X, U.1) := Iff.rfl

/-- **Stacks 01UC.** A morphism of schemes is *syntomic* if it is syntomic at every point of its
source. -/
@[stacks 01UC "syntomic_morphism"] abbrev Syntomic {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ x : X, SyntomicAt f x

/-- **Stacks 01UC.** A morphism of affine schemes is *standard syntomic* if the ring map of global
sections is a relative global complete intersection. -/
@[stacks 01UC "standard_syntomic_morphism"]
abbrev IsStandardSyntomic {X S : Scheme.{u}} [IsAffine X] [IsAffine S]
    (f : X ⟶ S) : Prop :=
  letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  Algebra.IsRelativeGlobalCompleteIntersection Γ(S, ⊤) Γ(X, ⊤)

/-- **Stacks 01UC.** A scheme over a field is a *local complete intersection* if its structure
morphism is syntomic. -/
@[stacks 01UC "local_complete_intersection_over_field"]
abbrev IsLocalCompleteIntersectionOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) : Prop :=
  Syntomic f

end AlgebraicGeometry
