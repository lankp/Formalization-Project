/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Unramified/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Preliminaries.CommutativeAlgebra.Unramified.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Unramified morphisms of schemes

A morphism of schemes is unramified (G-unramified) at a point if the ring map of suitable affine
neighbourhoods of the point and of its image is unramified (G-unramified).

## Main definitions

* `AlgebraicGeometry.UnramifiedAt`, `AlgebraicGeometry.GUnramifiedAt`: the properties at a point.
* `AlgebraicGeometry.Unramified`, `AlgebraicGeometry.GUnramified`: the properties at every point.

## References

* [Stacks Project, Tag 02G4](https://stacks.math.columbia.edu/tag/02G4)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

open CategoryTheory

/-- **Stacks 02G4, (1).** A morphism of schemes `f : X ⟶ S` is *unramified at* `x` if there are
affine open neighbourhoods `U` of `x` and `V` of `f(x)` with `f(U) ⊆ V` for which the ring map `Γ(S,
V) → Γ(X, U)` is unramified. -/
@[stacks 02G4 "part (1)", sga "3 XI 1.3", sga "3 XI 1.5"]
public def UnramifiedAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧
    ∃ (V : S.Opens) (_ : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V),
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      Algebra.Unramified Γ(S, V) Γ(X, U)

/-- **Stacks 02G4, (2).** A morphism of schemes `f : X ⟶ S` is *G-unramified at* `x` if there are
affine open neighbourhoods `U` of `x` and `V` of `f(x)` with `f(U) ⊆ V` for which the ring map `Γ(S,
V) → Γ(X, U)` is G-unramified. -/
@[stacks 02G4 "part (2)", ega "IV 17.3.7" "unramified case"]
public def GUnramifiedAt {X S : Scheme.{u}} (f : X ⟶ S) (x : X) : Prop :=
  ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧
    ∃ (V : S.Opens) (_ : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V),
      letI : Algebra Γ(S, V) Γ(X, U) := (f.appLE V U e).hom.toAlgebra
      Algebra.GUnramified Γ(S, V) Γ(X, U)

/-- **Stacks 02G4, (3).** A morphism of schemes is *unramified* if it is unramified at every point
of its source. -/
@[mk_iff, stacks 02G4 "part (3)"]
public class Unramified {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- The morphism is unramified at every point `x` of its source. -/
  unramifiedAt (x : X) : UnramifiedAt f x

/-- **Stacks 02G4, (4).** A morphism of schemes is *G-unramified* if it is G-unramified at every
point of its source. -/
@[mk_iff, stacks 02G4 "part (4)"]
public class GUnramified {X S : Scheme.{u}} (f : X ⟶ S) : Prop where
  /-- The morphism is G-unramified at every point `x` of its source. -/
  gUnramifiedAt (x : X) : GUnramifiedAt f x

end AlgebraicGeometry
