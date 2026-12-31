/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change diagrams

## Main definitions

* `AlgebraicGeometry.BaseChangeDiagram`: a cartesian square of schemes with a quasi-coherent module
  `𝓕` on `X`.
* `AlgebraicGeometry.BaseChangeDiagram.pulledBack`: the pullback of `𝓕`.

## References

* [Stacks Project, Tag 02KF](https://stacks.math.columbia.edu/tag/02KF)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u

/-- A cartesian square `f' : X' ⟶ S'`, `f : X ⟶ S`, `g' : X' ⟶ X`, `g : S' ⟶ S` of schemes with a
quasi-coherent module `𝓕` on `X`. -/
@[stacks 02KF "the cartesian square and quasi-coherent module"]
structure BaseChangeDiagram where
  /-- The fibre product `X ×_S S'`. -/
  X' : Scheme.{u}
  /-- The source of `f`. -/
  X : Scheme.{u}
  /-- The source of the base change. -/
  S' : Scheme.{u}
  /-- The base. -/
  S : Scheme.{u}
  /-- The projection to `X`. -/
  g' : X' ⟶ X
  /-- The base change of `f`. -/
  f' : X' ⟶ S'
  /-- The morphism which is changed. -/
  f : X ⟶ S
  /-- The base change. -/
  g : S' ⟶ S
  /-- The square is cartesian. -/
  isPullback : IsPullback g' f' f g
  /-- The module on `X`. -/
  F : X.Modules
  /-- The module is quasi-coherent. -/
  [isQuasicoherent : F.IsQuasicoherent]

namespace BaseChangeDiagram

/-- The module `𝓕' = (g')^* 𝓕` on `X'`. -/
@[stacks 02KF "the pulled-back module"]
noncomputable abbrev pulledBack (d : BaseChangeDiagram) : d.X'.Modules :=
  (Scheme.Modules.pullback d.g').obj d.F

end BaseChangeDiagram

end AlgebraicGeometry
