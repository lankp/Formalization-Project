/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleBaseChangeUnitors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Base change of étale spaces along an identity

## Main definitions

* `AlgebraicGeometry.Space.spacesBaseChangeId`: the base change of algebraic spaces étale over `X`
  along the identity of `X` is the identity functor.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The base change of algebraic spaces étale over `X` along `𝟙 X` is the identity functor. -/
noncomputable def spacesBaseChangeId (X : AlgebraicSpaces B S hS) :
    (spacesBaseChange B S hS (𝟙 X)).functor ≅ 𝟭 (SpacesEtale B S hS X) := by
  refine NatIso.ofComponents (fun V ↦ (IsEtaleOver B S hS X).isoMk
    (Over.pullbackId.app ((SpacesEtale.inclusion B S hS X).obj V))) ?_
  intro V W k
  apply ObjectProperty.hom_ext
  simp [spacesBaseChange, SpacesEtale.toSpaces, SpacesEtale.inclusion, ObjectProperty.lift]

end AlgebraicGeometry.Space
