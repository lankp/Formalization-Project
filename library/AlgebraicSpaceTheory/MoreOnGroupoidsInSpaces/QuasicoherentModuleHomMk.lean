/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/QuasicoherentModuleHomMk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentModules

/-!
# Morphisms of quasi-coherent modules on a groupoid, through a named compatibility condition

A quasi-coherent module on a groupoid `(U, R, s, t, c)` in algebraic spaces is a quasi-coherent
module on `U` with an isomorphism `α : t^*ℱ ⟶ s^*ℱ` that satisfies a cocycle and a unit law
(`AlgebraicGeometry.Space.QuasicoherentModule`, [Stacks, Tag 0441]). A morphism is a morphism `h` of
the underlying modules on the space of objects together with the compatibility
`α ∘ s^*h = t^*h ∘ α'` of `AlgebraicGeometry.Space.QuasicoherentModule.Hom`. This file names that
compatibility, `AlgebraicGeometry.Space.QuasicoherentModule.Compatible`, and gives the smart
constructor `AlgebraicGeometry.Space.QuasicoherentModule.homMk` building a morphism from `h` and a
proof of it, together with the two round trips and the identity and composition equations for the
underlying morphism.

## Main definitions

* `AlgebraicGeometry.Space.QuasicoherentModule.Compatible` is the compatibility of a morphism of
  the underlying modules with the two transition morphisms.
* `AlgebraicGeometry.Space.QuasicoherentModule.homMk` builds a morphism of quasi-coherent
  modules on a groupoid from a compatible morphism of the underlying modules.

## Main results

* `AlgebraicGeometry.Space.QuasicoherentModule.homMk_hom` and
  `AlgebraicGeometry.Space.QuasicoherentModule.homMk_hom_self` are the two round trips.
* `AlgebraicGeometry.Space.QuasicoherentModule.id_hom` and
  `AlgebraicGeometry.Space.QuasicoherentModule.comp_hom`: the underlying morphism of an identity
  is an identity and that of a composite is the composite.

## Implementation notes

Written out, the compatibility condition is a very large term, and a declaration that has it in its
type and does further work with it exceeds the kernel's budget.  With `Compatible h` in its place,
functors into the category of quasi-coherent modules on a groupoid can be assembled through `homMk`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {A : AlgebraicSpaces B S hS} {G : GroupoidInAlgebraicSpaces B S hS A}

namespace QuasicoherentModule

variable {M N P : QuasicoherentModule B S hS G}

/-- The compatibility of a morphism `h` of the underlying modules on the space of objects with
the transition morphisms of two quasi-coherent modules on a groupoid in algebraic spaces: the
condition `α ∘ s^*h = t^*h ∘ α'` which is the second field of
`AlgebraicGeometry.Space.QuasicoherentModule.Hom`. -/
def Compatible (h : M.F.obj ⟶ N.F.obj) : Prop :=
  M.alpha ≫ (modulePullback B S hS G.source).map h =
    (modulePullback B S hS G.target).map h ≫ N.alpha

/-- **A compatible morphism of the underlying modules is a morphism of quasi-coherent modules on
the groupoid.**  This is the constructor of
`AlgebraicGeometry.Space.QuasicoherentModule.Hom`, with the compatibility condition named; see
the implementation notes for why the name is what makes it usable. -/
def homMk (h : M.F.obj ⟶ N.F.obj) (hc : Compatible h) : M ⟶ N where
  hom := h
  comm := hc

/-- The underlying morphism of a morphism of quasi-coherent modules on a groupoid is
compatible. -/
theorem compatible_hom (f : M ⟶ N) : Compatible f.hom :=
  Hom.comm f

/-- The underlying morphism of `AlgebraicGeometry.Space.QuasicoherentModule.homMk` is the given
one. -/
@[simp]
theorem homMk_hom (h : M.F.obj ⟶ N.F.obj) (hc : Compatible h) : (homMk h hc).hom = h :=
  rfl

/-- Building a morphism of quasi-coherent modules on a groupoid from its own underlying
morphism returns it. -/
@[simp]
theorem homMk_hom_self (f : M ⟶ N) : homMk f.hom (compatible_hom f) = f :=
  rfl

/-- The underlying morphism of an identity is an identity. -/
@[simp]
theorem id_hom (M : QuasicoherentModule B S hS G) : (𝟙 M : M ⟶ M).hom = 𝟙 M.F.obj :=
  rfl

/-- The underlying morphism of a composite is the composite of the underlying morphisms. -/
@[simp]
theorem comp_hom (f : M ⟶ N) (g : N ⟶ P) : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

end QuasicoherentModule

end AlgebraicGeometry.Space

end
