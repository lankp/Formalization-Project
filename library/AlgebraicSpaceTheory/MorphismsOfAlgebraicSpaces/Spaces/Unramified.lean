/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs

/-!
# Unramified morphisms of algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.IsUnramified`: a morphism of algebraic spaces which is unramified on
  every étale chart.

## References

* [Stacks Project, Tag 03ZH](https://stacks.math.columbia.edu/tag/03ZH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Chart

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Unramified morphisms -/

/-- **Stacks 03ZH, (1).** A morphism of algebraic spaces over `S` is *unramified* when the morphism
of schemes in every commutative square of étale charts is unramified. -/
@[stacks 03ZH "part (1): unramified morphisms"]
abbrev IsUnramified (f : X ⟶ Y) : Prop :=
  HoldsOnEveryEtaleChart B S hS
    (@_root_.AlgebraicGeometry.Unramified : MorphismProperty Scheme.{u}) f

end Chart

end AlgebraicGeometry.Space

end
