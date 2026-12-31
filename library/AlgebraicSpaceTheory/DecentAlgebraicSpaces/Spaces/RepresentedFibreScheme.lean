/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedFibreScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.SymbolicPower
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.ModuleStalkFunctor
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The fiber of a morphism of schemes over a field-valued point

Let `α : W ⟶ V` be a morphism of schemes of the site and `p` a field-valued point of the algebraic
space represented by `V`.  The fiber of `α` over `p`, as a fiber product of algebraic spaces, is
represented by the fiber product of schemes.

## Main results

* `AlgebraicGeometry.Space.isPullback_yoneda_fibreAtFieldValuedPoint`: the fiber is represented by
  the fiber product in the site.
* `AlgebraicGeometry.Space.isPullback_toScheme_fibre`: this is the fiber product of schemes.
* `AlgebraicGeometry.Space.isPullback_toScheme_fibre_schemePointRepresentative`: over the residue
  field of a point `v` it is the fiber of `α` at `v`.

## References

* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {W V : BigFppfOver B S hS}

/-- The fiber of a morphism of schemes over a field-valued point, as a fiber product of algebraic
spaces, is represented by the fiber product in the site. -/
theorem isPullback_yoneda_fibreAtFieldValuedPoint (α : W ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj V)) :
    IsPullback (yoneda.map (pullback.fst α p.siteHom))
      (yoneda.map (pullback.snd α p.siteHom))
      (yoneda.map α) (fieldMorphism B S hS (yoneda.obj V) p) := by
  rw [fieldMorphism_yoneda]
  exact (IsPullback.of_hasPullback α p.siteHom).map yoneda

/-- The scheme that represents the fiber over a field-valued point is the fiber product of
schemes. -/
theorem isPullback_toScheme_fibre (α : W ⟶ V)
    (p : FieldValuedPoint B S hS (yoneda.obj V)) :
    IsPullback ((BigFppfOver.toScheme B S hS).map (pullback.fst α p.siteHom))
      ((BigFppfOver.toScheme B S hS).map (pullback.snd α p.siteHom))
      ((BigFppfOver.toScheme B S hS).map α)
      ((BigFppfOver.toScheme B S hS).map p.siteHom) := by
  have := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  exact (IsPullback.of_hasPullback α p.siteHom).map _

/-- The scheme that represents the fiber over the residue field of a point `v` is the fiber product
with `Spec κ(v)`. -/
theorem isPullback_toScheme_fibre_schemePointRepresentative (α : W ⟶ V)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    IsPullback ((BigFppfOver.toScheme B S hS).map
        (pullback.fst α (schemePointRepresentative B S hS V v).siteHom))
      ((BigFppfOver.toScheme B S hS).map
        (pullback.snd α (schemePointRepresentative B S hS V v).siteHom))
      ((BigFppfOver.toScheme B S hS).map α)
      (((BigFppfOver.toScheme B S hS).obj V).fromSpecResidueField v) := by
  have h := isPullback_toScheme_fibre B S hS α (schemePointRepresentative B S hS V v)
  rwa [toScheme_map_siteHom_schemePointRepresentative B S hS V v] at h

end AlgebraicGeometry.Space

end
