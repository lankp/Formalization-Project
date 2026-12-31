/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericRationalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.AffineElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Sober
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import SchemeTheory.MoreOnMorphisms.Henselization
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.PointsOfFiniteType

/-!
# The generic point of an integral algebraic space

## Main definitions

* `AlgebraicGeometry.Space.genericPoint`: the generic point of an integral algebraic space

## Main results

* `AlgebraicGeometry.Space.isGenericPoint_genericPoint`: its closure is `|X|`

## References

* [Stacks Project, Tag 0AD4](https://stacks.math.columbia.edu/tag/0AD4)
* [Stacks Project, Tag 0END](https://stacks.math.columbia.edu/tag/0END)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The generic point of an integral algebraic space -/

/-- The generic point of an integral algebraic space over `S`. -/
noncomputable def genericPoint (hX : IsAlgebraicSpace B S hS X)
    (hInt : IsIntegralSpace B S hS X) : points B S hS X :=
  letI : QuasiSober (points B S hS X) :=
    quasiSober_points_of_isDecentSpace B S hS hX hInt.2.1
  letI : IrreducibleSpace (points B S hS X) := hInt.2.2
  _root_.genericPoint (points B S hS X)

/-- The closure of the generic point is `|X|`. -/
theorem isGenericPoint_genericPoint (hX : IsAlgebraicSpace B S hS X)
    (hInt : IsIntegralSpace B S hS X) :
    IsGenericPoint (genericPoint B S hS hX hInt) (Set.univ : Set (points B S hS X)) := by
  let : QuasiSober (points B S hS X) :=
    quasiSober_points_of_isDecentSpace B S hS hX hInt.2.1
  let : IrreducibleSpace (points B S hS X) := hInt.2.2
  exact _root_.genericPoint_spec (points B S hS X)

end AlgebraicGeometry.Space
