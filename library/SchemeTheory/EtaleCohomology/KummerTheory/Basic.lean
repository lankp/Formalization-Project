/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/KummerTheory/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Invertible
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Isomorphisms of trivialized powers of invertible sheaves

An isomorphism between two invertible sheaves with trivialized `n`th powers is an isomorphism of
sheaves compatible with the trivializations. If one exists, their isomorphisms form a torsor
under the global `n`th roots of unity.

## Main definitions

* `AlgebraicGeometry.TrivializedPower` is an invertible sheaf with a trivialization of its `n`th
  tensor power.

## Main results

* `AlgebraicGeometry.pairIso_unitPair_iff` says two pairs whose invertible sheaf is the structure
  sheaf are isomorphic exactly when their trivializing units differ by the `n`th power of a
  global unit.

## Implementation notes

Tensor powers are those of Stacks Project Tag 01CU. Their successor comparisons define the power
of an isomorphism recursively. Scalar multiplication is fixed sectionwise by the natural
endomorphism arising from a global section, rather than by an unspecified torsor action. The two
results make scalar translation a bijection once a pair isomorphism is chosen. Without one, the
type of pair isomorphisms is empty.

## References

* [Stacks Project, Tag 040P](https://stacks.math.columbia.edu/tag/040P)
* [Stacks Project, Tag 040Q](https://stacks.math.columbia.edu/tag/040Q)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)

namespace AlgebraicGeometry

universe u

/-- The structure presheaf of rings of a scheme is a sheaf, at the spelling the
tensor-power and invertible-sheaf API asks for. Naming this proof keeps the projection
`S.ringCatSheaf.property` out of proof goals, where it cannot be type-checked without
unfolding `TopCat.Sheaf`. -/
public theorem ringSheafCond (S : Scheme.{u}) :
    Presheaf.IsSheaf (Opens.grothendieckTopology ↥S)
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf S.presheaf) :=
  S.ringCatSheaf.2

/-- The structure sheaf of rings of a scheme, at the spelling the sheaf-of-modules and
tensor-power API is stated over. It is `S.ringCatSheaf`, but presented as
`DCAG.SheafOfModules.TensorSheafification.structureSheaf` of the structure presheaf, so that a
  sheaf of modules over it
is accepted by that API without unfolding `TopCat.Sheaf`. -/
public abbrev ringSheaf (S : Scheme.{u}) :
    Sheaf (Opens.grothendieckTopology ↥S) RingCat.{u} :=
  DCAG.SheafOfModules.TensorSheafification.structureSheaf S.presheaf (ringSheafCond S)

/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

/-- The structure sheaf of a scheme is invertible as a module over itself, in the spelling the
tensor-power API is stated over. -/
public instance isInvertible_unit (S : Scheme.{u}) :
    IsInvertible S.presheaf (ringSheafCond S) (SheafOfModules.unit (ringSheaf S)) :=
  DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (DCAG.SheafOfModules.isInvertible_unit _ _)

end AlgebraicGeometry

/-! ### Kummer theory: further declarations -/

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
open DCAG.SheafOfModules (terminalSectionToEnd terminalSectionToEnd_apply)
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end

@[expose] public section
open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.SheafOfModules (IsInvertible
  tensorLeftFunctorUniversal tensorLeftFunctor_isEquivalence)
open DCAG.SheafOfModules.Invertible
namespace AlgebraicGeometry
universe u
/-- On a scheme, multiplication on the sections of the structure sheaf is commutative. -/
local instance (S : Scheme.{u}) :
    ∀ U, IsMulCommutative ((ringSheaf S).obj.obj U) :=
  fun U => inferInstanceAs (IsMulCommutative (S.presheaf.obj U))

end AlgebraicGeometry
end
