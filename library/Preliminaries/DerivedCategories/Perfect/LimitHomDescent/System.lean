/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LimitHomDescent/System.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.HomSystem
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# Systems of derived morphism sets along a directed system of schemes over a base

Let `B` be a scheme and let `j ↦ T_j` be a directed system of schemes over `B`, with transition
morphisms `t_{ij} : T_j ⟶ T_i` over `B` and a cone `T ⟶ T_j` over `B`. For two objects `X`, `Y`
of `D(𝒪_B)` the derived pullbacks to the stages and to the vertex give a system of morphism sets

`Hom_{D(𝒪_{T_j})}(Lk_j^*X, Lk_j^*Y) ⟶ Hom_{D(𝒪_T)}(Lk^*X, Lk^*Y)`,

whose maps apply the derived pullback along the morphisms of the system and read the result
through the comparison isomorphisms of Stacks 0D5S. This file sets up that system and proves the
closure properties of the statement that `Hom(Lk^*X, Lk^*Y)` is its filtered colimit: it depends
on `X` and `Y` only up to isomorphism, it is closed under binary biproducts and distinguished
triangles in `X`, it transfers along morphisms of systems inducing bijections, and it is
unchanged by composing the structure morphisms with a morphism of bases.

## Main definitions

* `DCAG.LimitHomDescent.SchemeSystem.trans` and `proj`: the maps of the system of morphism
  sets.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedPullback (schemeFactorIso schemeFactorHom)

attribute [local instance 10000] HasDerivedCategory.standard

universe v u

namespace DCAG.LimitHomDescent

/-! ### Factorisations of morphisms of schemes -/

section Factor

variable {V W X Y Z : Scheme.{u}}

/-- The derived category of `𝒪_X`-modules, in the spelling of the derived pullback. -/
abbrev DMod (X : Scheme.{u}) :=
  DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace))

end Factor

end DCAG.LimitHomDescent

end
