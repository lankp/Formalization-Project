/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentAbelian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.Tags.StacksAttribute

/-!
# The abelian category of coherent sheaves of modules

## Main results

* `AlgebraicGeometry.CoherentAbelian.coherentModulesAbelian`: the coherent sheaves of modules on a
  ringed space form an abelian category.
* `AlgebraicGeometry.CoherentAbelian.coherentModules_inclusion_preservesFiniteLimits`,
  `AlgebraicGeometry.CoherentAbelian.coherentModules_inclusion_preservesFiniteColimits`: its
  inclusion into the sheaves of modules is exact.
* `AlgebraicGeometry.CoherentAbelian.isCoherent_X₁_of_shortExact`: the first term of a short exact
  sequence is coherent if the other two are.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.CoherentAbelian

variable {X : Type u} [TopologicalSpace X]
  {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- The first term of a short exact sequence of sheaves of modules is coherent if the other two
are. -/
theorem isCoherent_X₁_of_shortExact {S : ShortComplex (SheafOfModules.{u} R)}
    (hS : S.ShortExact) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) : S.X₁.IsCoherent :=
  ObjectProperty.prop_of_isLimit_kernelFork (P := fun M : SheafOfModules.{u} R ↦ M.IsCoherent)
    hS.fIsKernel h₂ h₃

/-- The coherent sheaves of modules on a ringed space form an abelian category. -/
@[stacks 01BY "(5)"]
instance coherentModulesAbelian (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    Abelian (AlgebraicGeometry.SheafOfModules.CoherentModules R) where

/-- The inclusion of the coherent sheaves of modules into all sheaves of modules preserves finite
limits. -/
instance coherentModules_inclusion_preservesFiniteLimits
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    PreservesFiniteLimits
      (ObjectProperty.ι (fun M : SheafOfModules.{u} R ↦ M.IsCoherent)) :=
  ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _

/-- The inclusion of the coherent sheaves of modules into all sheaves of modules preserves finite
colimits. -/
instance coherentModules_inclusion_preservesFiniteColimits
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    PreservesFiniteColimits
      (ObjectProperty.ι (fun M : SheafOfModules.{u} R ↦ M.IsCoherent)) :=
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _

end AlgebraicGeometry.CoherentAbelian
