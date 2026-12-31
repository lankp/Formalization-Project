/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LowerShriek.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Topology.Sheaves.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute

/-!
# The inverse image of a sheaf of rings along a functor of sites

## References

* [Stacks Project, Tag 0797](https://stacks.math.columbia.edu/tag/0797)
-/

@[expose] public noncomputable section

open CategoryTheory

universe v r v₁ u₁ v₂ u₂

namespace DCAG.SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  (u : C ⥤ D) [u.IsContinuous J K] (O : Sheaf K RingCat.{r})

/-- The restriction `g⁻¹O` of a sheaf of rings `O` along `u`. -/
@[sga "4 IV 14.1" "partial"]
abbrev inverseImageRing : Sheaf J RingCat.{r} :=
  (u.sheafPushforwardContinuous RingCat.{r} J K).obj O

/-- The identity of `g⁻¹O`. -/
abbrev structureMap : inverseImageRing J K u O ⟶ inverseImageRing J K u O := 𝟙 _

end DCAG.SheafOfModules
