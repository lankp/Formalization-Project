/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/Quasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import Preliminaries.Tags.StacksAttribute

/-!
# Inverse image of quasi-coherent sheaves of modules

## Main results

* `AlgebraicGeometry.SheafOfModules.modulePullback_isQuasicoherent`: the inverse image of a
  quasi-coherent sheaf of modules under a morphism of ringed spaces is quasi-coherent.

## References

* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry.SheafOfModules

open DCAG.SheafOfModules

/-- The inverse image of a quasi-coherent sheaf of modules under a morphism of ringed spaces is
quasi-coherent. -/
@[stacks 01BG]
lemma modulePullback_isQuasicoherent {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (G : _root_.SheafOfModules.{u} (structureSheafRing Y)) [G.IsQuasicoherent] :
    ((modulePullback f).obj G).IsQuasicoherent := by
  let q : _root_.SheafOfModules.QuasicoherentData.{u, u, u, u} G :=
    (_root_.SheafOfModules.IsQuasicoherent.nonempty_quasicoherentData (M := G)).some
  let q' : _root_.SheafOfModules.QuasicoherentData.{u, u, u, u}
      ((modulePullback f).obj G) := {
    I := q.I
    X := fun i ↦ (Opens.map f.hom.base).obj (q.X i)
    coversTop := preimage_opens_cover f q.X q.coversTop
    presentation := fun i ↦ pullbackOverPresentation f G (q.X i) (q.presentation i)
  }
  exact q'.isQuasicoherent

end AlgebraicGeometry.SheafOfModules
