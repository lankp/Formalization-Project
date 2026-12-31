/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/SupportedSectionsSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.SupportSection

/-!
# Germs of sections that vanish

## Main results

* `AlgebraicGeometry.RingedSpace.ModuleSheaf.sectionGerm_eq_zero_iff`: a germ of a section is zero
  if and only if the section vanishes on a neighbourhood of the point.

## References

* [Stacks Project, Tag 01AT](https://stacks.math.columbia.edu/tag/01AT)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleSheaf

/-- The germ of a section at `x` is zero if and only if the section vanishes on a neighbourhood of
`x`. -/
theorem sectionGerm_eq_zero_iff {X : RingedSpace} (F : ModuleSheaf X)
    (U : Opens X.carrier) (x : X.carrier) (hx : x ∈ U) (s : F.toPresheaf.obj (op U)) :
    F.sectionGerm U x hx s = 0 ↔
      ∃ (W : Opens X.carrier) (_ : x ∈ W) (j : W ⟶ U), F.toPresheaf.map j.op s = 0 := by
  constructor
  · intro h
    have h0 : F.abPresheaf.germ U x hx s = F.abPresheaf.germ U x hx 0 := by
      rw [map_zero]
      exact h
    obtain ⟨W, hxW, iU, _, e⟩ := F.abPresheaf.germ_eq x hx hx s 0 h0
    refine ⟨W, hxW, iU, ?_⟩
    change F.abPresheaf.map iU.op s = 0
    rw [e, map_zero]
  · rintro ⟨W, hxW, j, hj⟩
    have h1 : F.abPresheaf.map j.op s = (0 : F.abPresheaf.obj (op W)) := hj
    change F.abPresheaf.germ U x hx s = 0
    rw [← F.abPresheaf.germ_res_apply j x hxW s, h1, map_zero]

end AlgebraicGeometry.RingedSpace.ModuleSheaf

end
