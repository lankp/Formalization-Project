/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/OpenImmersionRegular.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
public import SchemeTheory.Divisors.ClosedComposition
public import SchemeTheory.Divisors.RegularOpenIndependence

/-!
# The inclusion of an open subscheme is a regular immersion

## Main results

* `DCAG.AlgebraicGeometry.isRegularImmersion_ι`: the inclusion of an open subscheme is a regular
  immersion.

## References

* [Stacks Project, Definition 31.22.1 (Tag 063J)](https://stacks.math.columbia.edu/tag/063J)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasiRegular DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

/-- The defining ideal of the identity of a scheme is generated over any open by the empty family.
-/
private theorem isGeneratedByOn_definingIdealOfHom_id (Y : Scheme.{u}) (V : Y.Opens) :
    IsGeneratedByOn Y.toRingedSpace (definingIdealOfHom (𝟙 Y)) V
      (Fin.elim0 : Fin 0 → Γ(Y, V)) := by
  intro W _
  refine le_antisymm (fun s hs ↦ ?_) ?_
  · rw [show s = 0 from (mem_definingIdealOfHom_iff_app (𝟙 Y) W s).mp hs]
    exact zero_mem _
  · have hle : generatedIdealOn Y.toRingedSpace V (Fin.elim0 : Fin 0 → Γ(Y, V)) ≤
        definingIdealOfHom (𝟙 Y) :=
      generatedIdealOn_le Y.toRingedSpace V _ (definingIdealOfHom (𝟙 Y)) fun i ↦ i.elim0
    exact PresheafOfModules.Submodule.le_iff.mp (SheafOfModules.Submodule.le_iff.mp hle) (op W)

/-- The defining ideal of the identity of a scheme is a regular ideal sheaf. -/
private theorem isRegularIdealSheaf_definingIdealOfHom_id (Y : Scheme.{u}) :
    IsRegularIdealSheaf Y.toRingedSpace (definingIdealOfHom (𝟙 Y)) := by
  refine isRegularIdealSheaf_of_exists_affine_generators Y _ fun y _ ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  exact ⟨V, hV, hyV, 0, Fin.elim0, isGeneratedByOn_definingIdealOfHom_id Y V, by simp⟩

/-- The inclusion of an open subscheme is a regular immersion. -/
theorem isRegularImmersion_ι {X : Scheme.{u}} (U : X.Opens) :
    IsRegularImmersion U.ι :=
  (isRegularImmersion_iff_of_open U.ι U (𝟙 U.toScheme) (Category.id_comp _)).mpr
    (isRegularIdealSheaf_definingIdealOfHom_id U.toScheme)

end DCAG.AlgebraicGeometry
