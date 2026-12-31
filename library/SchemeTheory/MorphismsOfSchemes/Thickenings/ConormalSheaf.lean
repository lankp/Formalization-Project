/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Thickenings/ConormalSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import SchemeTheory.MoreOnMorphisms.Thickenings

/-!
# The map of ideal sheaves of a commutative square

Let `i : Z ⟶ Z'`, `j : W ⟶ W'`, `f : Z ⟶ W` and `k : Z' ⟶ W'` be morphisms of ringed spaces with `i
≫ k = f ≫ j`. The pullback along `k` of the ideal sheaf of `j` maps to the ideal sheaf of `i`.

## Main definitions

* `DCAG.ClosedImmersion.idealSheafι`: the inclusion of the ideal sheaf in the structure sheaf.
* `DCAG.ClosedImmersion.idealSheafMap`: the map `k^* ℐ(j) ⟶ ℐ(i)`.

## Main results

* `DCAG.ClosedImmersion.idealSheafMap_comp_ι`: it commutes with the inclusions.

## References

* [Stacks Project, Tag 01R4](https://stacks.math.columbia.edu/tag/01R4)
* [Stacks Project, Tag 04F7](https://stacks.math.columbia.edu/tag/04F7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction 

universe u

namespace DCAG.ClosedImmersion

variable {Z Z' W W' : RingedSpace.{u, u}} {i : Z ⟶ Z'} {j : W ⟶ W'} {f : Z ⟶ W} {k : Z' ⟶ W'}

/-- The inclusion of the ideal sheaf of a morphism of ringed spaces in the structure sheaf. -/
noncomputable abbrev idealSheafι (i : Z ⟶ Z') :
    idealSheaf i ⟶ SheafOfModules.unit (structureSheafRing Z') :=
  kernel.ι (structureSheafModuleHom i)

/-- The inclusion of an ideal sheaf in the structure sheaf is a monomorphism. -/
theorem mono_idealSheafι (i : Z ⟶ Z') : Mono (idealSheafι i) :=
  inferInstanceAs (Mono (kernel.ι (structureSheafModuleHom i)))

/-- If `i ≫ k = f ≫ j`, then `𝒪_{W'} ⟶ (i ≫ k)_* 𝒪_Z` vanishes on the ideal sheaf of `j`. -/
theorem idealSheafι_comp_structureSheafModuleHom (comm : i ≫ k = f ≫ j) :
    idealSheafι j ≫ structureSheafModuleHom (i ≫ k) = 0 := by
  have key : ∀ p : Z ⟶ W', p = f ≫ j → idealSheafι j ≫ structureSheafModuleHom p = 0 := by
    rintro p rfl
    have h : kernel.ι (structureSheafModuleHom j) ≫ structureSheafModuleHom j ≫
        (modulePushforward j).map (structureSheafModuleHom f) = 0 := by
      rw [← Category.assoc, kernel.condition, zero_comp]
    exact h
  exact key _ comm

/-- If `i ≫ k = f ≫ j`, then the composite `k^* ℐ(j) ⟶ 𝒪_{Z'} ⟶ i_* 𝒪_Z` is zero. -/
theorem pullbackIdealSheaf_comp_eq_zero (comm : i ≫ k = f ≫ j) :
    ((modulePullback k).map (idealSheafι j) ≫
        modulePullbackUnitToUnit k) ≫ structureSheafModuleHom i = 0 := by
  refine ((modulePullbackPushforwardAdjunction k).homEquiv _ _).injective ?_
  rw [Category.assoc, Adjunction.homEquiv_naturality_left,
    Adjunction.homEquiv_naturality_right, homEquiv_modulePullbackUnitToUnit,
    ← structureSheafModuleHom_comp]
  refine (idealSheafι_comp_structureSheafModuleHom comm).trans ?_
  rw [Adjunction.homEquiv_unit, modulePushforward_map_zero, comp_zero]
  exact rfl

/-- If `i ≫ k = f ≫ j`, the map `k^* ℐ(j) ⟶ ℐ(i)`. -/
noncomputable def idealSheafMap (comm : i ≫ k = f ≫ j) :
    (modulePullback k).obj (idealSheaf j) ⟶ idealSheaf i :=
  kernel.lift _ _ (pullbackIdealSheaf_comp_eq_zero comm)

/-- The map `k^* ℐ(j) ⟶ ℐ(i)` commutes with the maps to `𝒪_{Z'}`. -/
@[simp]
theorem idealSheafMap_comp_ι (comm : i ≫ k = f ≫ j) :
    idealSheafMap comm ≫ idealSheafι i =
      (modulePullback k).map (idealSheafι j) ≫
        modulePullbackUnitToUnit k :=
  kernel.lift_ι _ _ _

end DCAG.ClosedImmersion
