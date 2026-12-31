/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeModuleGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.OModule
public import Preliminaries.SheavesOnSpaces.Glueing.OModuleMapGluing

/-!
# Glueing sheaves of modules on a scheme

Let `X` be a scheme with an open covering `U i`.

## Main definitions

* `DCAG.AlgebraicGeometry.SchemeModuleGlue.chartLocalPresheaf`: for `f : Y ⟶ X` and an
  `𝒪_Y`-module `M`, the modules `M(f⁻¹(V))` for `V ⊆ U`.
* `DCAG.AlgebraicGeometry.SchemeModuleGlue.gluedModules`: the `𝒪_X`-module given by a glueing datum.
* `DCAG.AlgebraicGeometry.SchemeModuleGlue.chartSectionsLinearEquiv`: its sections over `V ⊆ U i`
  are those of the `i`-th sheaf of the datum.

## Main results

* `DCAG.AlgebraicGeometry.SchemeModuleGlue.isSheaf_chartLocalPresheaf`: the modules `M(f⁻¹(V))`
  satisfy the sheaf condition.

## References

* [Stacks Project, Tag 00AL](https://stacks.math.columbia.edu/tag/00AL)
* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace TopCat.Sheaf

variable {X : TopCat.{u}} {𝒪 : (Opens X)ᵒᵖ ⥤ RingCat.{u}}

/-- The modules of sections `N(V)` of a presheaf of `𝒪`-modules for `V ⊆ U`. -/
@[ega "0 3.1.5"]
def OModuleLocalPresheaf.ofPresheafOfModules (N : PresheafOfModules.{u} 𝒪)
    (U : Opens X) : OModuleLocalPresheaf 𝒪 U where
  obj V _ := N.obj (op V)
  map hWV := N.resLE hWV
  map_id s := by
    rw [PresheafOfModules.resLE_apply, show (homOfLE (le_refl _)).op = 𝟙 _ from
      Subsingleton.elim _ _]
    simp
  map_map hWV hZW s := N.resLE_resLE hWV hZW s

/-- The modules of sections of a sheaf of `𝒪`-modules over the open subsets of `U` satisfy the sheaf
condition. -/
theorem isSheaf_ofPresheafOfModules {N : PresheafOfModules.{u} 𝒪}
    (hN : CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X) N.presheaf)
    (U : Opens X) : (OModuleLocalPresheaf.ofPresheafOfModules N U).IsSheaf := by
  intro _ι _V _hV W hWV hcov s hs
  exact existsUnique_gluing_of_isSheafPresheaf hN W hWV hcov s hs

end TopCat.Sheaf

namespace DCAG.AlgebraicGeometry.SchemeModuleGlue

variable {X Y : Scheme.{u}}

/-- For `f : Y ⟶ X` and an `𝒪_Y`-module `M`, the `𝒪_X(V)`-modules `M(f⁻¹(V))` for `V ⊆ U`. -/
def chartLocalPresheaf (f : Y ⟶ X) (M : Y.Modules) (U : X.Opens) :
    TopCat.Sheaf.OModuleLocalPresheaf X.ringCatSheaf.obj U :=
  .ofPresheafOfModules ((Scheme.Modules.pushforward f).obj M).val U

/-- The modules `M(f⁻¹(V))` for `V ⊆ U` satisfy the sheaf condition. -/
theorem isSheaf_chartLocalPresheaf (f : Y ⟶ X) (M : Y.Modules) (U : X.Opens) :
    (chartLocalPresheaf f M U).IsSheaf :=
  TopCat.Sheaf.isSheaf_ofPresheafOfModules
    (N := ((Scheme.Modules.pushforward f).obj M).val)
    ((Scheme.Modules.pushforward f).obj M).isSheaf U

variable {ι : Type u} {U : ι → X.Opens}

/-- The `𝒪_X`-module given by a glueing datum. -/
def gluedModules (D : TopCat.Sheaf.OModuleGlueData (X := X.toTopCat)
    X.ringCatSheaf.obj U) : X.Modules :=
  ⟨D.gluedPresheafOfModules, D.isSheaf_gluedPresheafOfModules⟩

/-- The sections over `V ⊆ U i` of the module given by a glueing datum are those of the `i`-th sheaf
of the datum. -/
def chartSectionsLinearEquiv
    (D : TopCat.Sheaf.OModuleGlueData (X := X.toTopCat) X.ringCatSheaf.obj U)
    (i : ι) {V : X.Opens} (hV : V ≤ U i) :
    (gluedModules D).val.obj (op V) ≃ₗ[X.ringCatSheaf.obj.obj (op V)] (D.sheaf i).obj V hV :=
  D.sectionsLinearEquiv i hV

end DCAG.AlgebraicGeometry.SchemeModuleGlue
