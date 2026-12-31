/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChartTransNonNested/Model.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.Basic

/-!
# Glueing sheaves of modules through local models

Let `Uᵢ` be opens of a scheme `X`, each with a morphism from a scheme and a sheaf of modules on it.
Over the members `L k` of a family of opens which refines the `Uᵢ` and their intersections, let
these modules be identified with a presheaf of modules that depends only on `k`, compatibly for `L k
≤ L k'`. Then they glue to a sheaf of modules on `X`.

## Main definitions

* `ModelData`: a family of schemes over `X` with sheaves of modules, together with a refinement of
  the opens `Uᵢ` and an identification of these modules with one presheaf of modules over each
  member of the refinement.
* `toRefinementData`: the isomorphisms between pairs of modules over the refinement given by `loc`.
* `toChartGlueData`: the glueing datum for the family of modules.
* `glued`: the sheaf of modules on `X` obtained by glueing.
* `chartIso`: the restriction of the glued sheaf along the `i`-th open immersion is the `i`-th
  module.

## Main results

* `trans_app_of_le`: over an open contained in a member of the refinement, the isomorphism between
  two of the modules is the composite of their identifications with the model.

## References

* [Stacks Project, Tag 00AN](https://stacks.math.columbia.edu/tag/00AN)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ChartTransNonNested

/-- A family of schemes over `X` with sheaves of modules, together with a refinement of the opens
`Uᵢ` and an identification of these modules with one presheaf of modules over each member of the
refinement. -/
structure ModelData (X : Scheme.{u}) {ι : Type u} (U : ι → X.Opens) where
  /-- The `i`-th chart. -/
  chart (i : ι) : Scheme.{u}
  /-- The morphism from the `i`-th chart to `X`. -/
  hom (i : ι) : chart i ⟶ X
  /-- The sheaf of modules carried by the `i`-th chart. -/
  sheaf (i : ι) : (chart i).Modules
  /-- The index type of the refinement. -/
  κ : Type u
  /-- The refinement: a family of opens of `X`. -/
  L : κ → X.Opens
  /-- Each chart open is covered by the members of the refinement contained in it. -/
  isRefinedBy_chartOpen (i : ι) : IsRefinedBy L (U i)
  /-- So is the meet of any two members of the refinement. -/
  isRefinedBy_inf (k k' : κ) : IsRefinedBy L (L k ⊓ L k')
  /-- The local model over a member of the refinement. -/
  model (k : κ) : PresheafOfModules.{u} X.ringCatSheaf.obj
  /-- The identification of the `i`-th chart module with the model over a member of the refinement
  lying below `U i`. For the twists on a relative Proj this is Tag 01NO's comparison for the
  nested pair of affine opens. -/
  cmp (k : κ) (i : ι) (hi : L k ≤ U i) :
    TopCat.Sheaf.LocalModuleEquiv (pushforwardVal (hom i) (sheaf i)) (model k) (L k)
  /-- The transition between the models of a nested pair of members of the refinement. -/
  modelTrans (k k' : κ) (hkk' : L k ≤ L k') :
    TopCat.Sheaf.LocalModuleEquiv (model k') (model k) (L k)
  /-- The cocycle for a nested chain: the identification of a chart module with the model over
  the smaller member is its identification with the model over the larger one followed by the
  model transition. -/
  cmp_modelTrans (k k' : κ) (hkk' : L k ≤ L k') (i : ι) (hi : L k' ≤ U i)
    (V : X.Opens) (hV : V ≤ L k) (s : (pushforwardVal (hom i) (sheaf i)).obj (op V)) :
    (modelTrans k k' hkk').app V hV ((cmp k' i hi).app V (hV.trans hkk') s)
      = (cmp k i (hkk'.trans hi)).app V hV s

namespace ModelData

variable {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} (D : ModelData X U)

/-- The isomorphism between two of the modules over a member of the refinement, through the model.
-/
noncomputable def loc (k : D.κ) (i j : ι) (hi : D.L k ≤ U i) (hj : D.L k ≤ U j) :
    TopCat.Sheaf.LocalModuleEquiv (pushforwardVal (D.hom i) (D.sheaf i))
      (pushforwardVal (D.hom j) (D.sheaf j)) (D.L k) :=
  (D.cmp k i hi).trans (D.cmp k j hj).symm

/-- The isomorphism `loc k i j` on sections is the identification of the `i`-th module with the
model followed by the inverse of that of the `j`-th. -/
@[simp]
theorem loc_app (k : D.κ) (i j : ι) (hi : D.L k ≤ U i) (hj : D.L k ≤ U j) (V : X.Opens)
    (hV : V ≤ D.L k) (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    (D.loc k i j hi hj).app V hV s = ((D.cmp k j hj).app V hV).symm ((D.cmp k i hi).app V hV s) :=
  rfl

/-- The isomorphisms over one member of the refinement satisfy the cocycle condition. -/
theorem loc_comp (k : D.κ) (i j l : ι) (hi : D.L k ≤ U i) (hj : D.L k ≤ U j)
    (hl : D.L k ≤ U l) (V : X.Opens) (hV : V ≤ D.L k)
    (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    (D.loc k j l hj hl).app V hV ((D.loc k i j hi hj).app V hV s)
      = (D.loc k i l hi hl).app V hV s :=
  by simp

/-- The isomorphism over a smaller member of the refinement is the restriction of the one over a
larger member. -/
theorem loc_mono (k k' : D.κ) (i j : ι) (hkk' : D.L k ≤ D.L k') (hi : D.L k' ≤ U i)
    (hj : D.L k' ≤ U j) (V : X.Opens) (hV : V ≤ D.L k)
    (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    (D.loc k i j (hkk'.trans hi) (hkk'.trans hj)).app V hV s
      = (D.loc k' i j hi hj).app V (hV.trans hkk') s := by
  simp only [loc_app]
  rw [LinearEquiv.symm_apply_eq, ← D.cmp_modelTrans k k' hkk' i hi V hV s,
    ← D.cmp_modelTrans k k' hkk' j hj V hV, LinearEquiv.apply_symm_apply]

/-- The isomorphisms between pairs of modules over the refinement given by `loc`. -/
noncomputable def toRefinementData : RefinementData X U where
  chart := D.chart
  hom := D.hom
  sheaf := D.sheaf
  κ := D.κ
  L := D.L
  isRefinedBy_chartOpen := D.isRefinedBy_chartOpen
  isRefinedBy_inf := D.isRefinedBy_inf
  loc := D.loc
  loc_comp := D.loc_comp
  loc_mono := D.loc_mono

/-- The isomorphism between the sections of two of the modules over an open `V ≤ Uᵢ ⊓ Uⱼ`. -/
noncomputable def trans (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) :
    (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V) ≃ₗ[X.ringCatSheaf.obj.obj (op V)]
      (pushforwardVal (D.hom j) (D.sheaf j)).obj (op V) :=
  D.toRefinementData.trans i j hi hj

/-- Over an open contained in a member of the refinement, the isomorphism between two of the modules
is the composite of their identifications with the model. -/
theorem trans_app_of_le (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (k : D.κ) (hk : D.L k ≤ U i ⊓ U j) (hV : V ≤ D.L k)
    (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    D.trans i j hi hj s
      = ((D.cmp k j (hk.trans inf_le_right)).app V hV).symm
          ((D.cmp k i (hk.trans inf_le_left)).app V hV s) :=
  D.toRefinementData.trans_app_of_le i j hi hj k hk hV s

/-- The isomorphism between two of the modules commutes with restriction. -/
theorem trans_map (i j : ι) {V W : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j) (hWV : W ≤ V)
    (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    D.trans i j (hWV.trans hi) (hWV.trans hj)
        ((pushforwardVal (D.hom i) (D.sheaf i)).resLE hWV s)
      = (pushforwardVal (D.hom j) (D.sheaf j)).resLE hWV (D.trans i j hi hj s) :=
  D.toRefinementData.trans_map i j hi hj hWV s

/-- The glueing datum for the family of modules. -/
noncomputable def toChartGlueData : SchemeModuleGlue.ChartGlueData X U :=
  D.toRefinementData.toChartGlueData

/-- The isomorphisms of the glueing datum are the isomorphisms `trans`. -/
@[simp]
theorem toChartGlueData_trans (i j : ι) {V : X.Opens} (hi : V ≤ U i) (hj : V ≤ U j)
    (s : (pushforwardVal (D.hom i) (D.sheaf i)).obj (op V)) :
    D.toChartGlueData.trans i j hi hj s = D.trans i j hi hj s := rfl

/-- The sheaf of modules on `X` obtained by glueing. -/
noncomputable def glued : X.Modules :=
  D.toChartGlueData.glued

/-- The restriction of the glued sheaf along the `i`-th open immersion is the `i`-th module. -/
noncomputable def chartIso (i : ι) [hom_isOpenImmersion : IsOpenImmersion (D.hom i)]
    (hi : D.hom i ''ᵁ (⊤ : (D.chart i).Opens) ≤ U i) :
    Scheme.Modules.restrict D.glued (D.hom i) ≅ D.sheaf i :=
  SchemeModuleGlue.chartIso D.toChartGlueData i
    (hom_isOpenImmersion := hom_isOpenImmersion) hi

end ModelData

end DCAG.AlgebraicGeometry.ChartTransNonNested

end
