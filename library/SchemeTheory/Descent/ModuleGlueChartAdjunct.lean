/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ModuleGlueChartAdjunct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic

/-!
# The glued module and the pushforwards of its restrictions

Let `D` be a gluing datum of modules along open immersions `f i : Y i ⟶ S`.  The isomorphism between
the restriction of the glued module along `f i` and the `i`-th module of `D` corresponds to a
morphism from the glued module to the pushforward of the `i`-th module.  On sections over an open
contained in the image of `f i` it is the isomorphism of the gluing datum, and the transitions of
`D` relate these morphisms.

## Main definitions

* `DCAG.SheafOfModules.ModulesGlueData.chartAdjunct`: the morphism to the pushforward.

## Main results

* `…ModulesGlueData.restrictFunctor_map_chartAdjunct`: its restriction along `f i` is the given
  isomorphism.
* `…ModulesGlueData.trans_chartAdjunct`: compatibility with the transitions.

## References

* [Stacks Project, Tag 00AM](https://stacks.math.columbia.edu/tag/00AM)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafOfModules

open AlgebraicGeometry

variable {S : Scheme.{u}} {ι : Type u} {Y : ι → Scheme.{u}} {f : ∀ i, Y i ⟶ S}
  [∀ i, IsOpenImmersion (f i)]

namespace ModulesGlueData

/-- The morphism from the glued module to the pushforward of the `i`-th module which corresponds
to the isomorphism `chartIso` by adjunction. -/
noncomputable def chartAdjunct (D : ModulesGlueData S f) (i : ι) :
    D.glued ⟶ (Scheme.Modules.pushforward (f i)).obj (D.mod i) :=
  (Scheme.Modules.restrictAdjunction (f i)).homEquiv _ _ (D.chartIso i).hom

/-- The restriction of `chartAdjunct` along `f i`, followed by the counit of the adjunction, is
`chartIso`. -/
lemma restrictFunctor_map_chartAdjunct (D : ModulesGlueData S f) (i : ι) :
    (Scheme.Modules.restrictFunctor (f i)).map (D.chartAdjunct i) ≫
        ((Scheme.Modules.restrictFunctorAdjCounitIso (f i)).app (D.mod i)).hom =
      (D.chartIso i).hom :=
  (Adjunction.homEquiv_counit (adj := Scheme.Modules.restrictAdjunction (f i))
      (g := (Scheme.Modules.restrictAdjunction (f i)).homEquiv _ _
        (D.chartIso i).hom)).symm.trans (Equiv.symm_apply_apply _ _)

/-- On sections over an open contained in the image of `f i`, the morphism `chartAdjunct` is the
isomorphism `chartSectionsIso`. -/
lemma chartAdjunct_apply (D : ModulesGlueData S f) (i : ι) {V : S.Opens}
    (hV : V ≤ (f i).opensRange) (s : ToType (D.glued.val.obj (op V))) :
    (D.chartAdjunct i).app V s = (D.chartSectionsIso i hV).hom s := by
  have h4 : ∀ {A B : (Y i).Opens} (a : op A ⟶ op B) (b : op B ⟶ op A)
      (x : ToType ((D.mod i).val.obj (op A))),
      (D.mod i).val.map b ((D.mod i).val.map a x) = x := by
    intro A B a b x
    rw [← PresheafOfModules.map_comp_apply, show a ≫ b = 𝟙 _ from Subsingleton.elim _ _,
      (D.mod i).val.map_id]
    rfl
  have h1 : (D.chartAdjunct i).app V s
      = (D.mod i).val.map
          (eqToHom ((f i).preimage_image_eq ((f i) ⁻¹ᵁ V)).symm).op
          ((D.toOModuleGlueData.chartIso i ((f i).image_le_opensRange ((f i) ⁻¹ᵁ V))).hom
            (D.glued.val.map (homOfLE ((f i).image_preimage_le V)).op s)) := rfl
  have h3 : (D.toOModuleGlueData.chartIso i ((f i).image_le_opensRange ((f i) ⁻¹ᵁ V))).hom
        (D.glued.val.map (homOfLE ((f i).image_preimage_le V)).op s)
      = (D.mod i).val.map ((Opens.map (f i).base).map
          (homOfLE ((f i).image_preimage_le V))).op ((D.chartSectionsIso i hV).hom s) :=
    D.toOModuleGlueData.chartLinearEquiv_restrict i hV ((f i).image_preimage_le V) s
  rw [h1, h3]
  exact h4 _ _ _

/-- Over an open contained in the images of `f i` and `f j`, the transition of the gluing datum
carries the image of a section under the `i`-th `chartAdjunct` to its image under the `j`-th. -/
lemma trans_chartAdjunct (D : ModulesGlueData S f) (i j : ι) {V : S.Opens}
    (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange)
    (s : ToType (D.glued.val.obj (op V))) :
    D.trans i j hi hj ((D.chartAdjunct i).app V s) = (D.chartAdjunct j).app V s := by
  rw [D.chartAdjunct_apply i hi s, D.chartAdjunct_apply j hj s]
  exact D.toOModuleGlueData.trans_chartLinearEquiv i j hi hj s

end ModulesGlueData

end DCAG.SheafOfModules

end
