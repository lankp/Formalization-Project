/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/ModificationCancellation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.Birational.ClosedDenseOpenIso
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic

/-!
# Birational morphisms of integral schemes

## Main results

* `AlgebraicGeometry.isBirational_of_bijective_functionFieldMap`: a dominant morphism of integral
  schemes is birational if it is an isomorphism on function fields.
* `AlgebraicGeometry.isBirational_of_comp_of_isIntegral`: if `Z ⟶ Y ⟶ S` and `Y ⟶ S` are birational
  with `Y` and `S` integral, then `Z ⟶ Y` is birational.

## References

* [Stacks Project, Tag 01RO](https://stacks.math.columbia.edu/tag/01RO)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A dominant morphism of integral schemes is birational if it is an isomorphism on function
fields. -/
theorem isBirational_of_bijective_functionFieldMap {X Y : Scheme.{u}} [IsIntegral X]
    [IsIntegral Y] (f : X ⟶ Y) [IsDominant f] (hff : Function.Bijective f.functionFieldMap.hom) :
    IsBirational f := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · simpa only [genericPoints_eq_singleton] using
      Set.bijOn_singleton.mpr (genericPoint_eq_of_isDominant f)
  · obtain rfl : x = genericPoint X := by
      simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hx
    rw [ConcreteCategory.isIso_iff_bijective]
    let e := Y.presheaf.stalkCongr
      (Inseparable.of_eq (genericPoint_eq_of_isDominant f).symm)
    rw [← Iso.inv_hom_id_assoc e (f.stalkMap (genericPoint X))]
    exact hff.comp (ConcreteCategory.bijective_of_isIso e.inv)

/-- Let `q : Z ⟶ Y` and `g : Y ⟶ S` be morphisms with `Y` and `S` integral. If `g` and `q ≫ g` are
birational, then so is `q`. -/
theorem isBirational_of_comp_of_isIntegral {Z Y S : Scheme.{u}} [IsIntegral Y] [IsIntegral S]
    (q : Z ⟶ Y) (g : Y ⟶ S) (hqg : IsBirational (q ≫ g)) (hg : IsBirational g) :
    IsBirational q := by
  have fin (X : Scheme.{u}) [IsIntegral X] : Finite (irreducibleComponents X) := by
    rw [irreducibleComponents_eq_singleton (X := X)]
    infer_instance
  have := fin Y
  have := fin S
  exact isBirational_of_comp_of_isBirational q g hqg hg
    (preimage_genericPoints_eq_genericPoints_of_isBirational g hg)

end AlgebraicGeometry
