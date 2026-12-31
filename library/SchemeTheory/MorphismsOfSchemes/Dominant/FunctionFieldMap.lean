/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/FunctionFieldMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map of function fields of a dominant morphism

## Main definitions

* `AlgebraicGeometry.dominantFunctionFieldMap`: the map `R(S) ⟶ R(X)` of function fields for a
  dominant morphism `X ⟶ S` of integral schemes.

## Main results

* `AlgebraicGeometry.appLE_germToFunctionField_commutes`: it is compatible with the maps `Γ(S, U) ⟶
  Γ(X, V)`.

## References

* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The map `R(S) ⟶ R(X)` of function fields for a dominant morphism `X ⟶ S` of integral schemes. -/
@[ega "II 6.3.9", ega "II 6.4.9" "partial"]
noncomputable def dominantFunctionFieldMap {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegral X] [IsIntegral S] [IsDominant f] :
    S.functionField →+* X.functionField := by
  let hgen : f (genericPoint X) = genericPoint S :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  exact (hgen ▸ f.stalkMap (genericPoint X)).hom

/-- The transport of the map of stalks at `x` along `f x = z` is compatible with germs. -/
private theorem stalkMap_germ_transport
    {X S : Scheme.{u}} (f : X ⟶ S) (x : X) (U : S.Opens)
    {z : S} (h : f x = z) (hz : z ∈ U) (a : Γ(S, U)) :
    (h ▸ f.stalkMap x) (S.presheaf.germ U z hz a) =
      f.stalkMap x (S.presheaf.germ U (f x) (h.symm ▸ hz) a) := by
  cases h
  rfl

/-- Let `f : X ⟶ S` be a dominant morphism of integral schemes and `V ≤ f⁻¹U` nonempty opens. The
map `R(S) ⟶ R(X)` restricts to `Γ(S, U) ⟶ Γ(X, V)`. -/
theorem appLE_germToFunctionField_commutes
    {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    (x : X) (U : S.Opens) [Nonempty U] (hx : f x ∈ U)
    (V : X.Opens) [Nonempty V] (hy : x ∈ V)
    (hVU : V ≤ f ⁻¹ᵁ U) :
    RingHom.comp (X.germToFunctionField V).hom (f.appLE U V hVU).hom =
      RingHom.comp (dominantFunctionFieldMap f) (S.germToFunctionField U).hom := by
  have hηS : f (genericPoint X) = genericPoint S := genericPoint_eq_of_isDominant f
  have hηV : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.2).mpr (by simpa using ⟨x, hy⟩)
  have hηU : genericPoint S ∈ U :=
    ((genericPoint_spec S).mem_open_set_iff U.2).mpr (by simpa using ⟨f x, hx⟩)
  ext a
  dsimp [Scheme.germToFunctionField, dominantFunctionFieldMap]
  simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.coe_comp,
    Function.comp_apply, X.presheaf.germ_res_apply]
  rw [← Scheme.Hom.germ_stalkMap_apply (f := f) U (genericPoint X) (hηS.symm ▸ hηU)]
  exact (stalkMap_germ_transport f (genericPoint X) U hηS hηU a).symm

/-- Let `f : X ⟶ S` be a dominant morphism of integral schemes and `V ≤ f⁻¹U` nonempty opens. The
map `R(S) ⟶ R(X)` takes a function `s` on `U` to its pullback on `V`. -/
theorem dominantFunctionFieldMap_germToFunctionField_of_mem
    {X S : Scheme.{u}} (f : X ⟶ S) [IsIntegral X] [IsIntegral S] [IsDominant f]
    (x : X) (U : S.Opens) [Nonempty U] (hx : f x ∈ U)
    (V : X.Opens) [Nonempty V] (hy : x ∈ V)
    (hVU : V ≤ f ⁻¹ᵁ U) (s : Γ(S, U)) :
    dominantFunctionFieldMap f ((S.germToFunctionField U).hom s) =
      (X.germToFunctionField V).hom ((f.appLE U V hVU).hom s) :=
  (RingHom.congr_fun (appLE_germToFunctionField_commutes f x U hx V hy hVU) s).symm

end AlgebraicGeometry
