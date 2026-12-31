/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/DimensionFormula/FunctionField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The map of function fields of a dominant morphism

A dominant morphism `f : X ⟶ Y` of integral schemes carries the generic point of `X` to that of `Y`,
so that its stalk map there is a map of function fields `R(Y) → R(X)`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.functionFieldMap`: the map `R(Y) → R(X)`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.germ_functionFieldMap`,
  `AlgebraicGeometry.Scheme.Hom.functionFieldMap_germToFunctionField`: its value at the image of a
  section over an open of `Y`.

## References

* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The image of the generic point of `X` under a dominant morphism of integral schemes
specializes to the generic point of `Y` — indeed equals it. -/
lemma specializes_genericPoint_of_isDominant (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : f (genericPoint X) ⤳ genericPoint Y := by
  rw [genericPoint_eq_of_isDominant f]

/-- The map `R(Y) → R(X)` on function fields induced by a dominant morphism of integral
schemes. -/
@[ega "I 8.2.7", ega "II 6.3.9", ega "II 6.4.9" "partial"]
noncomputable def Scheme.Hom.functionFieldMap (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_genericPoint_of_isDominant f) ≫
    f.stalkMap (genericPoint X)

/-- `functionFieldMap` computes on germs at the generic point. -/
@[reassoc]
lemma Scheme.Hom.germ_functionFieldMap (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] {U : Y.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U)
    (hU : genericPoint Y ∈ U) (hV : genericPoint X ∈ V) :
    Y.presheaf.germ U (genericPoint Y) hU ≫ f.functionFieldMap =
      f.appLE U V hVU ≫ X.presheaf.germ V (genericPoint X) hV := by
  rw [Scheme.Hom.functionFieldMap, ← Category.assoc, Y.presheaf.germ_stalkSpecializes,
    f.germ_stalkMap, Scheme.Hom.appLE, Category.assoc, X.presheaf.germ_res]

/-- `functionFieldMap` is compatible with the maps from section rings into the function
fields. -/
lemma Scheme.Hom.functionFieldMap_germToFunctionField (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] {U : Y.Opens} {V : X.Opens} (hVU : V ≤ f ⁻¹ᵁ U) [Nonempty U] [Nonempty V]
    (a : Γ(Y, U)) :
    f.functionFieldMap (Y.germToFunctionField U a) =
      X.germToFunctionField V (f.appLE U V hVU a) :=
  congr($(f.germ_functionFieldMap hVU _ _) a)

end AlgebraicGeometry

end
