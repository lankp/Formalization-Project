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
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_germ`: the germ of a function goes to the germ of
  its pullback.
* `AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp`: functoriality.
* `AlgebraicGeometry.Scheme.functionFieldMap_algebraMap`: compatibility with the local rings.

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

/-- The map of function fields is the stalk map at the generic point of `X`, after the isomorphism
from the stalk of `Y` at the generic point to that at its equal `f (genericPoint X)`. -/
theorem Scheme.Hom.functionFieldMap_eq_stalkCongr_comp (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] :
    f.functionFieldMap =
      (Y.presheaf.stalkCongr (.of_eq (genericPoint_eq_of_isDominant f).symm)).hom ≫
        f.stalkMap (genericPoint X) :=
  rfl

/-- The map of function fields sends the germ of a function to the germ of its pullback. -/
theorem Scheme.Hom.functionFieldMap_germ (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y] [IsDominant f]
    (U : Y.Opens) (hY : genericPoint Y ∈ U) (hX : genericPoint X ∈ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    f.functionFieldMap (Y.presheaf.germ U (genericPoint Y) hY s) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hX (f.app U s) := by
  rw [Scheme.Hom.app_eq_appLE]
  exact congr($(f.germ_functionFieldMap le_rfl hY hX) s)

/-- The map of function fields is contravariantly functorial. -/
theorem Scheme.Hom.functionFieldMap_comp {Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIntegral X]
    [IsIntegral Y] [IsIntegral Z] [IsDominant f] [IsDominant g] :
    (f ≫ g).functionFieldMap = g.functionFieldMap ≫ f.functionFieldMap := by
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
  obtain ⟨U, hZ, s, rfl⟩ := Z.presheaf.exists_germ_eq a
  have hY : g (genericPoint Y) ∈ U := (genericPoint_eq_of_isDominant g).symm ▸ hZ
  have hX : f (genericPoint X) ∈ g ⁻¹ᵁ U := (genericPoint_eq_of_isDominant f).symm ▸ hY
  exact (functionFieldMap_germ (f ≫ g) U hZ hX s).trans
    ((congrArg f.functionFieldMap (functionFieldMap_germ g U hZ hY s)).trans
      (functionFieldMap_germ f (g ⁻¹ᵁ U) hY hX _)).symm

/-- The map of function fields is compatible with the maps of local rings. -/
theorem Scheme.functionFieldMap_algebraMap (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] (x : X) (r : Y.presheaf.stalk (f x)) :
    f.functionFieldMap (algebraMap (Y.presheaf.stalk (f x)) Y.functionField r) =
      algebraMap (X.presheaf.stalk x) X.functionField (f.stalkMap x r) := by
  have h : Y.presheaf.stalkSpecializes ((genericPoint_spec Y).specializes trivial) ≫
      f.functionFieldMap = f.stalkMap x ≫
        X.presheaf.stalkSpecializes ((genericPoint_spec X).specializes trivial) := by
    rw [Scheme.Hom.functionFieldMap, TopCat.Presheaf.stalkSpecializes_comp_assoc,
      Scheme.Hom.stalkSpecializes_stalkMap]
  exact congr($h r)

end AlgebraicGeometry

end
