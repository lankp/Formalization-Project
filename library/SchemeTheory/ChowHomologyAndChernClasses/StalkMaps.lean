/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/StalkTransport.lean
StacksFrontier/AlgebraicGeometry/Chow/RationalEquivalence/FlatPullbackPrincipalDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.Divisors.RegularImmersion.FlatAtDivisor
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap

/-!
# Stalk maps and maps of function fields

## Main results

* `DCAG.Chow.stalkCongr_eq_eqToHom`: the stalk congruence of an equality of points of a scheme is
  the `eqToHom` of that equality.
* `DCAG.Chow.stalkMap_cast_target`: transporting the stalk map of a morphism along an equality of
  its target point is precomposition with the stalk congruence.
* `DCAG.Chow.stalkMap_eqToHom_eq_cast`: transporting the stalk map of a morphism along an equality
  of its target point is precomposition with the `eqToHom` of that equality.
* `AlgebraicGeometry.IdealSheafData.ker_stalkMap_subschemeι_eq_stalk`: the kernel of the stalk map
  of the closed immersion of the subscheme cut out by an ideal sheaf is the stalk of that ideal
  sheaf.
* `DCAG.Chow.algebraMap_functionField_stalkMap`: the function-field map of a dominant morphism of
  integral schemes is compatible with the stalk maps: a germ at a point is carried to the germ of
  its image.
* `DCAG.Chow.dominantFunctionFieldMap_comp`: the extension of function fields induced by a dominant
  morphism of integral schemes is contravariantly functorial.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order TopologicalSpace

namespace DCAG.Chow

/-- The `eqToHom` of an equality of stalks is the inverse of Mathlib's stalk congruence. -/
theorem eqToHom_stalkCongr {X : TopCat} (F : TopCat.Presheaf CommRingCat X) {x y : X}
    (h : x = y) :
    eqToHom (congrArg F.stalk h) = (F.stalkCongr (Inseparable.of_eq h.symm)).inv := by
  cases h
  simp

/-- The inverse of the stalk congruence of an equality is the forward map of the reversed
equality. -/
theorem stalkCongr_inv_hom {T : TopCat.{u}} (F : T.Presheaf CommRingCat.{u}) {x y : T}
    (h : x = y) :
    (F.stalkCongr (Inseparable.of_eq h)).inv = (F.stalkCongr (Inseparable.of_eq h.symm)).hom := by
  cases h
  rfl

/-- The stalk congruence of an equality of points of a scheme is the `eqToHom` of that equality. -/
theorem stalkCongr_eq_eqToHom {X : Scheme.{u}} {x y : X} (h : x = y) :
    (X.presheaf.stalkCongr (.of_eq h)).hom = eqToHom (congrArg X.presheaf.stalk h) := by
  cases h
  rw [TopCat.Presheaf.stalkCongr_hom]
  simp

/-- Transporting the stalk map of a morphism along an equality of its target point is precomposition
with the stalk congruence. -/
theorem stalkMap_cast_target {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {y : Y} (h : f.base x = y) :
    h ▸ f.stalkMap x =
      (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ f.stalkMap x := by
  cases h
  simp

/-- Transporting the stalk map of a morphism along an equality of its target point is precomposition
with the `eqToHom` of that equality. -/
theorem stalkMap_eqToHom_eq_cast {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f.base x = y) :
    eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x = h ▸ f.stalkMap x := by
  cases h
  rfl

/-- The extension of function fields induced by a dominant morphism sends the germ of a function to
the germ of its pullback. -/
theorem dominantFunctionFieldMap_germ {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegral X] [IsIntegral Y]
    [IsDominant f] (U : Y.Opens) (hY : genericPoint Y ∈ U) (hX : f.base (genericPoint X) ∈ U)
    (s : Γ(Y, U)) :
    dominantFunctionFieldMap f (Y.presheaf.germ U (genericPoint Y) hY s) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hX (f.app U s) := by
  have key (y : Y) (h : f.base (genericPoint X) = y) (hy : y ∈ U) :
      (h ▸ f.stalkMap (genericPoint X)).hom (Y.presheaf.germ U y hy s) =
        X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hX (f.app U s) := by
    cases h
    exact Scheme.Hom.germ_stalkMap_apply f U _ hy s
  exact key _ _ hY

/-- The extension of function fields induced by a dominant morphism of integral schemes is
contravariantly functorial. -/
theorem dominantFunctionFieldMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsDominant f] [IsDominant g] :
    dominantFunctionFieldMap (f ≫ g) =
      (dominantFunctionFieldMap f).comp (dominantFunctionFieldMap g) := by
  have hf : f.base (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hg : g.base (genericPoint Y) = genericPoint Z :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  ext a
  obtain ⟨U, hZ, s, rfl⟩ := Z.presheaf.exists_germ_eq a
  have hY : g.base (genericPoint Y) ∈ U := hg ▸ hZ
  have hX : f.base (genericPoint X) ∈ g ⁻¹ᵁ U := show _ ∈ _ from hf ▸ hY
  rw [RingHom.comp_apply, dominantFunctionFieldMap_germ g U hZ hY,
    dominantFunctionFieldMap_germ f (g ⁻¹ᵁ U) hY hX, dominantFunctionFieldMap_germ (f ≫ g) U hZ hX]
  rfl

end DCAG.Chow

namespace AlgebraicGeometry.IdealSheafData

/-- The kernel of the stalk map of the closed immersion of the subscheme cut out by an ideal sheaf
is the stalk of that ideal sheaf. -/
theorem ker_stalkMap_subschemeι_eq_stalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (ξ : I.subscheme) :
    RingHom.ker (I.subschemeι.stalkMap ξ).hom = stalk I (I.subschemeι.base ξ) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hξU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (I.subschemeι.base ξ)) isOpen_univ
  rw [← stalk_ker_eq_of_affine_target I.subschemeι ξ U hU hξU, I.ker_subschemeι]

end AlgebraicGeometry.IdealSheafData

namespace DCAG.Chow

/-- The function-field map of a dominant morphism of integral schemes is compatible with the stalk
maps: a germ at a point is carried to the germ of its image. -/
theorem algebraMap_functionField_stalkMap {T Y : Scheme.{u}} [IsIntegral T] [IsIntegral Y]
    (h : T ⟶ Y) [IsDominant h] (z : T) (v : Y.presheaf.stalk (h.base z)) :
    algebraMap (T.presheaf.stalk z) T.functionField ((h.stalkMap z).hom v) =
      dominantFunctionFieldMap h
        (algebraMap (Y.presheaf.stalk (h.base z)) Y.functionField v) := by
  have hgen : h.base (genericPoint T) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral h).out 1 2).mp (inferInstance : IsDominant h)
  have hsp : genericPoint T ⤳ z := genericPoint_specializes z
  have hspY : h.base (genericPoint T) ⤳ h.base z := h.base.hom.map_specializes hsp
  have hcongr : Y.presheaf.stalkSpecializes (genericPoint_specializes (h.base z)) ≫
      eqToHom (congrArg Y.presheaf.stalk hgen.symm) =
      Y.presheaf.stalkSpecializes hspY := by
    rw [← stalkCongr_eq_eqToHom hgen.symm, TopCat.Presheaf.stalkCongr_hom]
    exact Y.presheaf.stalkSpecializes_comp _ _
  have hnat := Scheme.Hom.stalkSpecializes_stalkMap h (genericPoint T) z hsp
  have hmor : h.stalkMap z ≫ T.presheaf.stalkSpecializes hsp =
      Y.presheaf.stalkSpecializes (genericPoint_specializes (h.base z)) ≫
        eqToHom (congrArg Y.presheaf.stalk hgen.symm) ≫ h.stalkMap (genericPoint T) := by
    rw [← hnat, ← Category.assoc, hcongr]
  have hfield : dominantFunctionFieldMap h =
      (eqToHom (congrArg Y.presheaf.stalk hgen.symm) ≫ h.stalkMap (genericPoint T)).hom := by
    rw [dominantFunctionFieldMap, stalkMap_eqToHom_eq_cast h (genericPoint T) _ hgen]
  rw [hfield]
  exact congrArg (fun m : Y.presheaf.stalk (h.base z) ⟶ T.functionField ↦ m.hom v) hmor

end DCAG.Chow
