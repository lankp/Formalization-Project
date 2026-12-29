/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/PrincipalDivisorPushforward/StalkTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-!
# Transporting stalks, function fields and orders of vanishing

This file proves transport lemmas for stalks, function fields and orders of vanishing.

* The identification of a stalk at a point with the stalk at an equal point is compatible with
  germs, residue fields and the stalk map of a morphism, and Mathlib's
  `TopCat.Presheaf.stalkCongr` agrees with the `eqToHom` of the equality
  (`DCAG.Chow.eqToHom_stalkCongr`).
* A dominant morphism of integral schemes that is an isomorphism on local rings, an open immersion
  for instance, identifies the function fields and, where it preserves codimension, the orders of
  vanishing. The residue degree of a morphism is unchanged by precomposition or postcomposition
  with an open immersion.
* `Ring.ord`, `Ring.ordFrac` and `ordInt` are invariant under ring isomorphisms.

## Main results

* `DCAG.Chow.dominantFunctionFieldMap_comp` — the function-field map of a dominant morphism of
  integral schemes is functorial.

## References

* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 02JU](https://stacks.math.columbia.edu/tag/02JU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Order TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Stalks at equal points -/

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

/-- The stalk congruence of an equality of points of a scheme is the `eqToHom` of that
equality. -/
theorem stalkCongr_eq_eqToHom {X : Scheme.{u}} {x y : X} (h : x = y) :
    (X.presheaf.stalkCongr (.of_eq h)).hom = eqToHom (congrArg X.presheaf.stalk h) := by
  cases h
  rw [TopCat.Presheaf.stalkCongr_hom]
  simp

/-- Transporting the stalk map of a morphism along an equality of its target point is
precomposition with the stalk congruence. -/
theorem stalkMap_cast_target {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) {y : Y} (h : f.base x = y) :
    h ▸ f.stalkMap x =
      (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom ≫ f.stalkMap x := by
  cases h
  simp

/-- Transporting the stalk map of a morphism along an equality of its target point is
precomposition with the `eqToHom` of that equality. -/
theorem stalkMap_eqToHom_eq_cast {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y)
    (h : f.base x = y) :
    eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x = h ▸ f.stalkMap x := by
  cases h
  rfl

/-! ### Functoriality of the function-field map -/

/-- **Stacks 02JU.** The extension of function fields induced by a dominant morphism of integral
schemes is contravariantly functorial. -/
theorem dominantFunctionFieldMap_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsIntegral X] [IsIntegral Y] [IsIntegral Z] [IsDominant f] [IsDominant g] :
    dominantFunctionFieldMap (f ≫ g) =
      (dominantFunctionFieldMap f).comp (dominantFunctionFieldMap g) := by
  have hf : f.base (genericPoint X) = genericPoint Y :=
    ((tfae_isDominant_of_isIntegral f).out 1 2).mp (inferInstance : IsDominant f)
  have hg : g.base (genericPoint Y) = genericPoint Z :=
    ((tfae_isDominant_of_isIntegral g).out 1 2).mp (inferInstance : IsDominant g)
  have hfg : (f ≫ g).base (genericPoint X) = genericPoint Z := (congrArg g.base hf).trans hg
  have hcast :
      eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫
          eqToHom (congrArg Z.presheaf.stalk (congrArg g.base hf)) =
        eqToHom (congrArg Z.presheaf.stalk hg.symm) :=
    eqToHom_trans _ _
  set φf : Y.functionField →+* X.functionField :=
    (eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫ f.stalkMap (genericPoint X)).hom with hφf
  set φg : Z.functionField →+* Y.functionField :=
    (eqToHom (congrArg Z.presheaf.stalk hg.symm) ≫ g.stalkMap (genericPoint Y)).hom with hφg
  set φfg : Z.functionField →+* X.functionField :=
    (eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫ (f ≫ g).stalkMap (genericPoint X)).hom
    with hφfg
  have hNat := g.stalkMap_congr_point (f.base (genericPoint X)) (genericPoint Y) hf
  rw [stalkCongr_eq_eqToHom hf, stalkCongr_eq_eqToHom (congrArg g.base hf)] at hNat
  have hNat' : g.stalkMap (f.base (genericPoint X)) =
      eqToHom (congrArg Z.presheaf.stalk (congrArg g.base hf)) ≫
        g.stalkMap (genericPoint Y) ≫ eqToHom (congrArg Y.presheaf.stalk hf.symm) := by
    calc g.stalkMap (f.base (genericPoint X))
        = g.stalkMap (f.base (genericPoint X)) ≫
            (eqToHom (congrArg Y.presheaf.stalk hf) ≫
              eqToHom (congrArg Y.presheaf.stalk hf.symm)) := by simp
      _ = (eqToHom (congrArg Z.presheaf.stalk (congrArg g.base hf)) ≫
            g.stalkMap (genericPoint Y)) ≫ eqToHom (congrArg Y.presheaf.stalk hf.symm) := by
          rw [← Category.assoc, hNat]
  have hφ : φfg = φf.comp φg := by
    rw [hφfg, hφf, hφg]
    apply congrArg CommRingCat.Hom.hom
    calc eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫ (f ≫ g).stalkMap (genericPoint X)
        = eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫
            (g.stalkMap (f.base (genericPoint X)) ≫ f.stalkMap (genericPoint X)) :=
          congrArg (fun k ↦ eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫ k)
            (Scheme.Hom.stalkMap_comp f g (genericPoint X))
      _ = (eqToHom (congrArg Z.presheaf.stalk hg.symm) ≫ g.stalkMap (genericPoint Y)) ≫
            (eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫ f.stalkMap (genericPoint X)) := by
          rw [hNat']
          calc _ = (eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫
                    eqToHom (congrArg Z.presheaf.stalk (congrArg g.base hf))) ≫
                  g.stalkMap (genericPoint Y) ≫
                    eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫
                      f.stalkMap (genericPoint X) := by cat_disch
            _ = eqToHom (congrArg Z.presheaf.stalk hg.symm) ≫ g.stalkMap (genericPoint Y) ≫
                  eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫
                    f.stalkMap (genericPoint X) := by rw [hcast]
            _ = (eqToHom (congrArg Z.presheaf.stalk hg.symm) ≫ g.stalkMap (genericPoint Y)) ≫
                  (eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫
                    f.stalkMap (genericPoint X)) := by simp only [Category.assoc]
  have hcastMapF (a : Y.functionField) : dominantFunctionFieldMap f a = φf a := by
    rw [hφf]
    change (hf ▸ f.stalkMap (genericPoint X)).hom a = _
    rw [stalkMap_cast_target f (genericPoint X) hf, eqToHom_stalkCongr Y.presheaf hf.symm,
      stalkCongr_inv_hom Y.presheaf hf]
  have hcastMapG (a : Z.functionField) : dominantFunctionFieldMap g a = φg a := by
    rw [hφg]
    change (hg ▸ g.stalkMap (genericPoint Y)).hom a = _
    rw [stalkMap_cast_target g (genericPoint Y) hg, eqToHom_stalkCongr Z.presheaf hg.symm,
      stalkCongr_inv_hom Z.presheaf hg]
  have hcastMapFG (a : Z.functionField) : dominantFunctionFieldMap (f ≫ g) a = φfg a := by
    rw [hφfg]
    change (hfg ▸ (f ≫ g).stalkMap (genericPoint X)).hom a = _
    rw [stalkMap_cast_target (f ≫ g) (genericPoint X) hfg, stalkCongr_eq_eqToHom hfg.symm]
  ext a
  calc dominantFunctionFieldMap (f ≫ g) a = φfg a := hcastMapFG a
    _ = (φf.comp φg) a := DFunLike.congr_fun hφ a
    _ = (dominantFunctionFieldMap f).comp (dominantFunctionFieldMap g) a := by
        change φf (φg a) = dominantFunctionFieldMap f (dominantFunctionFieldMap g a)
        rw [← hcastMapG a, ← hcastMapF (dominantFunctionFieldMap g a)]

end DCAG.Chow

end
