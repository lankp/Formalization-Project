/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Defs
public import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationCancellation

/-!
# Morphisms of normal models

A morphism of models of a scheme `X` is proper, and birational if `X` is integral.  A
normal integral scheme is a model of itself.

## Main definitions

* `AlgebraicGeometry.NormalModel.self`: a normal integral scheme as a model of itself.

## Main results

* `AlgebraicGeometry.NormalModel.isBirational_scheme`: a morphism of models is birational.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.symm`: being a birational transform is a
  symmetric relation.
* `AlgebraicGeometry.NormalModel.localSubring_injective`: over a separated integral scheme, a point
  of a model is determined by its local ring in the function field.
* `AlgebraicGeometry.NormalModel.IsBirationalTransform.unique'`: a prime divisor has at most one
  birational transform on another model.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definitions 10.3
  and 10.7 and Lemma 10.9 (1).

## Tags

normal model, birational morphism, birational transform
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}}

/-- The structure morphism of a model is birational. -/
theorem isBirational (V : NormalModel X) : IsBirational V.ρ := V.property.2.2.2

@[reassoc]
theorem Hom.scheme_ρ {V' V : NormalModel X} (ψ : V' ⟶ V) : Hom.scheme ψ ≫ V.ρ = V'.ρ :=
  Over.w ψ.hom

/-- A morphism of models is proper. -/
instance {V' V : NormalModel X} (ψ : V' ⟶ V) : IsProper (Hom.scheme ψ) := by
  have : IsProper (Hom.scheme ψ ≫ V.ρ) := by
    rw [Hom.scheme_ρ]
    infer_instance
  exact .of_comp _ V.ρ

@[simp]
theorem coe_center (V : NormalModel X) (y : V.scheme) : (V.center y : Set X) = closure {V.ρ y} :=
  rfl

variable (X) in
theorem isNormalModel_id [IsNormal X] [IsIntegral X] : isNormalModel X (Over.mk (𝟙 X)) :=
  ⟨‹_›, ‹_›, inferInstanceAs (IsProper (𝟙 X)), Stacks.Chow.isBirational_id X⟩

variable (X) in
/-- `X` is a model of itself if it is normal and integral. -/
def self [IsNormal X] [IsIntegral X] : NormalModel X := ⟨Over.mk (𝟙 X), isNormalModel_id X⟩

section Integral

variable [IsIntegral X]

/-- A morphism of models is birational. -/
theorem isBirational_scheme {V' V : NormalModel X} (ψ : V' ⟶ V) : IsBirational (Hom.scheme ψ) :=
  isBirational_of_comp_of_isIntegral _ V.ρ (by rw [Hom.scheme_ρ]; exact V'.isBirational)
    V.isBirational

/-- A morphism of models is dominant. -/
instance {V' V : NormalModel X} (ψ : V' ⟶ V) : IsDominant (Hom.scheme ψ) :=
  (isBirational_scheme ψ).isDominant

/-- Being a birational transform is a symmetric relation. -/
theorem IsBirationalTransform.symm {V V' : NormalModel X} {y : V.scheme} {y' : V'.scheme}
    (h : IsBirationalTransform y y') : IsBirationalTransform y' y :=
  ⟨h.coheight_eq_one', h.coheight_eq_one, h.localSubring_eq.symm⟩

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (1), the first claim: two points of a model with
the same local ring in the function field of `X` are equal.

Source statement: "Two prime divisors of $V$ with the same local ring in $K$ are equal."

The points need not have codimension one, and `X` is any separated integral scheme. -/
@[paper Lan26m "lem:klt-models-transforms-unique" "(local rings)"]
theorem localSubring_injective [X.IsSeparated] (V : NormalModel X) :
    Function.Injective V.localSubring :=
  Scheme.Hom.localSubring_injective V.isBirational

/-- A prime divisor is the birational transform of at most one prime divisor of `V`. -/
theorem IsBirationalTransform.unique [X.IsSeparated] {V V' : NormalModel X} {y z : V.scheme}
    {y' : V'.scheme} (hy : IsBirationalTransform y y') (hz : IsBirationalTransform z y') : y = z :=
  V.localSubring_injective (hy.localSubring_eq.trans hz.localSubring_eq.symm)

/-- A prime divisor has at most one birational transform on `V'`. -/
theorem IsBirationalTransform.unique' [X.IsSeparated] {V V' : NormalModel X} {y : V.scheme}
    {y' z' : V'.scheme} (hy : IsBirationalTransform y y') (hz : IsBirationalTransform y z') :
    y' = z' :=
  hy.symm.unique hz.symm

end Integral

end AlgebraicGeometry.NormalModel
