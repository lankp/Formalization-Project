/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/FiberedInGroupoids.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; the docstrings.
-/
module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Categories fibred in groupoids

## Main definitions

* `CategoryTheory.Functor.IsFiberedInGroupoids`: the functor `p : 𝒮 ⥤ 𝒞` makes `𝒮` a category fibred
  in groupoids over `𝒞`.

## References

* [Stacks Project, Tag 003S](https://stacks.math.columbia.edu/tag/003S)
-/

@[expose] public section

namespace CategoryTheory.Functor

/-- A functor `p : 𝒮 ⥤ 𝒞` is fibred in groupoids if every morphism of `𝒞` lifts to a morphism with a
given target, and a morphism of `𝒮` factors through another with the same target, in a unique way,
over each factorization of its image. -/
@[stacks 003S,
  stacks 003T "Both conditions: `exists_lift` is (1), the existence of a lift with prescribed
target of every base morphism; `unique_lift` is (2), the unique fill-in `χ` with `p.map χ = f`
and `χ ≫ φ = ψ`."]
structure IsFiberedInGroupoids {𝒮 𝒞 : Type*} [Category 𝒮] [Category 𝒞]
    (p : 𝒮 ⥤ 𝒞) : Prop where
  /-- Every morphism `f : V ⟶ U` lifts to a morphism with target a given object `x` over `U`. -/
  exists_lift : ∀ {V U : 𝒞} (f : V ⟶ U) (x : 𝒮), p.obj x = U →
    ∃ (y : 𝒮) (φ : y ⟶ x), p.IsHomLift f φ
  /-- For morphisms `φ : y ⟶ x`, `ψ : z ⟶ x` and a factorization `f ≫ p.map φ = p.map ψ`, there is a
unique `χ : z ⟶ y` over `f` with `χ ≫ φ = ψ`. -/
  unique_lift : ∀ {x y z : 𝒮} (φ : y ⟶ x) (ψ : z ⟶ x) (f : p.obj z ⟶ p.obj y),
    f ≫ p.map φ = p.map ψ → ∃! χ : z ⟶ y, p.map χ = f ∧ χ ≫ φ = ψ

end CategoryTheory.Functor
