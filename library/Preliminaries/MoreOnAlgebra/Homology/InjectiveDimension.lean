/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/InjectiveDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Injective amplitude and injective dimension in a derived category

## Main definitions

* `DCAG.InjectiveDimension.HasInjectiveAmplitude`: an object of the derived category is represented
  by a complex of injective objects in the degrees `[a, b]`.
* `DCAG.InjectiveDimension.HasFiniteInjectiveDimension`: some interval `[a, b]` works.

## References

* [Stacks Project, Tag 0A5S](https://stacks.math.columbia.edu/tag/0A5S)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.InjectiveDimension

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- An object of the derived category has *injective amplitude in `[a, b]`* if it is isomorphic to
the image of a complex of injective objects that is zero outside the degrees `[a, b]`. -/
@[stacks 0A5S "injective amplitude", sga "6 I 5.7" "(i) definition"]
def HasInjectiveAmplitude (K : DerivedCategory C) (a b : ℤ) : Prop :=
  ∃ (I : CochainComplex C ℤ) (_ : I.IsStrictlyGE a) (_ : I.IsStrictlyLE b),
    (∀ i : ℤ, Injective (I.X i)) ∧ Nonempty (K ≅ DerivedCategory.Q.obj I)

/-- An object of the derived category has *finite injective dimension* if it has injective amplitude
in some interval `[a, b]`. -/
@[stacks 0A5S "finite injective dimension"]
def HasFiniteInjectiveDimension (K : DerivedCategory C) : Prop :=
  ∃ a b : ℤ, HasInjectiveAmplitude K a b

end DCAG.InjectiveDimension
