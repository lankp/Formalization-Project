/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/EffectiveDescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.PullbackSquare

/-!
# Effective descent data for schemes

A scheme over `S` has a trivial descent datum for `𝟙 S`; its pullback along `f : X ⟶ S` is the
canonical descent datum for `f`. A descent datum is effective if it is isomorphic to a canonical
one.

## Main definitions

* `AlgebraicGeometry.DescentData.trivialFunctor`: the functor to trivial descent data.
* `AlgebraicGeometry.DescentData.canonicalFunctor`: the functor to canonical descent data for `f`.
* `AlgebraicGeometry.DescentData.IsEffective`: effective descent data.

## References

* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.DescentData

open CategoryTheory Limits

/-- The functor sending a scheme over `S` to its trivial descent datum relative to the
singleton family consisting of `𝟙 S`. -/
@[stacks 023Z "part (1)", implicit_reducible]
def trivialFunctor (S : Scheme.{u}) :
    Over S ⥤ DescentData (S := S) (X := fun _ : Unit ↦ S) (fun _ ↦ 𝟙 S) where
  obj U :=
    { obj := fun _ ↦ U
      gluing := fun _ _ ↦ Over.isoMk (prod.braiding _ _) (by
        apply prod.hom_ext <;> apply Over.mkIdTerminal.hom_ext)
      cocycle := by
        intros
        apply prod.hom_ext
        · apply prod.hom_ext <;> apply Over.mkIdTerminal.hom_ext
        · simp [prodMapLastTwo, prodMapFirstThird] }
  map g :=
    { hom := fun _ ↦ g
      comm := by intros; simp }
  map_id U := by ext; simp
  map_comp g h := by ext; simp

/-- The functor sending a scheme over `S` to its canonical descent datum relative to
`f : X ⟶ S`, obtained by pulling back its trivial descent datum. -/
@[stacks 023Z "part (2)", implicit_reducible]
def canonicalFunctor {S X : Scheme.{u}} (f : X ⟶ S) :
    Over S ⥤ DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ f) :=
  trivialFunctor S ⋙ (pullbackFunctor (𝟙 S) f (𝟙 S) f (by simp)).functor

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- A descent datum relative to `f : X ⟶ S` is effective if it is isomorphic to the
canonical descent datum of a scheme over `S`. -/
@[stacks 023Z "part (3)"]
abbrev IsEffective
    (D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ f)) : Prop :=
  (canonicalFunctor f).essImage D

end AlgebraicGeometry.DescentData
