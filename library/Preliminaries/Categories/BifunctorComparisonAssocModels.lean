/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/BifunctorComparisonAssocModels.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.BifunctorComparisonConstraints

/-!
# Comparisons of bifunctors and associativity constraints on models

Let `P : C ⥤ D` be a functor and let `α : P(A(X, Y)) ⟶ B(P X, P Y)` be a comparison of bifunctors
with associativity constraints. Suppose that at three objects the values of `P`, `A` and `B` map to
models, on which the constraints and `α` are given by explicit morphisms. Then `α` is compatible
with the associativity constraints at these objects.

## Main definitions

* `CategoryTheory.AssocModelLaws`: the constraints on the models
* `CategoryTheory.AssocModelPairs`: the comparison on the models of `A(X, Y)` and `A(Y, Z)`
* `CategoryTheory.AssocModelTripleLeft`, `CategoryTheory.AssocModelTripleRight`: the comparison on
  the models of `A(A(X, Y), Z)` and `A(X, A(Y, Z))`
* `CategoryTheory.AssocModelLink`: the two models of the triple product

## Main results

* `CategoryTheory.bifunctor_comparison_assoc_of_bundles`: the comparison is compatible with the
  associativity constraints -/

@[expose] public section

open scoped CategoryTheory.Prod

namespace CategoryTheory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (P : C ⥤ D)
  (A : C × C ⥤ C) (B : D × D ⥤ D)

/-! ### The five bundles -/

/-- The associativity constraints of `A` and `B` are given on the models by `gA` and `gB`, and the
constraint of `B` is natural. -/
structure AssocModelLaws {X Y Z : C} {XY' YZ' XYZ' X_YZ' : C} {X' Y' Z' XY YZ XYZ X_YZ : D}
    (aA : A.obj (A.obj (X, Y), Z) ⟶ A.obj (X, A.obj (Y, Z)))
    (aB : B.obj (B.obj (X', Y'), Z') ⟶ B.obj (X', B.obj (Y', Z')))
    (aBP : B.obj (B.obj (P.obj X, P.obj Y), P.obj Z) ⟶
      B.obj (P.obj X, B.obj (P.obj Y, P.obj Z)))
    (nX : P.obj X ⟶ X') (nY : P.obj Y ⟶ Y') (nZ : P.obj Z ⟶ Z')
    (cA : A.obj (X, Y) ⟶ XY') (cA' : A.obj (Y, Z) ⟶ YZ')
    (cA'' : A.obj (XY', Z) ⟶ XYZ') (cA''' : A.obj (X, YZ') ⟶ X_YZ') (gA : XYZ' ⟶ X_YZ')
    (cXY : B.obj (X', Y') ⟶ XY) (cYZ : B.obj (Y', Z') ⟶ YZ)
    (cXYZ : B.obj (XY, Z') ⟶ XYZ) (cX_YZ : B.obj (X', YZ) ⟶ X_YZ) (gB : XYZ ⟶ X_YZ) :
    Prop where
  /-- The source models carry the source constraint to the re-bracketing `gA`. -/
  hA : A.map (cA ×ₘ 𝟙 Z) ≫ cA'' ≫ gA = aA ≫ A.map (𝟙 X ×ₘ cA') ≫ cA'''
  /-- The target models carry the target constraint to the re-bracketing `gB`. -/
  hB : B.map (cXY ×ₘ 𝟙 Z') ≫ cXYZ ≫ gB = aB ≫ B.map (𝟙 X' ×ₘ cYZ) ≫ cX_YZ
  /-- The target constraint is natural in all three variables. -/
  ha : B.map (B.map (nX ×ₘ nY) ×ₘ nZ) ≫ aB = aBP ≫ B.map (nX ×ₘ B.map (nY ×ₘ nZ))

/-- The comparison `α` at `(X, Y)` and at `(Y, Z)` is given on the models by `nXY` and `nYZ`. -/
structure AssocModelPairs (α : A ⋙ P ⟶ P.prod P ⋙ B) {X Y Z : C} {XY' YZ' : C}
    {X' Y' Z' XY YZ : D}
    (nX : P.obj X ⟶ X') (nY : P.obj Y ⟶ Y') (nZ : P.obj Z ⟶ Z')
    (cA : A.obj (X, Y) ⟶ XY') (cA' : A.obj (Y, Z) ⟶ YZ')
    (cXY : B.obj (X', Y') ⟶ XY) (cYZ : B.obj (Y', Z') ⟶ YZ)
    (nXY : P.obj XY' ⟶ XY) (nYZ : P.obj YZ' ⟶ YZ) : Prop where
  /-- `α` at `(X, Y)` is computed by the models. -/
  hXY : α.app (X, Y) ≫ B.map (nX ×ₘ nY) ≫ cXY = P.map cA ≫ nXY
  /-- `α` at `(Y, Z)` is computed by the models. -/
  hYZ : α.app (Y, Z) ≫ B.map (nY ×ₘ nZ) ≫ cYZ = P.map cA' ≫ nYZ

/-- The comparison `α` at `(XY', Z)` is given on the models by `nXYZ`. -/
structure AssocModelTripleLeft (α : A ⋙ P ⟶ P.prod P ⋙ B) {Z : C} {XY' XYZ' : C}
    {Z' XY XYZ : D}
    (nZ : P.obj Z ⟶ Z') (cA'' : A.obj (XY', Z) ⟶ XYZ') (cXYZ : B.obj (XY, Z') ⟶ XYZ)
    (nXY : P.obj XY' ⟶ XY) (nXYZ : P.obj XYZ' ⟶ XYZ) : Prop where
  /-- `α` at `(XY', Z)` is computed by the models. -/
  hXYZ : α.app (XY', Z) ≫ B.map (nXY ×ₘ nZ) ≫ cXYZ = P.map cA'' ≫ nXYZ

/-- The comparison `α` at `(X, YZ')` is given on the models by `nX_YZ`. -/
structure AssocModelTripleRight (α : A ⋙ P ⟶ P.prod P ⋙ B) {X : C} {YZ' X_YZ' : C}
    {X' YZ X_YZ : D}
    (nX : P.obj X ⟶ X') (cA''' : A.obj (X, YZ') ⟶ X_YZ') (cX_YZ : B.obj (X', YZ) ⟶ X_YZ)
    (nYZ : P.obj YZ' ⟶ YZ) (nX_YZ : P.obj X_YZ' ⟶ X_YZ) : Prop where
  /-- `α` at `(X, YZ')` is computed by the models. -/
  hX_YZ : α.app (X, YZ') ≫ B.map (nX ×ₘ nYZ) ≫ cX_YZ = P.map cA''' ≫ nX_YZ

/-- The maps `gA` and `gB` between the two models of the triple product are compatible with `nXYZ`
and `nX_YZ`. -/
structure AssocModelLink {XYZ' X_YZ' : C} {XYZ X_YZ : D} (gA : XYZ' ⟶ X_YZ') (gB : XYZ ⟶ X_YZ)
    (nXYZ : P.obj XYZ' ⟶ XYZ) (nX_YZ : P.obj X_YZ' ⟶ X_YZ) : Prop where
  /-- The two re-bracketings of the triple tensor product agree on the models. -/
  hg : nXYZ ≫ gB = P.map gA ≫ nX_YZ

/-! ### The chase, read off the bundles -/

variable {P A B}

/-- Let the constraints and the comparison `α` be given on models, and let the map from
`B(P X, B(P Y, P Z))` to its model be a monomorphism. Then `α` is compatible with the associativity
constraints. -/
lemma bifunctor_comparison_assoc_of_bundles {α : A ⋙ P ⟶ P.prod P ⋙ B} {X Y Z : C}
    {XY' YZ' XYZ' X_YZ' : C} {X' Y' Z' XY YZ XYZ X_YZ : D}
    {aA : A.obj (A.obj (X, Y), Z) ⟶ A.obj (X, A.obj (Y, Z))}
    {aB : B.obj (B.obj (X', Y'), Z') ⟶ B.obj (X', B.obj (Y', Z'))}
    {aBP : B.obj (B.obj (P.obj X, P.obj Y), P.obj Z) ⟶
      B.obj (P.obj X, B.obj (P.obj Y, P.obj Z))}
    {nX : P.obj X ⟶ X'} {nY : P.obj Y ⟶ Y'} {nZ : P.obj Z ⟶ Z'}
    {cA : A.obj (X, Y) ⟶ XY'} {cA' : A.obj (Y, Z) ⟶ YZ'}
    {cA'' : A.obj (XY', Z) ⟶ XYZ'} {cA''' : A.obj (X, YZ') ⟶ X_YZ'} {gA : XYZ' ⟶ X_YZ'}
    {cXY : B.obj (X', Y') ⟶ XY} {cYZ : B.obj (Y', Z') ⟶ YZ}
    {cXYZ : B.obj (XY, Z') ⟶ XYZ} {cX_YZ : B.obj (X', YZ) ⟶ X_YZ} {gB : XYZ ⟶ X_YZ}
    {nXY : P.obj XY' ⟶ XY} {nYZ : P.obj YZ' ⟶ YZ}
    {nXYZ : P.obj XYZ' ⟶ XYZ} {nX_YZ : P.obj X_YZ' ⟶ X_YZ}
    (hmono : Mono (B.map (nX ×ₘ (B.map (nY ×ₘ nZ) ≫ cYZ)) ≫ cX_YZ))
    (laws : AssocModelLaws P A B aA aB aBP nX nY nZ cA cA' cA'' cA''' gA cXY cYZ cXYZ cX_YZ gB)
    (pairs : AssocModelPairs P A B α nX nY nZ cA cA' cXY cYZ nXY nYZ)
    (left : AssocModelTripleLeft P A B α nZ cA'' cXYZ nXY nXYZ)
    (right : AssocModelTripleRight P A B α nX cA''' cX_YZ nYZ nX_YZ)
    (link : AssocModelLink P gA gB nXYZ nX_YZ) :
    α.app (A.obj (X, Y), Z) ≫ B.map (α.app (X, Y) ×ₘ 𝟙 (P.obj Z)) ≫ aBP =
      P.map aA ≫ α.app (X, A.obj (Y, Z)) ≫ B.map (𝟙 (P.obj X) ×ₘ α.app (Y, Z)) :=
  bifunctor_comparison_assoc_of_models A B α aA aB aBP hmono laws.hA laws.hB laws.ha
    pairs.hXY pairs.hYZ left.hXYZ right.hX_YZ link.hg

end CategoryTheory

end
