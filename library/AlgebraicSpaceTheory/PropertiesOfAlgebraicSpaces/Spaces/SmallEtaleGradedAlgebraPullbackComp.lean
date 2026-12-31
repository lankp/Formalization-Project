/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleGradedAlgebraPullbackComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GradedAlgebraPushforwardTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushforwardCompEssentiallySmall

/-!
# Pullback of sheaves of graded algebras along a composite of morphisms of algebraic spaces

For `f : X ⟶ Y` and `g : Y ⟶ Z` morphisms of algebraic spaces over a scheme `S` contained in a big
fppf site `B`, the direct image of sheaves of graded algebras along `f ≫ g` is the composite of
those along `g` and `f`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleRingedToposHomComp`: the composite of the two morphisms of
  small étale ringed topoi induced by `f` and `g`.
* `AlgebraicGeometry.Space.gradedAlgebraPushforwardCompTransport`: the direct image of sheaves of
  graded algebras of that composite, identified with the direct image along the morphism of ringed
  topoi of the composite morphism of algebraic spaces.
* `AlgebraicGeometry.Space.gradedAlgebraPushforwardCompIso`: the comparison `f_* ∘ g_* ≅ (f ≫ g)_*`
  of direct images of sheaves of graded algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (RingedToposHom)
open DCAG.Sheaves.GradedAlgebraEssentiallySmall (gradedPull gradedPush gradedPushCompIso
  pushforwardGradedAlgebraFunctor pushforwardGradedAlgebraFunctorIsoOfNatIso)

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The direct image of sheaves of graded algebras along the composite of the morphisms of small
étale ringed topoi of `f` and `g` is isomorphic to the direct image along the morphism of ringed
topoi of `f ≫ g`. -/
noncomputable def gradedAlgebraPushforwardCompTransport (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardGradedAlgebraFunctor (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHomComp B S hS f g) ≅
      pushforwardGradedAlgebraFunctor (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)) :=
  pushforwardGradedAlgebraFunctorIsoOfNatIso (smallEtaleRingedToposHomComp B S hS f g)
    (smallEtaleRingedToposHom B S hS (f ≫ g))
    (smallToposMorphismTypeUComp B S hS f g)
    (smallEtaleRingedToposHom_comp_fSharpRing B S hS f g)

/-- The comparison `f_* ∘ g_* ≅ (f ≫ g)_*` of direct images of sheaves of graded algebras along a
composite of morphisms of algebraic spaces ([Stacks Project, Tag 0FQX], part (1)). -/
noncomputable def gradedAlgebraPushforwardCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    gradedPush (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
        (smallEtaleRingedToposHom B S hS f) ⋙
        gradedPush (X := smallEtaleRingedTopos B S hS Y)
          (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS g) ≅
      gradedPush (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)) :=
  gradedPushCompIso (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≪≫
    gradedAlgebraPushforwardCompTransport B S hS f g

end AlgebraicGeometry.Space
