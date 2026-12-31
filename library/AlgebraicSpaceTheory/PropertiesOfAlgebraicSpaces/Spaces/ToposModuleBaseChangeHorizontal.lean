/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleBaseChangeHorizontal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeHorizontal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.PseudoCoherentPullbackRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeSquare
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.BaseChangeMateHorizontalPasting

/-!
# Horizontal pasting of the base change map in degree zero, for ringed topoi

The inverse and direct images of modules along a morphism of algebraic spaces are those of the
morphism of small étale ringed topoi (Stacks 03D7).

## Main definitions

* `AlgebraicGeometry.Space.toposModulePullbackAdjunction`: the adjunction of
  `AlgebraicGeometry.Space.modulePullback` and `AlgebraicGeometry.Space.toposModulePushforward`.

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackSquareComparison_inv_toposAdj`: the
  comparison of the composite direct images around a square is the conjugate of the comparison of
  the composite inverse images (Stacks 03D8).
* `AlgebraicGeometry.Space.toposModuleBaseChangeMap_eq_mate_toposAdj`: the base change map
  `AlgebraicGeometry.Space.toposModuleBaseChangeMap` of a square is the mate of this comparison.
* `AlgebraicGeometry.Space.toposModuleBaseChangeMap_horizontal`: the base change map of a rectangle
  is the composite of those of its two squares (Stacks 0E47 in degree zero).

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (pushforwardModules
  pullbackAdjPushforwardModules)
open DCAG.Sheaves.RingedToposModules.RingedToposHom (pullbackModules)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Adjunction

variable {X Y : AlgebraicSpaces B S hS}

/-- The adjunction of `AlgebraicGeometry.Space.modulePullback` and the direct image along the
morphism of small étale ringed topoi of a morphism of algebraic spaces (Stacks 03D7). -/
def toposModulePullbackAdjunction (f : X ⟶ Y) :
    modulePullback B S hS f ⊣ toposModulePushforward f :=
  pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom

end Adjunction

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- For a commutative square of algebraic spaces and the adjunctions
`AlgebraicGeometry.Space.toposModulePullbackAdjunction`: the comparison
`AlgebraicGeometry.Space.toposPushforwardSquareComparisonIso` of the two composite direct images is
the conjugate of the comparison `AlgebraicGeometry.Space.modulePullbackSquareComparison` of the two
composite inverse images. -/
theorem conjugateEquiv_modulePullbackSquareComparison_inv_toposAdj (comm : g' ≫ f = f' ≫ g) :
    conjugateEquiv ((toposModulePullbackAdjunction f).comp (toposModulePullbackAdjunction g'))
        ((toposModulePullbackAdjunction g).comp (toposModulePullbackAdjunction f'))
        (modulePullbackSquareComparison f g f' g' comm).inv =
      (toposPushforwardSquareComparisonIso f g f' g' comm).hom :=
  conjugateEquiv_modulePullbackSquareComparison_inv_topos f g f' g' comm

/-- The base change map `AlgebraicGeometry.Space.toposModuleBaseChangeMap` of a square is the mate,
for the adjunctions `AlgebraicGeometry.Space.toposModulePullbackAdjunction`, of the comparison of
the composite inverse images. -/
theorem toposModuleBaseChangeMap_eq_mate_toposAdj (comm : g' ≫ f = f' ≫ g) :
    toposModuleBaseChangeMap f g f' g' comm =
      DCAG.Cohomology.BaseChange.mate (toposModulePullbackAdjunction g)
        (toposModulePullbackAdjunction g') (toposModulePushforward f)
        (toposModulePushforward f')
        (toposPushforwardSquareComparisonIso f g f' g' comm) := rfl

end Square

section Horizontal

variable {X X' X'' Y Y' Y'' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (f' : X' ⟶ Y')
    (f'' : X'' ⟶ Y'') (g : Y' ⟶ Y) (g' : X' ⟶ X) (h : Y'' ⟶ Y') (g'' : X'' ⟶ X')

/-- Base change maps are compatible with horizontal composition of squares, for modules ([Stacks,
Tag 0E47], for complexes): for two commutative squares of algebraic spaces with a common vertical
edge, the base change map `AlgebraicGeometry.Space.toposModuleBaseChangeMap` of the rectangle is the
composite of the base change maps of the two squares, up to the comparisons `(h ≫ g)^* ≅ g^* ⋙ h^*`
for the horizontal morphisms. -/
theorem toposModuleBaseChangeMap_horizontal (comm : g' ≫ f = f' ≫ g)
    (comm' : g'' ≫ f' = f'' ≫ h) (K : Modules.{u, u} B S hS X.1 X.2) :
    (toposModuleBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
          (pasteBaseComm f g f' g' h f'' g'' comm comm')).app K =
      (modulePullbackCompIso B S hS h g).inv.app ((toposModulePushforward f).obj K) ≫
        (modulePullback B S hS h).map ((toposModuleBaseChangeMap f g f' g' comm).app K) ≫
        (toposModuleBaseChangeMap f' h f'' g'' comm').app ((modulePullback B S hS g').obj K) ≫
        (toposModulePushforward f'').map ((modulePullbackCompIso B S hS g'' g').hom.app K) :=
  DCAG.Cohomology.BaseChange.mate_horizontal_of_eq
    (toposModulePullbackAdjunction f) (toposModulePullbackAdjunction f')
    (toposModulePullbackAdjunction f'')
    (toposModulePullbackAdjunction g) (toposModulePullbackAdjunction g')
    (toposModulePullbackAdjunction h) (toposModulePullbackAdjunction g'')
    (toposModulePullbackAdjunction (h ≫ g)) (toposModulePullbackAdjunction (g'' ≫ g'))
    (toposPushforwardSquareComparisonIso f g f' g' comm)
    (toposPushforwardSquareComparisonIso f' h f'' g'' comm')
    (toposPushforwardSquareComparisonIso f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm'))
    (modulePullbackCompIso B S hS h g) (modulePullbackCompIso B S hS g'' g')
    (modulePullbackSquareComparison f g f' g' comm).inv
    (modulePullbackSquareComparison f' h f'' g'' comm').inv
    (modulePullbackSquareComparison f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm')).inv
    (toposModuleBaseChangeMap f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm'))
    (toposModuleBaseChangeMap f g f' g' comm)
    (toposModuleBaseChangeMap f' h f'' g'' comm')
    (toposModuleBaseChangeMap_eq_mate_toposAdj f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm'))
    (toposModuleBaseChangeMap_eq_mate_toposAdj f g f' g' comm)
    (toposModuleBaseChangeMap_eq_mate_toposAdj f' h f'' g'' comm')
    (conjugateEquiv_modulePullbackSquareComparison_inv_toposAdj f g f' g' comm)
    (conjugateEquiv_modulePullbackSquareComparison_inv_toposAdj f' h f'' g'' comm')
    (conjugateEquiv_modulePullbackSquareComparison_inv_toposAdj f (h ≫ g) f'' (g'' ≫ g')
      (pasteBaseComm f g f' g' h f'' g'' comm comm'))
    (modulePullbackSquareComparison_horizontal f f' f'' g g' h g'' comm comm') K

end Horizontal

end AlgebraicGeometry.Space
