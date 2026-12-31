/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleBaseChangeSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleBaseChangeMapHorizontal
public import Preliminaries.Categories.Adjunction.CompOfNatIsoRight
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing

/-!
# The base change map of a square of algebraic spaces in degree zero, for ringed topoi

Let `g' ≫ f = f' ≫ g` be a commutative square of algebraic spaces with `f : X ⟶ Y` and `g : Y' ⟶ Y`.
The direct images are those of the morphisms of small étale ringed topoi.

## Main definitions

* `AlgebraicGeometry.Space.toposModulePushforward`: the direct image of `𝒪`-modules along the
  morphism of small étale ringed topoi of a morphism of algebraic spaces.
* `AlgebraicGeometry.Space.toposPushforwardSquareComparisonIso`: the isomorphism
  `g'_* ∘ f_* ≅ f'_* ∘ g_*` of the two composite direct images around a commutative square.
* `AlgebraicGeometry.Space.toposModuleBaseChangeMap`: the base change map `g^*f_* ⟶ f'_*g'^*`.

## Main results

* `AlgebraicGeometry.Space.conjugateEquiv_modulePullbackSquareComparison_inv_topos`: the comparison
  of the two composite direct images around a square is the conjugate of the comparison of the two
  composite inverse images.

## References

* [Stacks Project, Tag 0E47](https://stacks.math.columbia.edu/tag/0E47)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 0736](https://stacks.math.columbia.edu/tag/0736)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory
open DCAG.Sheaves.RingedToposModules (pushforwardModules
  pullbackAdjPushforwardModules)
open DCAG.Sheaves.RingedToposModules.RingedToposHom (pullbackModules)

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section DirectImage

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image `f_*` of `𝒪`-modules along the morphism of small étale ringed topoi of a
morphism `f : X ⟶ Y` of algebraic spaces (Stacks 03D6, part (1)). -/
noncomputable def toposModulePushforward (f : X ⟶ Y) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Y.1 Y.2 :=
  pushforwardModules (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom

/-- The direct image of modules along the morphism of small étale ringed topoi is additive. -/
instance additive_toposModulePushforward (f : X ⟶ Y) : (toposModulePushforward f).Additive :=
  DCAG.Sheaves.RingedToposModules.additive_pushforwardModules
    (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom

end DirectImage

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
    (g' : X' ⟶ X)

/-- The isomorphism `g'_* ∘ f_* ≅ f'_* ∘ g_*` of the two composite direct images around a
commutative square of algebraic spaces, for the direct images along morphisms of ringed topoi. -/
def toposPushforwardSquareComparisonIso (comm : g' ≫ f = f' ≫ g) :
    toposModulePushforward g' ⋙ toposModulePushforward f ≅
      toposModulePushforward f' ⋙ toposModulePushforward g :=
  (Functor.isoWhiskerLeft _ (modulePushforwardIso B S hS f) ≪≫
      Functor.isoWhiskerRight (modulePushforwardIso B S hS g') _) ≪≫
    modulePushforwardSquareComparisonIso f g f' g' comm ≪≫
    (Functor.isoWhiskerLeft _ (modulePushforwardIso B S hS g) ≪≫
      Functor.isoWhiskerRight (modulePushforwardIso B S hS f') _).symm

/-- The comparison of the composite direct images around a commutative square of algebraic spaces is
the conjugate of the comparison of the composite inverse images (Stacks 03D8), for the direct images
along morphisms of ringed topoi. -/
theorem conjugateEquiv_modulePullbackSquareComparison_inv_topos (comm : g' ≫ f = f' ≫ g) :
    conjugateEquiv
        ((pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
            (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom).comp
          (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
            (Y := smallEtaleRingedTopos B S hS X)
            (smallEtaleRingedToposHom B S hS g').toRingedToposModulesHom))
        ((pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS Y')
            (Y := smallEtaleRingedTopos B S hS Y)
            (smallEtaleRingedToposHom B S hS g).toRingedToposModulesHom).comp
          (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
            (Y := smallEtaleRingedTopos B S hS Y')
            (smallEtaleRingedToposHom B S hS f').toRingedToposModulesHom))
        (modulePullbackSquareComparison f g f' g' comm).inv =
      (toposPushforwardSquareComparisonIso f g f' g' comm).hom :=
  DCAG.CategoryTheory.conjugateEquiv_comp_comp_ofNatIsoRight
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom)
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS X)
      (smallEtaleRingedToposHom B S hS g').toRingedToposModulesHom)
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS Y')
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS g).toRingedToposModulesHom)
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS Y')
      (smallEtaleRingedToposHom B S hS f').toRingedToposModulesHom)
    (modulePushforwardIso B S hS f) (modulePushforwardIso B S hS g')
    (modulePushforwardIso B S hS g) (modulePushforwardIso B S hS f')
    (modulePullbackSquareComparison f g f' g' comm).inv
    (modulePushforwardSquareComparisonIso f g f' g' comm).hom
    (conjugateEquiv_modulePullbackSquareComparison_inv_eq f g f' g' comm)

/-- The base change map `g^*f_* ⟶ f'_*(g')^*` of a commutative square of algebraic spaces, for the
direct images along morphisms of ringed topoi. -/
def toposModuleBaseChangeMap (comm : g' ≫ f = f' ≫ g) :
    toposModulePushforward f ⋙ modulePullback B S hS g ⟶
      modulePullback B S hS g' ⋙ toposModulePushforward f' :=
  DCAG.Cohomology.BaseChange.mate
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS Y')
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS g).toRingedToposModulesHom)
    (pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS X)
      (smallEtaleRingedToposHom B S hS g').toRingedToposModulesHom)
    (pushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f).toRingedToposModulesHom)
    (pushforwardModules (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS Y')
      (smallEtaleRingedToposHom B S hS f').toRingedToposModulesHom)
    (toposPushforwardSquareComparisonIso f g f' g' comm)

end Square

end AlgebraicGeometry.Space
