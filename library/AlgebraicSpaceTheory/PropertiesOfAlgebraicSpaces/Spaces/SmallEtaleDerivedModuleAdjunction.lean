/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedModuleAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPushforward.DerivedAdjunctionCommShift

/-!
# The derived adjunction, composition and base change for algebraic spaces

Let `f : X ⟶ Y` be a morphism of algebraic spaces. Its derived direct image `Rf_*` and derived
pullback `Lf^*` are those of the morphism of small étale ringed topoi of `f`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModuleAdjunction`: the adjunction `Lf^* ⊣ Rf_*`.
* `AlgebraicGeometry.Space.pullbackModulesIsoModulePullback`: the pullback of modules along the
  morphism of ringed topoi of `f` is `AlgebraicGeometry.Space.modulePullback`.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso`: the isomorphism
  `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*`.
* `AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap`: the base change map
  `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` of a commutative square.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 07A6](https://stacks.math.columbia.edu/tag/07A6)
* [Stacks Project, Tag 07A7](https://stacks.math.columbia.edu/tag/07A7)
* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
open DCAG.Cohomology.DerivedPushforward (derivedPushforward pushforwardOnHomotopy)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The modules on the small étale ringed topos of an algebraic space form a Grothendieck abelian
category. -/
instance isGrothendieckAbelian_ringedToposStructureRingSheaf (X : AlgebraicSpaces B S hS) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  isGrothendieckAbelian_modules B S hS X.1 X.2

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The direct image of modules along the morphism of small étale ringed topoi of `f` is
additive. -/
instance additive_smallEtaleRingedToposHom_pushforwardModules (f : X ⟶ Y) :
    (RingedToposHom.pushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)).Additive :=
  RingedToposHom.pushforwardModules_additive (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- The composite of the morphisms of small étale ringed topoi of `f` and `g`. -/
abbrev smallEtaleRingedToposHomComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    RingedToposHom (smallEtaleRingedTopos B S hS X) (smallEtaleRingedTopos B S hS Z) :=
  RingedToposHom.comp (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
    (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS g)
    (smallEtaleRingedToposHom B S hS f)

/-- The derived pullback along the composite of the morphisms of ringed topoi of `f` and `g`
exists. -/
instance hasLeftDerivedFunctor_pullbackOnHomotopy_smallEtaleRingedToposHomComp
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHomComp B S hS f g)).HasLeftDerivedFunctor
      (quasiIsoTarget (Y := smallEtaleRingedTopos B S hS Z)) :=
  hasLeftDerivedFunctor_pullbackOnHomotopy (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHomComp B S hS f g)

/-- The adjunction `Lf^* ⊣ Rf_*` on the unbounded derived categories of modules, for a morphism `f`
of algebraic spaces. -/
def smallEtaleDerivedModuleAdjunction (f : X ⟶ Y) :
    smallEtaleDerivedModulePullback B S hS f ⊣
      derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f) :=
  derivedAdjunction (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)

/-- The adjunction `Lf^* ⊣ Rf_*` is compatible with the shifts. -/
instance smallEtaleDerivedModuleAdjunction_commShift (f : X ⟶ Y) :
    (smallEtaleDerivedModuleAdjunction B S hS f).CommShift ℤ :=
  derivedAdjunction_commShift (X := smallEtaleRingedTopos B S hS _)
    (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)

/-- The pullback of modules along the morphism of small étale ringed topoi of `f` is
`AlgebraicGeometry.Space.modulePullback`. -/
def pullbackModulesIsoModulePullback (f : X ⟶ Y) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f).toModulesHom ≅
      modulePullback B S hS f :=
  (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)).leftAdjointUniq
    ((modulePullbackAdjunction B S hS f).ofNatIsoRight
      (pushforwardModulesIsoModulePushforward B S hS f).symm)

/-- The pullback of modules along the composite of the morphisms of ringed topoi of `f` and `g` is
the pullback along the morphism of ringed topoi of `f ≫ g`. -/
def pullbackModulesCompTransport (f : X ⟶ Y) (g : Y ⟶ Z) :
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X)
        (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHomComp B S hS f g).toModulesHom ≅
      DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
        (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Z)
        (smallEtaleRingedToposHom B S hS (f ≫ g)).toModulesHom :=
  (RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z)
      (smallEtaleRingedToposHomComp B S hS f g)).leftAdjointUniq
    ((RingedToposHom.pullbackAdjPushforwardModules (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS (f ≫ g))).ofNatIsoRight
        (pushforwardModulesCompTransport B S hS f g).symm)

/-- For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of algebraic spaces, `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` as
functors `D(𝒪_Z) ⥤ D(𝒪_X)`. -/
def smallEtaleDerivedModulePullbackCompIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullback B S hS g ⋙ smallEtaleDerivedModulePullback B S hS f ≅
      smallEtaleDerivedModulePullback B S hS (f ≫ g) :=
  derivedPullbackCompIso (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (Z := smallEtaleRingedTopos B S hS Z) (smallEtaleRingedToposHom B S hS f)
      (smallEtaleRingedToposHom B S hS g) ≪≫
    derivedPullbackIsoOfPullbackModulesIso (X := smallEtaleRingedTopos B S hS X)
      (Y := smallEtaleRingedTopos B S hS Z) (φ := smallEtaleRingedToposHomComp B S hS f g)
      (ψ := smallEtaleRingedToposHom B S hS (f ≫ g)) (pullbackModulesCompTransport B S hS f g)

/-- Equal morphisms of algebraic spaces have isomorphic derived pullbacks. -/
def smallEtaleDerivedModulePullbackCongr {f f' : X ⟶ Y} (h : f = f') :
    smallEtaleDerivedModulePullback B S hS f ≅ smallEtaleDerivedModulePullback B S hS f' :=
  eqToIso (congrArg (fun f ↦ smallEtaleDerivedModulePullback B S hS f) h)

section BaseChange

variable {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y')
  (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g)

/-- For a commutative square `g' ≫ f = f' ≫ g`, the composite `Lf^* ⋙ L(g')^*` is the derived
pullback along `f' ≫ g`. -/
def smallEtaleDerivedModulePullbackSquareIso :
    smallEtaleDerivedModulePullback B S hS f ⋙ smallEtaleDerivedModulePullback B S hS g' ≅
      smallEtaleDerivedModulePullback B S hS (f' ≫ g) :=
  smallEtaleDerivedModulePullbackCompIso B S hS g' f ≪≫
    smallEtaleDerivedModulePullbackCongr B S hS w

/-- The base change morphism of functors `Rf_* ⋙ Lg^* ⟶ L(g')^* ⋙ Rf'_*` of a commutative square of
algebraic spaces. -/
def smallEtaleDerivedBaseChangeSquare :
    TwoSquare (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f))
      (smallEtaleDerivedModulePullback B S hS g') (smallEtaleDerivedModulePullback B S hS g)
      (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f')) :=
  DCAG.CategoryTheory.BaseChange.twoSquare (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w)

/-- The base change map `Lg^* Rf_* K ⟶ Rf'_* L(g')^* K` in `D(𝒪_{Y'})` for a commutative square
`g' ≫ f = f' ≫ g` of algebraic spaces. It is adjoint to `L(g')^*` of the counit
`Lf^* Rf_* K ⟶ K`. -/
def smallEtaleDerivedModuleBaseChangeMap
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedModulePullback B S hS g).obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)).obj K) ⟶
      (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f')).obj
        ((smallEtaleDerivedModulePullback B S hS g').obj K) :=
  DCAG.CategoryTheory.BaseChange.map (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w) K

/-- The transpose of the base change map under `L(f')^* ⊣ Rf'_*` is the comparison of the two
iterated derived pullbacks followed by `L(g')^*` of the counit of `Lf^* ⊣ Rf_*`. -/
theorem smallEtaleDerivedModuleBaseChangeMap_adjoint
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    ((smallEtaleDerivedModuleAdjunction B S hS f').homEquiv _ _).symm
        (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K) =
      (smallEtaleDerivedModulePullbackCompIso B S hS f' g).hom.app _ ≫
        (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w).inv.app _ ≫
        (smallEtaleDerivedModulePullback B S hS g').map
          ((smallEtaleDerivedModuleAdjunction B S hS f).counit.app K) :=
  DCAG.CategoryTheory.BaseChange.homEquiv_symm_map (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w) K

/-- The base change map is natural in `K`. -/
theorem smallEtaleDerivedModuleBaseChangeMap_naturality
    {K L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    (e : K ⟶ L) :
    (smallEtaleDerivedModulePullback B S hS g).map
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)).map e) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w L =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K ≫
        (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
      (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f')).map
          ((smallEtaleDerivedModulePullback B S hS g').map e) :=
  DCAG.CategoryTheory.BaseChange.map_naturality (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w) e

end BaseChange

end AlgebraicGeometry.Space
