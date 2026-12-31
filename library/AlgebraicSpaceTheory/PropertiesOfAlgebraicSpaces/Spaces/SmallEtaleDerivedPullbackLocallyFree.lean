/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedPullbackLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.FlatLocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.FlatUnit
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# The derived pullback of complexes of flat modules

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackObjQIso`: the derived pullback of a
  bounded above complex of flat modules is its pullback.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSingleIsoOfFlat`: the case of a flat
  module in one degree.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackUnitIso`: the isomorphism
  `Lf^* 𝒪_Y ≅ 𝒪_X`.

## Main results

* `AlgebraicGeometry.Space.isFlat_of_isRetractOfFiniteFree`: a direct summand of a finite free
  module is flat.

## References

* [Stacks Project, Tag 06YY](https://stacks.math.columbia.edu/tag/06YY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A direct summand of a finite free `𝒪_Y`-module is flat. -/
theorem isFlat_of_isRetractOfFiniteFree {Y : AlgebraicSpaces B S hS}
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (hM : IsRetractOfFiniteFree (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y)) M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) M :=
  DCAG.SheafOfModules.isFlat_of_isRetractOfFiniteFree
    (Y := smallEtaleRingedSite B S hS Y.1 Y.2) M hM

/-- A zero `𝒪_Y`-module is flat. -/
theorem isFlat_of_isZero {Y : AlgebraicSpaces B S hS}
    {M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)} (hM : IsZero M) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) M :=
  DCAG.SheafOfModules.FlatRetract.isFlat_of_retract _ (hM.to_ _ : M ⟶ SheafOfModules.unit _)
    (0 : SheafOfModules.unit _ ⟶ M) (hM.eq_of_src _ _)
    (DCAG.SheafOfModules.isFlat_unit (smallEtaleRingedSite B S hS Y.1 Y.2).O)

variable {B S hS} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)

/-- The pullback of modules along a morphism of algebraic spaces is additive. -/
instance pullbackModules_smallEtale_additive {X' Y' : AlgebraicSpaces B S hS} (g : X' ⟶ Y') :
    ((smallEtaleRingedToposHom B S hS g).toModulesHom.pullbackModules).Additive :=
  RingedToposHom.pullbackModules_additive (smallEtaleRingedToposHom B S hS g)

/-- For a bounded above complex `K` of flat modules, the isomorphism `Lf^* K ≅ f^* K`. -/
def smallEtaleDerivedModulePullbackObjQIso
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (n : ℤ)
    [K.IsStrictlyLE n]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) :
    (smallEtaleDerivedModulePullback B S hS f).obj ((DerivedCategory.Q).obj K) ≅
      (DerivedCategory.Q).obj
        ((((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K) :=
  have := isIso_smallEtaleDerivedModulePullbackComparison_app B S hS f _
    (smallEtaleModuleKFlat_of_isStrictlyLE B S hS Y K n hflat)
  (smallEtaleDerivedModulePullback B S hS f).mapIso
      ((DerivedCategory.quotientCompQhIso _).app K).symm ≪≫
    asIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ _).obj K)) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _

/-- For a bounded above complex `K` of flat modules, `Lf^* K` is isomorphic to `f^* K`. -/
theorem nonempty_smallEtaleDerivedModulePullback_obj_Q_iso
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ℤ) (n : ℤ)
    [K.IsStrictlyLE n]
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X i)) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS f).obj ((DerivedCategory.Q).obj K) ≅
      (DerivedCategory.Q).obj
        ((((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) :=
  ⟨smallEtaleDerivedModulePullbackObjQIso f K n hflat⟩

/-- For a flat module `M`, the isomorphism `Lf^*(M[-i]) ≅ (f^* M)[-i]`. -/
def smallEtaleDerivedModulePullbackSingleIsoOfFlat
    (M : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (i : ℤ)
    (hM : AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) M) :
    (smallEtaleDerivedModulePullback B S hS f).obj
        ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) i).obj M) ≅
      (DerivedCategory.singleFunctor (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          i).obj
        (((smallEtaleRingedToposHom B S hS f).toModulesHom.pullbackModules).obj M) :=
  let K := (HomologicalComplex.single
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (ComplexShape.up ℤ) i).obj M
  have hflat : ∀ j : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS Y).O) (K.X j) := fun j ↦ by
    by_cases hj : j = i
    · subst hj
      exact DCAG.SheafOfModules.FlatRetract.isFlat_of_iso _
        (HomologicalComplex.singleObjXSelf _ _ M).symm hM
    · exact isFlat_of_isZero B S hS (HomologicalComplex.isZero_single_obj_X _ i M j hj)
  let F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X) :=
    DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
      (X := smallEtaleRingedTopos B S hS X) (Y := smallEtaleRingedTopos B S hS Y)
      (smallEtaleRingedToposHom B S hS f).toModulesHom
  (smallEtaleDerivedModulePullback B S hS f).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ i).app M) ≪≫
    smallEtaleDerivedModulePullbackObjQIso f K i hflat ≪≫
    (DerivedCategory.Q).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) i).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ i).app _).symm

/-- The isomorphism `Lf^* 𝒪_Y ≅ 𝒪_X`. -/
def smallEtaleDerivedModulePullbackUnitIso :
    (smallEtaleDerivedModulePullback B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj
          (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y))) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)) :=
  DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackUnitIsoGeneral
    (smallEtaleRingedToposHom B S hS f)

end AlgebraicGeometry.Space
