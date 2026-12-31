/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.DerivedTensor.Braiding
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import SchemeTheory.MoreOnMorphisms.Pushout.Affine
public import SchemeTheory.MoreOnMorphisms.Pushout.SchemePushout

/-!
# Lemma 2.13, monoidal: `Lf^*` is a monoidal functor

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the monoidal part for `(-)^*`: for a morphism
`g : X' ⟶ X` of algebraic spaces, `Lg^*` is a (strong) monoidal functor for the monoidal
structures of
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`
(Stacks 0FPT), with the isomorphisms
`Lg^*(K ⊗^L L) ≅ Lg^*K ⊗^L Lg^*L` of Stacks 07A4 as its tensor structure.

## Main results

`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal/Defs.lean` defines the monoidal functor
`Lg^*` on `D(𝒪)`
(`pullMonoidal`, AxiomMath's `AlgebraicGeometry.Space.smallEtaleDerivedPullbackMonoidal`) and its
restriction to `D_qc` (`pullQcMonoidal`).  Here:

* `pullMonoidal_δ`: the cotensorator is AxiomMath's
  `smallEtaleDerivedPullbackTensorIso g` (Stacks 07A4), by definition;
* `pullTensorIso_naturality_left`, `pullTensorIso_naturality_right`: the isomorphism of Stacks 07A4
  is natural in each variable.

## Implementation notes

The proofs use AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity` (the isomorphism of
Stacks 07A4 is compatible with the associators of `⊗^L`) and, for `D_qc`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback` and
`AlgebraicGeometry.Space.qcohDerived_smallEtaleDerivedTensor`.

### Non-vacuity

The structures are data for every morphism of algebraic spaces.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 0FPT.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- Naturality of Stacks 07A4 in the first variable. -/
theorem pullTensorIso_naturality_left (g : X' ⟶ X) {K K' : D B S hS X} (f : K ⟶ K')
    (L : D B S hS X) :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((AlgebraicSpace.tensor X').map ((pull g).map f)).app ((pull g).obj L) =
      (pull g).map (((AlgebraicSpace.tensor X).map f).app L) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K', L) := by
  have h := (smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((f, 𝟙 L) : ((K, L) : _ × _) ⟶ (K', L))
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, Category.comp_id] at h
  refine Eq.trans (congrArg _ ?_) h.symm
  exact (Category.comp_id _).symm.trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _).symm)

/-- Naturality of Stacks 07A4 in the second variable. -/
theorem pullTensorIso_naturality_right (g : X' ⟶ X) (K : D B S hS X) {L L' : D B S hS X}
    (f : L ⟶ L') :
    (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) ≫
        ((AlgebraicSpace.tensor X').obj ((pull g).obj K)).map ((pull g).map f) =
      (pull g).map (((AlgebraicSpace.tensor X).obj K).map f) ≫
        (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L') := by
  have h := (smallEtaleDerivedPullbackTensorIso g).hom.naturality
    ((𝟙 K, f) : ((K, L) : _ × _) ⟶ (K, L'))
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  refine Eq.trans (congrArg _ ?_) h.symm
  refine (Category.id_comp _).symm.trans (congrArg (fun t ↦ t ≫ _) ?_)
  exact ((congrArg (fun t ↦ NatTrans.app t _)
    (CategoryTheory.Functor.map_id (AlgebraicSpace.tensor X') _)).trans rfl).symm

/-- The tensor structure map of `pullMonoidal` is the isomorphism of Stacks 07A4. -/
theorem pullMonoidal_δ (g : X' ⟶ X) (K L : D B S hS X) :
    @Functor.OplaxMonoidal.δ (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') _
        (pullMonoidal g).toOplaxMonoidal K L =
      (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) :=
  rfl

end DCAG.Mates
