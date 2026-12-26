/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Functors
public import FourierMukai.Mates.Monoidal
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSheafHom
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTensor
public import StacksFrontier.AlgebraicGeometry.Spaces.TorIndependence
public import StacksFrontier.CategoryTheory.Adjunction.PullbackInternalHomPushforward
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.AssociativityGeneral
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.Braiding

/-!
# Lemma 2.13, monoidal: `Lf^*` is a monoidal functor

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the monoidal part for `(-)^*`: for a morphism
`g : X' ⟶ X` of algebraic spaces, `Lg^*` is a (strong) monoidal functor for the monoidal
structures of `FourierMukai/Mates/Monoidal.lean` (Stacks 0FPT), with the isomorphisms
`Lg^*(K ⊗^L L) ≅ Lg^*K ⊗^L Lg^*L` of Stacks 07A4 as its tensor structure.

## Main results

`FourierMukai/Mates/Monoidal/Defs.lean` defines the monoidal functor `Lg^*` on `D(𝒪)`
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

### Related files

That `Lg^*` is *symmetric* monoidal is `FourierMukai/Mates/BraidedPull.lean`.  That `d_{f,g}` is a
monoidal natural isomorphism (from AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_comp`) is
`BaseChange.isMonoidal_smallEtaleDerivedModulePullbackCompIso_hom`, with `isMonoidal_pullComp_hom`
(on `D(𝒪)`) and `isMonoidal_pullComp_qc` (on `D_qc`) in
`FourierMukai/BaseChange/Adjoints/MonoidalBaseChange.lean`; `L(𝟙)^* ≅ 𝟭`, `R(𝟙)_* ≅ 𝟭` and `c_{f,g}`
are monoidal in `FourierMukai/Mates/MonoidalPseudofunctor.lean` (`dqcPullPushData_isMonoidal`);
"closed" is `FourierMukai/Mates/MonoidalClosed.lean`; the lax monoidal structure of `Rf_*` is
Mathlib's `Adjunction.rightAdjointLaxMonoidal`, whose tensorator is the relative cup product
(`BaseChange.pushPairing_eq_μ`), and the base change maps are monoidal for it
(`BaseChange.isMonoidal_theta_qc`, doctrinal adjunction `isMonoidal_mateEquiv`).  The projection
formula is `FourierMukai/RelativelyQuasiPerfect/`.

### Non-vacuity

The structures are data for every morphism of algebraic spaces.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 0FPT.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Mates

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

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

end FourierMukai.Mates
