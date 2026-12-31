/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Characterizations
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineChartwiseBaseChangeTensorRight
public import Preliminaries.Categories.Monoidal.ReseatConstraints

/-!
# `Lf^*` is a symmetric monoidal functor

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26),
**Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the monoidal part for `(-)^*`: for a morphism
`g : X' ⟶ X` of algebraic spaces, the monoidal functor `Lg^*` of
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/MonoidalPull.lean` is compatible with the symmetries
of `⊗^L`, on `D(𝒪)` and on
`D_qc`.

## Main definitions

* `pullBraided g : (pull g).Braided` for `monoidalD`, `symmetricD` (Mathlib's `Functor.Braided`:
  a monoidal functor with `μ ≫ F(β) = β ≫ μ`);
* `pullQcBraided g : (pullQc g).Braided` for `monoidalDqc`, `symmetricDqc`.

## Main results

* `braiding_symmetricD`: the symmetry of `symmetricD X`
  (`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`) is
  AxiomMath's commutativity constraint `DerivedTensorProduct.braiding` of `⊗^L`;

## Implementation notes

The proofs use two theorems of AxiomMath: the isomorphism `Lf^*(K ⊗^L L) ≅ Lf^*K ⊗^L Lf^*L` is
compatible with the associativity constraints
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`, as for `pullMonoidal`)
and with the commutativity constraints
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`).  `Lf^*` and `⊗^L` restrict
to `D_qc` ([Stacks, Tag 08F4], [Stacks, Tag 08F5]).

### Non-vacuity

`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/NonVacuity.lean`: the functors exist for every
morphism of algebraic spaces.

## References

* [GL26] Lemma 2.13.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08F5, 0FPT.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X X' : AlgebraicSpaces B S hS}

/-- The symmetry of `symmetricD X` is the commutativity constraint of `⊗^L` in AxiomMath's form
(`DerivedTensorProduct.braiding`): the braiding of the symmetric monoidal structure of the derived
category of K-flat complexes ([Stacks, Tag 0FPT]) conjugated by `monoidalTensorIso`. -/
theorem braiding_symmetricD (A A' : D B S hS X) :
    (@BraidedCategory.braiding (D B S hS X) _ (monoidalD X) (symmetricD X).toBraidedCategory
      A A').hom = ((smallEtaleDerivedTensorProduct B S hS X).braiding A A').hom :=
  @reseatSymmetric_braiding (D B S hS X) _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal
      (smallEtaleRingedSite B S hS X.1 X.2).O) _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedSymmetric
      (smallEtaleRingedSite B S hS X.1 X.2).O)
    (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso
      (smallEtaleRingedSite B S hS X.1 X.2).O) A A'

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D(𝒪_X) ⥤ D(𝒪_X')` is a
symmetric monoidal functor (`monoidalD`, `symmetricD`): the monoidal functor `pullMonoidal` is
compatible with the symmetries.  The proof uses
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`.
-/
@[instance_reducible]
def pullBraided (g : X' ⟶ X) :
    @Functor.Braided (D B S hS X) _ (monoidalD X) (symmetricD X).toBraidedCategory
      (D B S hS X') _ (monoidalD X') (symmetricD X').toBraidedCategory (pull g) :=
  letI := monoidalD X
  letI := monoidalD X'
  letI := symmetricD X
  letI := symmetricD X'
  { pullMonoidal g with
    braided := fun A A' ↦ by
      let _ := pullMonoidal g
      have h := AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding g A A'
      rw [← braiding_symmetricD, ← braiding_symmetricD] at h
      have hδ : ∀ K L : D B S hS X, (smallEtaleDerivedPullbackTensorIso g).hom.app (K, L) =
          Functor.OplaxMonoidal.δ (pull g) K L := fun K L ↦ (pullMonoidal_δ g K L).symm
      rw [hδ, hδ] at h
      calc Functor.LaxMonoidal.μ (pull g) A A' ≫ (pull g).map (β_ A A').hom
          = Functor.LaxMonoidal.μ (pull g) A A' ≫
              ((pull g).map (β_ A A').hom ≫ Functor.OplaxMonoidal.δ (pull g) A' A) ≫
                Functor.LaxMonoidal.μ (pull g) A' A := by
            rw [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
        _ = (β_ ((pull g).obj A) ((pull g).obj A')).hom ≫
              Functor.LaxMonoidal.μ (pull g) A' A := by
            rw [h, Category.assoc, Functor.Monoidal.μ_δ_assoc] }

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a
symmetric monoidal functor (`monoidalDqc`, `symmetricDqc`).  The proof uses
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`,
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_braiding`, Stacks 08F4, 08F5. -/
@[instance_reducible]
def pullQcBraided (g : X' ⟶ X) :
    @Functor.Braided _ _ (monoidalDqc X) (symmetricDqc X).toBraidedCategory
      _ _ (monoidalDqc X') (symmetricDqc X').toBraidedCategory (pullQc g) :=
  letI := monoidalD X
  letI := monoidalD X'
  letI := symmetricD X
  letI := symmetricD X'
  haveI := Dqc_isMonoidal X
  haveI := Dqc_isMonoidal X'
  letI := pullBraided g
  liftBraided (Dqc X) (Dqc X') (pull g) fun E ↦
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g E.obj
    E.property

/-- The monoidal structure underlying `pullQcBraided` is `pullQcMonoidal`. -/
theorem pullQcBraided_toMonoidal (g : X' ⟶ X) :
    (pullQcBraided g).toMonoidal =
      pullQcMonoidal g :=
  rfl

/-- The symmetry of `symmetricDqc X` is that of `D(𝒪_X)`: on the underlying objects it is the
commutativity constraint `tensorBraiding` of `⊗^L`. -/
theorem braiding_symmetricDqc (E M : (Dqc X).FullSubcategory) :
    letI := monoidalDqc X
    letI := (symmetricDqc X).toBraidedCategory
    (β_ E M).hom.hom = ((tensorBraiding X).hom.app E.obj).app M.obj :=
  (braiding_symmetricD E.obj M.obj).trans (tensorBraiding_hom_app_app _ _ _).symm

end DCAG.Mates
