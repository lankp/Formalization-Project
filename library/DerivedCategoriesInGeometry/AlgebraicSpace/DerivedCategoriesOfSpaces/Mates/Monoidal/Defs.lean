/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.CommShiftTwoRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalRestrict
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackMonoidal
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StructureSheaf.Defs

/-!
# The definitions of the monoidal structures on the derived categories

The symmetric monoidal structures on the derived category `D(X)` of an algebraic space and on
`D_qc(X)` given by the derived tensor product, its commutation with the shifts in both variables,
and the monoidal structure of the derived pullback.  This file holds definitions only; their API is
in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Monoidal.lean`,
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/DeltaMonoidal.lean` and
`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/MonoidalPull.lean`, which import it.

## Main definitions

* `DCAG.Mates.monoidalD`, `DCAG.Mates.symmetricD`: the symmetric monoidal
  category `D(X)`.
* `DCAG.Mates.monoidalDqc`, `DCAG.Mates.symmetricDqc`: the symmetric
  monoidal category `D_qc(X)`.
* `DCAG.Mates.tensorCommShift₂`, `DCAG.Mates.tensorQcCommShift₂`: `⊗^L`
  commutes with the shifts in both variables, on `D(X)` and on `D_qc(X)`.
* `DCAG.Mates.pullMonoidal`, `DCAG.Mates.pullQcMonoidal`: the monoidal
  functor `Lg^*`, on `D(X)` and on `D_qc(X)`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Mates

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (X : AlgebraicSpaces B S hS)

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D(𝒪_X)` is a monoidal category
with tensor product `⊗^L` and unit `𝒪_X` (Stacks 0FPT; AxiomMath's
`DerivedTensorProduct.monoidal` for the small étale ringed site of `X`). -/
@[instance_reducible]
def monoidalD : MonoidalCategory (D B S hS X) :=
  smallEtaleDerivedMonoidal X

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D(𝒪_X)` is a symmetric monoidal
category (Stacks 0FPT: the symmetry induced by the Koszul symmetry of complexes, re-seated on
`⊗^L`). -/
@[instance_reducible]
def symmetricD : @SymmetricCategory (D B S hS X) _ (monoidalD X) :=
  @reseatSymmetric (D B S hS X) _
    (DCAG.SheafOfModules.DerivedMonoidalGeneral.derivedMonoidal
      (smallEtaleRingedSite B S hS X.1 X.2).O) _ _
    (DCAG.SheafOfModules.DerivedMonoidalGeneral.derivedSymmetric
      (smallEtaleRingedSite B S hS X.1 X.2).O)
    (smallEtaleDerivedTensorProduct B S hS X).monoidalTensorIso
    (DCAG.SheafOfModules.DerivedMonoidalGeneral.canonicalUnitIso
      (smallEtaleRingedSite B S hS X.1 X.2).O)

/-- `D_qc(X)` contains `𝒪_X` and is closed under `⊗^L` (Stacks 08F5): a monoidal subcategory of
`D(𝒪_X)`. -/
instance Dqc_isMonoidal : @ObjectProperty.IsMonoidal _ _ (monoidalD X) (Dqc X) :=
  letI := monoidalD X
  { prop_unit := (IntegralTransform.structureQcObj X).property
    prop_tensor E F hE hF := qcohDerived_smallEtaleDerivedTensor X E F hE hF }

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D_qc(X)` is a monoidal category with
tensor product `⊗^L` and unit `𝒪_X`.  The proof uses Stacks 08F5. -/
@[instance_reducible]
def monoidalDqc : MonoidalCategory (Dqc X).FullSubcategory :=
  letI := monoidalD X
  haveI := Dqc_isMonoidal X
  inferInstance

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `D_qc(X)` is a symmetric monoidal
category.  The proof uses Stacks 08F5. -/
@[instance_reducible]
def symmetricDqc : @SymmetricCategory (Dqc X).FullSubcategory _ (monoidalDqc X) :=
  letI := monoidalD X
  letI := symmetricD X
  haveI := Dqc_isMonoidal X
  inferInstance

section Shift

variable {X}

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the product on `D(𝒪_X)`: `⊗^L` is a
`Δ`-functor of two variables (Lipman (2.4.3)), with Mathlib's sign `(-1) ^ (p * q)`
(AxiomMath's `DerivedTensorProduct.commShift₂`). -/
@[instance_reducible]
def tensorCommShift₂ (X : AlgebraicSpaces B S hS) : (AlgebraicSpace.tensor X).CommShift₂Int :=
  (smallEtaleDerivedTensorProduct B S hS X).commShift₂

/-- The product of `D_qc(X)` followed by the inclusion is `⊗^L` on the included objects. -/
def tensorQcCompιIso :
    letI := monoidalDqc X
    curriedTensor (Dqc X).FullSubcategory ⋙ (Functor.whiskeringRight _ _ _).obj (Dqc X).ι ≅
      (Dqc X).ι ⋙ AlgebraicSpace.tensor X ⋙ (Functor.whiskeringLeft _ _ _).obj (Dqc X).ι :=
  NatIso.ofComponents
    (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _)
      (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))
    (fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm))

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), the product on `D_qc(X)`: the product of the
monoidal category `D_qc(X)` (`monoidalDqc`) is a `Δ`-functor of two variables, with the sign
`(-1) ^ (p * q)` (Lipman (2.4.3)): `tensorCommShift₂` restricted along the fully faithful
inclusion `D_qc(X) ⥤ D(𝒪_X)` (`Functor.CommShift₂.ofPostcompInt`). -/
@[instance_reducible]
def tensorQcCommShift₂ :
    letI := monoidalDqc X
    (curriedTensor (Dqc X).FullSubcategory).CommShift₂Int :=
  letI := monoidalDqc X
  letI := tensorCommShift₂ X
  Functor.CommShift₂.ofPostcompInt (tensorQcCompιIso)

end Shift

section Pullback

variable {X} {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D(𝒪_X) ⥤ D(𝒪_{X'})` is
a monoidal functor for the monoidal structures of Stacks 0FPT (`monoidalD`), with the isomorphisms
of Stacks 07A4 as its tensor structure: AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackMonoidal`. -/
@[instance_reducible]
def pullMonoidal (g : X' ⟶ X) :
    @Functor.Monoidal (D B S hS X) _ (monoidalD X) (D B S hS X') _ (monoidalD X') (pull g) :=
  smallEtaleDerivedPullbackMonoidal g

/-- **Lemma 2.13** (`lem:spacey_Lipman_Hashimoto`), monoidal: `Lg^* : D_qc(X) ⥤ D_qc(X')` is a
monoidal functor (`monoidalDqc`).  The proof uses
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackTensorIso_associativity`, Stacks 08F4, 08F5.

The source statement is quoted at `pullPushDataQc`. -/
@[instance_reducible, paper GL26 "lem:spacey_Lipman_Hashimoto" "(monoidal, f^*)"]
def pullQcMonoidal (g : X' ⟶ X) :
    @Functor.Monoidal _ _ (monoidalDqc X) _ _ (monoidalDqc X') (pullQc g) :=
  letI := monoidalD X
  letI := monoidalD X'
  haveI := Dqc_isMonoidal X
  haveI := Dqc_isMonoidal X'
  letI := pullMonoidal g
  liftMonoidal (Dqc X) (Dqc X') (pull g) fun E ↦
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g E.obj
    E.property

end Pullback

end DCAG.Mates
