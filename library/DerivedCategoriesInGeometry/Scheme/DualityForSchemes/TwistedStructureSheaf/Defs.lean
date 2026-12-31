/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AnyModelRightAdjoint.QcqsRightAdjointAnyModel
public import Preliminaries.CohomologyOfSheaves.CompactSubset.RestrictionUnivLE

/-!
# The twisted inverse image of the structure sheaf

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.twistedInverseImageQc`: the functor $g^\times$.
* `AlgebraicGeometry.Scheme.Hom.twistedStructureSheaf`: the complex $g^\times\mathcal{O}_Y$.
* `AlgebraicGeometry.Scheme.Hom.relativeDual`: the complex
  $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$.
* `AlgebraicGeometry.Scheme.quasiCoherentModelEquiv`: the equivalence of the two models of the
  derived category of complexes with quasi-coherent cohomology.
* `AlgebraicGeometry.Scheme.structureSheafQc`: the structure sheaf as a complex with quasi-coherent
  cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategoryB Limits DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (g : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The equivalence between the standard and the locally small model of the category of complexes
with quasi-coherent cohomology. -/
abbrev _root_.AlgebraicGeometry.Scheme.quasiCoherentModelEquiv (X : Scheme.{u}) :
    @quasiCoherentDerivedCategory X (HasDerivedCategory.standard _) ≌
      @quasiCoherentDerivedCategory X (Scheme.Modules.hasDerivedCategory X) :=
  AnyModel.quasiCoherentModelEquiv X (HasDerivedCategory.standard _)
    (Scheme.Modules.hasDerivedCategory X)

/-- The functor $g^\times$ on the complexes with quasi-coherent cohomology: AxiomMath's functor
`DCAG.Duality.twistedInverseImage` ([Stacks, Tag 0A9E]), transported from the locally small
model. -/
def twistedInverseImageQc : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X :=
  Y.quasiCoherentModelEquiv.functor ⋙
    AnyModel.twistedInverseImage g (Scheme.Modules.hasDerivedCategory X)
      (Scheme.Modules.hasDerivedCategory Y) ⋙
    X.quasiCoherentModelEquiv.inverse

/-- The structure sheaf in degree zero, as a complex with quasi-coherent cohomology. -/
def _root_.AlgebraicGeometry.Scheme.structureSheafQc (Y : Scheme.{u}) :
    quasiCoherentDerivedCategory Y :=
  ⟨derivedUnitObject Y, DerivedPushforward.derivedCategoryB_singleFunctor_obj _
    (inferInstance : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules).IsQuasicoherent)⟩

/-- The complex $g^\times\mathcal{O}_Y$. -/
def twistedStructureSheaf : quasiCoherentDerivedCategory X :=
  g.twistedInverseImageQc.obj Y.structureSheafQc

/-- The complex $\mathbf{R}\mathcal{H}om(E, g^\times\mathcal{O}_Y)$. -/
def relativeDual (E : DerivedCategory X.Modules) : DerivedCategory X.Modules :=
  ((DCAG.SheafOfModules.derivedSheafHom X.sheaf).obj (.op E)).obj g.twistedStructureSheaf.obj

end AlgebraicGeometry.Scheme.Hom
