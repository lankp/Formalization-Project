/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaQCoh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.DerivedQCoh.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceModulesAbelian

/-!
# The projection formula for objects of `D_QCoh`

The projection formula [Stacks, Tag 08EU], with quasi-coherence of the cohomology sheaves stated as
the property `DCAG.DerivedQCoh.IsDQCoh`.

## Main results

* `DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh`: this statement.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RingedSpace
open DCAG.Cohomology.DerivedProjectionFormula

universe u

namespace DCAG.Cohomology.ProjectionFormulaQCoh

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
  DCAG.AssociatedSheaf.abelianModulesRingSheaf

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes.  For `E` in
`D_QCoh(𝒪_X)` and `K` in `D_QCoh(𝒪_Y)`, the map `Rf_* E ⊗ K ⟶ Rf_*(E ⊗ Lf^* K)` is an isomorphism
([Stacks, Tag 08EU]). -/
theorem isIso_projectionFormulaMap_of_isDQCoh {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom E K) :=
  isIso_projectionFormulaMap_quasiCoherent f E hE K hK

/-- **[Stacks, Tag 08EU] in the `AlgebraicGeometry.Scheme.Modules` spelling**, with
quasi-coherence of the cohomology sheaves written out rather than packaged as
`DCAG.DerivedQCoh.IsDQCoh`.

This is the shape the consumers of the tag ask for, and it is what
`Scheme/DerivedCategoriesOfVarieties/FourierMukai/Composition.lean` quotes for the two
projection-formula steps of [Stacks, Tag 0FYS].
`DCAG.DerivedQCoh.IsDQCoh` is by definition the universally quantified form of the two
quasi-coherence conditions, and `X.Modules` is `SheafOfModules.{u} (structureSheafRing
X.toRingedSpace)`, so this is `isIso_projectionFormulaMap_of_isDQCoh` and nothing more. -/
theorem projectionFormulaMap_isIso_of_isQuasicoherent_homology
    {V W : Scheme.{u}} (p : V ⟶ W) (hqc : QuasiCompact p) (hqs : QuasiSeparated p)
    (E : DerivedCategory V.Modules) (A : DerivedCategory W.Modules)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor V.Modules j).obj E).IsQuasicoherent)
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor W.Modules j).obj A).IsQuasicoherent) :
    IsIso (projectionFormulaMap p.toLRSHom.toShHom E A) :=
  @isIso_projectionFormulaMap_of_isDQCoh V W p hqc hqs E A hE hA

end DCAG.Cohomology.ProjectionFormulaQCoh

end
