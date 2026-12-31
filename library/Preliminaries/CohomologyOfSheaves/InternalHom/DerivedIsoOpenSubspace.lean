/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedIsoOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.KInjectiveOpenSubspace
public import Preliminaries.Injectives.KInjective.RealizeDerivedIso

/-!
# The restriction of a K-injective resolution to an open subspace

Let `U` be an open of a ringed space `(X, O_X)`. If a complex `L` and a K-injective complex `I` of
`O_X`-modules represent the same object of `D(O_X)`, then their restrictions to `X|_U` represent the
same object of `D(O_{X|U})`.

## Main definitions

* `DCAG.SheafOfModules.openSubspaceRestrictDerivedIso`: the isomorphism of the restrictions.
* `DCAG.SheafOfModules.openSubspaceRestrictSingleDerivedIso`: the isomorphism for a resolution of a
  sheaf of modules.

## Main results

* `DCAG.SheafOfModules.quasiIso_openSubspaceRestrictComplexMap`: restriction preserves
  quasi-isomorphisms.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-! ### Restriction of a morphism of complexes -/

/-- The restriction of a morphism of complexes of `O_X`-modules to the open subspace `U`. It is
reducible since it only abbreviates the image under two functors. -/
abbrev openSubspaceRestrictComplexMap
    {Q Q' : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ} (φ : Q ⟶ Q') :
    openSubspaceRestrictComplex U Q ⟶ openSubspaceRestrictComplex U Q' :=
  (openSubspacePushComplex U).map
    (((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).mapHomologicalComplex
      (ComplexShape.up ℤ)).map φ)

variable
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {Q Q' : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ}

/-- The restriction of a quasi-isomorphism to an open subspace is a quasi-isomorphism. -/
theorem quasiIso_openSubspaceRestrictComplexMap (φ : Q ⟶ Q') [QuasiIso φ] :
    QuasiIso (openSubspaceRestrictComplexMap U φ) :=
  let := quasiIso_overFunctor_mapHomologicalComplex_map (R := structureSheafRing X) U φ
  show QuasiIso ((((openSubspaceEquiv U).functor).mapHomologicalComplex
    (ComplexShape.up ℤ)).map
      (((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).map φ)) from inferInstance

/-! ### Restriction of a derived-category identification -/

/-- Let a complex `L` of `O_X`-modules and a K-injective complex `I` represent the same object of
`D(O_X)`. Then their restrictions to `X|_U` represent the same object of `D(O_{X|U})`. -/
def openSubspaceRestrictDerivedIso
    (L I : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ)
    (hI : I.IsKInjective)
    (e : DerivedCategory.Q.obj L ≅ DerivedCategory.Q.obj I) :
    DerivedCategory.Q.obj (openSubspaceRestrictComplex U L) ≅
      DerivedCategory.Q.obj (openSubspaceRestrictComplex U I) :=
  letI := hI
  letI := quasiIso_openSubspaceRestrictComplexMap U (CochainComplex.realizeDerivedIso L I e)
  haveI : IsIso (DerivedCategory.Q.map
      (openSubspaceRestrictComplexMap U (CochainComplex.realizeDerivedIso L I e))) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]; infer_instance
  asIso (DerivedCategory.Q.map
    (openSubspaceRestrictComplexMap U (CochainComplex.realizeDerivedIso L I e)))

/-! ### Restriction of a complex concentrated in one degree -/

/-- The restriction of a sheaf of `O_X`-modules to the open subspace `U`. It is reducible since it
only abbreviates the image under two functors. -/
abbrev openSubspaceRestrictModule (M : _root_.SheafOfModules.{u} (structureSheafRing X)) :
    _root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O) :=
  (openSubspaceEquiv U).functor.obj
    ((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).obj M)

/-- The restriction to an open subspace commutes with the complex of a module in one degree. -/
def openSubspaceRestrictSingleIso (M : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℤ) :
    openSubspaceRestrictComplex U
        ((HomologicalComplex.single (_root_.SheafOfModules.{u} (structureSheafRing X))
          (ComplexShape.up ℤ) n).obj M) ≅
      (HomologicalComplex.single
          (_root_.SheafOfModules.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O))
          (ComplexShape.up ℤ) n).obj (openSubspaceRestrictModule U M) :=
  (openSubspacePushComplex U).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex
        (_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U)
          (ComplexShape.up ℤ) n).app M) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (openSubspaceEquiv U).functor
      (ComplexShape.up ℤ) n).app _

/-- Let `I` be a K-injective complex that represents a sheaf of `O_X`-modules `M` in degree `n`.
Then the restriction of `I` to `X|_U` represents the restriction of `M` in degree `n`. -/
def openSubspaceRestrictSingleDerivedIso
    (M : _root_.SheafOfModules.{u} (structureSheafRing X)) (n : ℤ)
    (I : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective)
    (e : DerivedCategory.Q.obj
        ((HomologicalComplex.single (_root_.SheafOfModules.{u} (structureSheafRing X))
          (ComplexShape.up ℤ) n).obj M) ≅
      DerivedCategory.Q.obj I) :
    DerivedCategory.Q.obj
        ((HomologicalComplex.single
          (_root_.SheafOfModules.{u}
            (DCAG.SheafOfModules.Tensor.ringSheaf (ringedSite (openSubspace U).sheaf).O))
          (ComplexShape.up ℤ) n).obj (openSubspaceRestrictModule U M)) ≅
      DerivedCategory.Q.obj (openSubspaceRestrictComplex U I) :=
  (DerivedCategory.Q.mapIso (openSubspaceRestrictSingleIso U M n)).symm.trans
    (openSubspaceRestrictDerivedIso U _ I hI e)

end DCAG.SheafOfModules

end
