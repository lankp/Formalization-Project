/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedSectionsOnDerivedObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedComposition
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomRestriction
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsFromAKFlatSource
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of `RSheafHom` in degree `0`

Let `(C, O)` be a ringed site, `U ∈ C` and `L`, `M ∈ D(O)`. Then
`H⁰(U, RSheafHom(L, M)) ≅ Hom(L|_U, M|_U)` in `D(O_U)` and `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` in
`D(O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.kFlatModel`: a K-flat complex that represents a given object of
  `D(O)`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomSectionsEquiv`: the first isomorphism.
* `AlgebraicGeometry.RingedSite.derivedSheafHomGlobalSectionsEquiv`: the second isomorphism.

## References

* [Stacks Project, Tag 08JA](https://stacks.math.columbia.edu/tag/08JA)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.Cohomology.ModuleSections
open DCAG.SheafOfModules.Tensor (ringSheaf)

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- A K-flat complex that represents `L ∈ D(O)`. -/
def kFlatModel
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  (DCAG.SheafOfModules.exists_kFlat_quasiIso X (kInjectiveModel X L)).choose

/-- The quasi-isomorphism from the chosen K-flat complex to the chosen K-injective one. -/
def kFlatModelMap
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    kFlatModel X L ⟶ kInjectiveModel X L :=
  (DCAG.SheafOfModules.exists_kFlat_quasiIso X (kInjectiveModel X L)).choose_spec.choose

/-- The complex `kFlatModel X L` is K-flat. -/
theorem isKFlat_kFlatModel
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    DCAG.SheafOfModules.IsKFlat X.O (kFlatModel X L) :=
  (DCAG.SheafOfModules.exists_kFlat_quasiIso X
    (kInjectiveModel X L)).choose_spec.choose_spec.1

/-- The morphism `kFlatModelMap X L` is a quasi-isomorphism. -/
instance quasiIso_kFlatModelMap
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    QuasiIso (kFlatModelMap X L) :=
  (DCAG.SheafOfModules.exists_kFlat_quasiIso X
    (kInjectiveModel X L)).choose_spec.choose_spec.2

/-- The class of `kFlatModelMap X L` in `D(O)` is an isomorphism. -/
instance isIso_Q_map_kFlatModelMap
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    IsIso (DerivedCategory.Q.map (kFlatModelMap X L)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 inferInstance

/-- The complex `kFlatModel X L` represents `L`. -/
def kFlatModelIso
    (L : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    DerivedCategory.Q.obj (kFlatModel X L) ≅ L :=
  asIso (DerivedCategory.Q.map (kFlatModelMap X L)) ≪≫ kInjectiveModelIso X L

/-- The isomorphism `H⁰(C, RSheafHom(L, M)) ≅ Hom(L, M)` for `L`, `M ∈ D(O)`. -/
@[stacks 08JA "global sections", sga "6 I 8.1" "partial"]
def derivedSheafHomGlobalSectionsEquiv
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((derivedModuleGlobalSections X).obj
          (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u) ≃+ (L ⟶ M) :=
  (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
        ((derivedModuleGlobalSections X).mapIso
          (derivedSheafHomObjectsModelIso X (kFlatModelIso X L)
            (kInjectiveModelIso X M)))).addCommGroupIsoToAddEquiv).trans
    ((derivedSheafHomGlobalSectionsEquivOfKFlat X (kFlatModel X L) (kInjectiveModel X M)
        (isKFlat_kFlatModel X L)).trans
      (Linear.homCongr ℤ (kFlatModelIso X L) (kInjectiveModelIso X M)).toAddEquiv)

variable (U : X.C)

/-- The isomorphism `H⁰(U, RSheafHom(L, M)) ≅ Hom(L|_U, M|_U)` for `L`, `M ∈ D(O)`. -/
@[stacks 08JA "sections over an object"]
def derivedSheafHomSectionsEquiv
    (L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).obj
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).obj
          (((derivedSheafHomBifunctor X).obj (op L)).obj M)) : Type u) ≃+
      ((SheafOfModules.overFunctor.{u}
          (ringSheaf X.O) U).mapDerivedCategory.obj L ⟶
        (SheafOfModules.overFunctor.{u}
          (ringSheaf X.O) U).mapDerivedCategory.obj M) :=
  (((DerivedCategory.homologyFunctor AddCommGrpCat.{u} 0).mapIso
        ((DCAG.Cohomology.Localization.derivedSectionsOverObject X U).mapIso
          (derivedSheafHomObjectsModelIso X (kFlatModelIso X L)
            (kInjectiveModelIso X M)))).addCommGroupIsoToAddEquiv).trans
    ((derivedSheafHomSectionsEquivOfKFlat X U (kFlatModel X L) (kInjectiveModel X M)
        (isKFlat_kFlatModel X L)).trans
      (Linear.homCongr ℤ (restrictModelIso X U (kFlatModelIso X L))
        (restrictModelIso X U (kInjectiveModelIso X M))).toAddEquiv)

end AlgebraicGeometry.RingedSite

end
