/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulRestrictedResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulStrictPerfection
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedIsoOpenSubspace

/-!
# The restriction of a resolution of a quotient and the Koszul complex over an open

Let `X` be a ringed space, `U ⊆ X` open, `M` a sheaf of `O_X`-modules with a K-injective resolution
`I`, and `K` a Koszul complex on `X|_U` resolving a quotient of `O_{X|_U}` isomorphic to `M|_U`.
Then `K` and `I|_U` are isomorphic in `D(O_{X|_U})`.

## Main definitions

* `DCAG.RegularSequence.KoszulChainData.quotientDerivedIso`: in the derived category, a Koszul
  complex whose augmentation is a quasi-isomorphism is the quotient placed in degree zero.
* `DCAG.AlgebraicGeometry.RegularIdealSheaf.koszulRestrictedModelIso`: the isomorphism of `K` and
  `I|_U`.

## References

* [Stacks Project, Tag 0BQY](https://stacks.math.columbia.edu/tag/0BQY)
* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry HomologicalComplex DCAG.ChainComplex
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.RegularSequence.KoszulChainData

open DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

variable {Z : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} Z)
  [HasSheafify (Opens.grothendieckTopology ↥Z) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥Z).WEqualsLocallyBijective AddCommGrpCat.{u}]
  {r : ℕ}
  {A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology ↥Z) (koszulFreeSheaf Rc r)}
  {φ : koszulFreeSheaf Rc r ⟶
    _root_.SheafOfModules.unit (toRingCat (Opens.grothendieckTopology ↥Z) Rc)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-- The Koszul complex presents the quotient of the structure sheaf, placed in degree zero.
The augmentation `DCAG.RegularSequence.KoszulChainData.cochainAugmentation` is a
quasi-isomorphism as soon as the Koszul complex resolves the quotient, hence invertible in the
derived category, and `DCAG.RegularSequence.KoszulChainData.quotientSingleIso` reconciles the
two readings of a complex concentrated in degree zero. -/
def quotientDerivedIso :
    DerivedCategory.Q.obj (cochain Rc K) ≅
      DerivedCategory.Q.obj ((single (StructureSheafModules Rc)
        (ComplexShape.up ℤ) 0).obj (quotient Rc (φ := φ))) :=
  asIso (DerivedCategory.Q.map (cochainAugmentation Rc K)) ≪≫
    DerivedCategory.Q.mapIso (quotientSingleIso Rc (φ := φ))

end DCAG.RegularSequence.KoszulChainData

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.SheafOfModules DCAG.RegularSequence DCAG.RegularSequence.KoszulChainData

attribute [local instance] HasDerivedCategory.standard

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over V) AddCommGrpCat.{u}]
  [∀ V : Opens X.carrier,
    ((Opens.grothendieckTopology X.carrier).over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥(openSubspace U).carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥(openSubspace U).carrier).WEqualsLocallyBijective
    AddCommGrpCat.{u}]
  {r : ℕ}
  {A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
    (Opens.grothendieckTopology ↥(openSubspace U).carrier)
    (koszulFreeSheaf (openSubspace U).sheaf r)}
  {φ : koszulFreeSheaf (openSubspace U).sheaf r ⟶
    _root_.SheafOfModules.unit
      (toRingCat (Opens.grothendieckTopology ↥(openSubspace U).carrier)
        (openSubspace U).sheaf)}
  (K : KoszulChainData.{u, u, u} A φ) [QuasiIso K.augmentation]

/-- Let `M` be a sheaf of `O_X`-modules, `I` a K-injective complex of `O_X`-modules isomorphic to
`M` placed in degree zero in the derived category, and `K` a Koszul chain datum on `X|_U` whose
augmentation is a quasi-isomorphism. If `θ` identifies `M|_U` with the quotient `K` resolves, then
the Koszul cochain complex over `U` and `I|_U` are isomorphic in `D(O_{X|U})`. -/
def koszulRestrictedModelIso (M : _root_.SheafOfModules.{u} (structureSheafRing X))
    (I : CochainComplex (_root_.SheafOfModules.{u} (structureSheafRing X)) ℤ) (hI : I.IsKInjective)
    (e : DerivedCategory.Q.obj
        ((single (_root_.SheafOfModules.{u} (structureSheafRing X)) (ComplexShape.up ℤ) 0).obj M) ≅
      DerivedCategory.Q.obj I)
    (θ : openSubspaceRestrictModule U M ≅ quotient (openSubspace U).sheaf (φ := φ)) :
    DerivedCategory.Q.obj (cochain (openSubspace U).sheaf K) ≅
      DerivedCategory.Q.obj (openSubspaceRestrictComplex U I) :=
  quotientDerivedIso (openSubspace U).sheaf K ≪≫
    DerivedCategory.Q.mapIso
        ((single (StructureSheafModules (openSubspace U).sheaf)
          (ComplexShape.up ℤ) 0).mapIso θ).symm ≪≫
      openSubspaceRestrictSingleDerivedIso U M 0 I hI e

end DCAG.AlgebraicGeometry.RegularIdealSheaf
