/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/TorAmplitude/DerivedTensorStalk.lean and
StacksFrontier/AlgebraicGeometry/PseudoCoherent/TorAmplitudeStalkwise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Preliminaries.CohomologyOfSheaves.KFlat.Representative
public import Preliminaries.CohomologyOfSheaves.KFlat.StalkCriterion
public import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product and stalks

Let `R` be a sheaf of commutative rings on a topological space `X`. The stalk of `E ⊗^L_R F` at a
point `x` is `E_x ⊗^L_{R_x} F_x`. Hence `E` has Tor amplitude in `[a, b]` if and only if all its
stalks have.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorStalk.stalkDerivedTensor`: the derived tensor product over the
  stalk of `R` at a point.
* `DCAG.SheafOfModules.DerivedTensorStalk.derivedStalkTensorIso`: the stalk of a derived tensor
  product.

## Main results

* `DCAG.SheafOfModules.DerivedTensorStalk.hasTorAmplitudeIn_canonical_iff_forall_stalk`: Tor
  amplitude and stalks.

## References

* [The Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules (stalkFunctor stalkComplex)
open DCAG.DerivedTensor.RingedSite (Modules canonicalDerivedTensorProduct)

universe u d

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.SheafOfModules.DerivedTensorStalk

variable {X : TopCat.{u}}
  (R : CategoryTheory.Sheaf.{u, u, u, u + 1} (Opens.grothendieckTopology X) CommRingCat.{u})
  (x : X)

/-- The stalk functor is additive. Stated here for `Tensor.ringSheaf R`, where instance search does
not find it. -/
local instance instAdditiveStalkFunctor :
    (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).Additive :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_additive _ x

/-- The stalk functor preserves finite limits, stated for `Tensor.ringSheaf R`. -/
local instance instPreservesFiniteLimitsStalkFunctor :
    PreservesFiniteLimits (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesFiniteLimits _ x

/-- The stalk functor preserves colimits, stated for `Tensor.ringSheaf R`. -/
local instance instPreservesColimitsStalkFunctor :
    PreservesColimits (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits _ x

/-- Stated here because instance search does not find it below a quantifier over modules. -/
local instance instWEqualsLocallyBijectiveOpens (X : TopCat.{u}) :
    (Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  inferInstance

/-- The derived tensor product over the stalk of `R` at `x`. -/
def stalkDerivedTensor :
    DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (Tensor.ringSheaf.{u, u, u} R).obj x)) ⥤
      DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
        (Tensor.ringSheaf.{u, u, u} R).obj x)) ⥤
        DerivedCategory (ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u})
          (Tensor.ringSheaf.{u, u, u} R).obj x)) :=
  (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
    (TopCat.Presheaf.stalk (C := RingCat.{u}) (Tensor.ringSheaf.{u, u, u} R).obj x)).tensor

variable [HasDerivedCategory.{d} (Modules R)]

/-- The derived stalk of a complex is the class of the complex of its stalks. -/
def derivedStalkQIso (K : CochainComplex (Modules R) ℤ) :
    (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (DerivedCategory.Q.obj K) ≅
      DerivedCategory.Q.obj (stalkComplex R x K) :=
  (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategoryFactors.app K

/-- For K-flat complexes `K` and `P`, the stalk of `K ⊗^L P` is the derived tensor product of the
stalks. -/
def derivedTensorStalkIsoOfKFlat (K P : CochainComplex (Modules R) ℤ) (hK : KFlat R K)
    (hP : KFlat R P) :
    ((stalkDerivedTensor R x).obj
          ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
            (DerivedCategory.Q.obj K))).obj
        ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
          (DerivedCategory.Q.obj P)) ≅
      (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct R).tensor.obj (DerivedCategory.Q.obj K)).obj
          (DerivedCategory.Q.obj P)) :=
  ((stalkDerivedTensor R x).mapIso (derivedStalkQIso R x K)).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso (derivedStalkQIso R x P) ≪≫
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct _).comparison
      (stalkComplex R x K) (stalkComplex R x P)
      ((KFlatStalkCriterion.kFlat_iff_stalkwise R K).1 hK x)
      ((KFlatStalkCriterion.kFlat_iff_stalkwise R P).1 hP x) ≪≫
    (DerivedCategory.Q.mapIso (KFlatStalkCriterion.stalkTensorComplexIso R x K P)).symm ≪≫
    (derivedStalkQIso R x (((Tensor.tensorComplex R).obj K).obj P)).symm ≪≫
    (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.mapIso
      ((canonicalDerivedTensorProduct R).comparison K P hK hP).symm

/-- The stalk of `E ⊗^L F` at `x` is `E_x ⊗^L F_x`. -/
def derivedStalkTensorIso (E F : DerivedCategory (Modules R)) :
    ((stalkDerivedTensor R x).obj
          ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj E)).obj
        ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj F) ≅
      (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj
        (((canonicalDerivedTensorProduct R).tensor.obj E).obj F) :=
  let G := (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory
  let T := (canonicalDerivedTensorProduct R).tensor
  ((stalkDerivedTensor R x).mapIso (G.mapIso (kFlatModelIso R E).symm)).app _ ≪≫
    ((stalkDerivedTensor R x).obj _).mapIso (G.mapIso (kFlatModelIso R F).symm) ≪≫
    derivedTensorStalkIsoOfKFlat R x (kFlatModel R E) (kFlatModel R F)
      (kFlat_kFlatModel R E) (kFlat_kFlatModel R F) ≪≫
    G.mapIso ((T.mapIso (kFlatModelIso R E)).app _ ≪≫ (T.obj E).mapIso (kFlatModelIso R F))

/-- For an `R`-module `F`, the stalk of `H^i(E ⊗^L F[0])` at `x` is `H^i(E_x ⊗^L F_x[0])`. -/
private def homologyStalkTensorIso (E : DerivedCategory (Modules R)) (F : Modules R) (i : ℤ) :
    (DerivedCategory.homologyFunctor _ i).obj
        (((stalkDerivedTensor R x).obj
          ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).mapDerivedCategory.obj E)).obj
            ((DerivedCategory.singleFunctor _ 0).obj
              ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).obj F))) ≅
      (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x).obj
        ((DerivedCategory.homologyFunctor _ i).obj
          (((canonicalDerivedTensorProduct R).tensor.obj E).obj
            ((DerivedCategory.singleFunctor _ 0).obj F))) :=
  let G := stalkFunctor (Tensor.ringSheaf.{u, u, u} R) x
  (DerivedCategory.homologyFunctor _ i).mapIso
      (((stalkDerivedTensor R x).obj _).mapIso
          ((G.mapDerivedCategorySingleFunctor 0).app F).symm ≪≫
        derivedStalkTensorIso R x E _) ≪≫
    (G.mapDerivedCategoryHomologyIso i).app _

/-- An object of `D(R)` has Tor amplitude in `[a, b]` if and only if its stalk at every point has.
-/
@[stacks 09U9]
theorem hasTorAmplitudeIn_canonical_iff_forall_stalk (E : DerivedCategory (Modules R)) (a b : ℤ) :
    DerivedCategory.HasTorAmplitudeIn (canonicalDerivedTensorProduct R).tensor E a b ↔
      ∀ y : X, DerivedCategory.HasTorAmplitudeIn (stalkDerivedTensor R y)
        ((stalkFunctor (Tensor.ringSheaf.{u, u, u} R) y).mapDerivedCategory.obj E) a b := by
  refine ⟨fun h y N i hi ↦ ?_, fun h F i hi ↦
    (AlgebraicGeometry.SheafOfModules.isZero_iff_forall_isZero_stalkFunctor_obj _ _).2
      fun y ↦ (homologyStalkTensorIso R y E F i).isZero_iff.1 (h y _ i hi)⟩
  exact ((homologyStalkTensorIso R y E _ i).isZero_iff.2
    (Functor.map_isZero (stalkFunctor (Tensor.ringSheaf.{u, u, u} R) y) (h _ i hi))).of_iso
    ((DerivedCategory.homologyFunctor _ i).mapIso
      (((stalkDerivedTensor R y).obj _).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso
        ((AlgebraicGeometry.SheafOfModules.skyscraperStalkIso _ y).app N).symm)))

end DCAG.SheafOfModules.DerivedTensorStalk

end
