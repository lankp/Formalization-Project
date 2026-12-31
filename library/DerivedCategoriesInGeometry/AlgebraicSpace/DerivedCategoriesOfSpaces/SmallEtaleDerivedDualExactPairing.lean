/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleDerivedDualExactPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedTensorHomDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleLeftTensorHomDiagonal
public import Preliminaries.Categories.Monoidal.ExactPairingOfTensorHomDiagonal
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomDiagonalLeftTensor

/-!
# Perfect complexes on an algebraic space have duals

For a perfect complex `E` on an algebraic space `X` the map `P ⊗ RHom(E, K) ⟶ RHom(E, P ⊗ K)` is an
isomorphism. So `RHom(E, 𝒪_X)` is a left dual of `E` for the derived tensor product.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedDualExactPairing`: the dual in `D(𝒪_X)`.
* `AlgebraicGeometry.Space.quasicoherentDerivedDualExactPairing`: the dual in `D_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect`: the map
  `P ⊗ RHom(M, K) ⟶ RHom(M, P ⊗ K)` is an isomorphism for `M` perfect.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 0E4Q](https://stacks.math.columbia.edu/tag/0E4Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `M` be a perfect complex on an algebraic space. The map `P ⊗ RHom(M, K) ⟶ RHom(M, P ⊗ K)` is
an isomorphism. -/
theorem isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect (X : AlgebraicSpaces B S hS)
    (P M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M) :
    IsIso (CategoryTheory.PullbackInternalHom.leftTensorHomDiagonal
      (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedSheafHom B S hS X)
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X) (smallEtaleDerivedTensorAssociator X)
      P M K) := by
  refine isIso_leftTensorHomDiagonal_of_model X P M K ?_
  rw [← RingedSite.derivedTensorHomDiagonal_eq_leftTensorHomDiagonal]
  exact isIso_derivedTensorHomDiagonal_of_isPerfect B S hS X.1 X.2 _ _ _
    (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X M hM)

/-- For `E` perfect in `D(𝒪_X)`, the complex `RHom(E, 𝒪_X)` as a left dual of `E`. The evaluation is
`RHom(E, 𝒪_X) ⊗ E ⟶ 𝒪_X`. -/
@[instance_reducible]
def smallEtaleDerivedDualExactPairing (X : AlgebraicSpaces B S hS)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    @ExactPairing (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
      _ (smallEtaleDerivedMonoidal X) E
      (((smallEtaleDerivedSheafHom B S hS X).obj (op E)).obj
        (@MonoidalCategoryStruct.tensorUnit _ _
          (smallEtaleDerivedMonoidal X).toMonoidalCategoryStruct)) :=
  @CategoryTheory.PullbackInternalHom.exactPairingOfIsIsoLeftTensorHomDiagonal _ _
    (smallEtaleDerivedMonoidal X) (smallEtaleDerivedSheafHom B S hS X)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X) E
    (isIso_smallEtaleLeftTensorHomDiagonal_of_isPerfect X E E _ hE)

/-- The dual of a perfect complex, as an object of `D_QCoh(𝒪_X)`. -/
def quasicoherentDerivedDual (X : AlgebraicSpaces B S hS)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E.obj) :
    QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2 :=
  ⟨((smallEtaleDerivedSheafHom B S hS X).obj (op E.obj)).obj
      (derivedStructureSheaf B S hS X.1 X.2).obj,
    qcohDerived_smallEtaleDerivedSheafHom_of_isPerfect X _ _ hE
      (derivedStructureSheaf B S hS X.1 X.2).property⟩

/-- For `E` perfect in `D_QCoh(𝒪_X)`, the complex `RHom(E, 𝒪_X)` as a left dual of `E`. -/
@[instance_reducible]
def quasicoherentDerivedDualExactPairing (X : AlgebraicSpaces B S hS)
    (E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E.obj) :
    @ExactPairing _ _ (quasicoherentDerivedMonoidal X) E (quasicoherentDerivedDual X E hE) :=
  quasicoherentDerivedExactPairing X E (quasicoherentDerivedDual X E hE)
    (smallEtaleDerivedDualExactPairing X E.obj hE)

end AlgebraicGeometry.Space

end
