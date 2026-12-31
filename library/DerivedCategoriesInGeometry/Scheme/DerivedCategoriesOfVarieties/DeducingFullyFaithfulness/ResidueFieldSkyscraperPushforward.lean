/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/DeducingFullyFaithfulness/
ResidueFieldSkyscraperPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Sheaves.ClosedImmersion.StalkRingMapSurjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DeducingFullyFaithfulness.DerivedTensorResidueFieldSkyscraper
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# The direct image of the skyscraper sheaf of a residue field

For a closed immersion `i : Z ⟶ X` of schemes and a point `z` of `Z`, `i_* 𝒪_z ≅ 𝒪_{i(z)}`, where
`𝒪_z` is the skyscraper sheaf at `z` with value `κ(z)`.

## Main definitions

* `IsLocalRing.idealResidueFieldRestrictScalarsIso`: a surjection `A → B` of local rings identifies
  the residue fields, as `A`-modules.
* `AlgebraicGeometry.restrictScalarsResidueFieldStalkModuleIso`: the case of the stalk rings of a
  closed immersion.
* `AlgebraicGeometry.pushforwardResidueFieldSkyscraperIso`: the isomorphism above.

## Main results

* `IsLocalRing.maximalIdeal_eq_comap_of_surjective`: a surjection of local rings is local.

## Implementation notes

The residue field is `Ideal.ResidueField` of the maximal ideal, not `IsLocalRing.ResidueField`;
hence `ideal` in the names.

## References

* [Stacks Project, Tag 0G0R](https://stacks.math.columbia.edu/tag/0G0R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open RingedSpaceModuleAdjunction

universe u

namespace IsLocalRing

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
  {φ : A →+* B}

/-- For a surjective homomorphism `A → B` of local rings the maximal ideal of `A` is the preimage of
that of `B`. -/
theorem maximalIdeal_eq_comap_of_surjective (hφ : Function.Surjective φ) :
    maximalIdeal A = (maximalIdeal B).comap φ :=
  (eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective φ hφ)).symm

/-- A surjective homomorphism `A → B` of local rings induces an isomorphism of residue fields. -/
def idealResidueFieldEquivOfSurjective (hφ : Function.Surjective φ) :
    (maximalIdeal A).ResidueField ≃+* (maximalIdeal B).ResidueField :=
  RingEquiv.ofBijective _
    ((RingHom.surjectiveOnStalks_of_surjective hφ).residueFieldMap_bijective
      (maximalIdeal A) (maximalIdeal B) (maximalIdeal_eq_comap_of_surjective hφ))

/-- The isomorphism of residue fields given by a surjective homomorphism `φ : A → B` of local rings
is `A`-linear for the restriction of scalars along `φ`. -/
def idealResidueFieldLinearEquivOfSurjective (hφ : Function.Surjective φ) :
    (maximalIdeal A).ResidueField ≃ₗ[A]
      ((ModuleCat.restrictScalars.{u, u, u} φ).obj
        (ModuleCat.of B (maximalIdeal B).ResidueField)) where
  toFun := idealResidueFieldEquivOfSurjective hφ
  map_add' _ _ := map_add _ _ _
  map_smul' a x := by
    change idealResidueFieldEquivOfSurjective hφ (a • x) =
      φ a • idealResidueFieldEquivOfSurjective hφ x
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    exact congrArg (· * idealResidueFieldEquivOfSurjective hφ x)
      (Ideal.ResidueField.map_algebraMap _ _ φ (maximalIdeal_eq_comap_of_surjective hφ) a)
  invFun := (idealResidueFieldEquivOfSurjective hφ).symm
  left_inv := (idealResidueFieldEquivOfSurjective hφ).left_inv
  right_inv := (idealResidueFieldEquivOfSurjective hφ).right_inv

/-- For a surjective homomorphism `φ : A → B` of local rings, the residue field of `B` with scalars
restricted along `φ` is the residue field of `A`. -/
def idealResidueFieldRestrictScalarsIso (hφ : Function.Surjective φ) :
    (ModuleCat.restrictScalars.{u, u, u} φ).obj
        (ModuleCat.of B (maximalIdeal B).ResidueField) ≅
      ModuleCat.of A (maximalIdeal A).ResidueField :=
  (idealResidueFieldLinearEquivOfSurjective hφ).toModuleIso.symm

end IsLocalRing

namespace AlgebraicGeometry

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (z : Z)

/-- For a closed immersion `i : Z ⟶ X`, the residue field `κ(z)` with scalars restricted along
`𝒪_{X,i(z)} → 𝒪_{Z,z}` is `κ(i(z))`. -/
def restrictScalarsResidueFieldStalkModuleIso :
    (ModuleCat.restrictScalars.{u, u, u}
          (DCAG.RingedSpace.stalkRingMap i.toLRSHom.toShHom z).hom).obj
        (residueFieldStalkModule Z z) ≅
      residueFieldStalkModule X (i.base z) :=
  IsLocalRing.idealResidueFieldRestrictScalarsIso
    (A := ToType (DCAG.StalkRingComparison.stalkRing X (i.base z)))
    (B := ToType (DCAG.StalkRingComparison.stalkRing Z z))
    (DCAG.ClosedImmersion.surjective_stalkRingMap_of_surjective_stalkMap
      i.toLRSHom.toShHom z (i.stalkMap_surjective z))

/-- For a closed immersion `i : Z ⟶ X` of schemes and `z : Z`, the direct image `i_* 𝒪_z` of the
skyscraper sheaf with value `κ(z)` is the skyscraper sheaf `𝒪_{i(z)}` with value `κ(i(z))`. -/
def pushforwardResidueFieldSkyscraperIso :
    (Scheme.Modules.pushforward i).obj (residueFieldSkyscraperSheaf Z z) ≅
      residueFieldSkyscraperSheaf X (i.base z) :=
  DCAG.RingedSpace.pushforwardSkyscraperObjIso i.toLRSHom.toShHom z
      (residueFieldStalkModule Z z) ≪≫
    (SheafOfModules.skyscraperFunctor X.ringCatSheaf (i.base z)).mapIso
      (restrictScalarsResidueFieldStalkModuleIso i z)

end AlgebraicGeometry
