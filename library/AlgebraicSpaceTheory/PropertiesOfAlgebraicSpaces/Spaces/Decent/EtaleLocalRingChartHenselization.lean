/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/EtaleLocalRingChartHenselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic

/-!
# The étale local ring as a strict henselization of a neighborhood stalk

The étale local ring of an algebraic space at a geometric point `x̄` is a strict henselization
of the local ring `𝒪_{U, u}` of a scheme chart at the point under the chosen lift of `x̄`, for
every chosen separable algebraic closure of the residue field of that local ring. For an
elementary étale neighborhood `(U, u)` of the point `x` below `x̄` the lift is the one supplied
by the residue-field point of `u`, so `u` itself is the point at which the stalk is taken.

## Implementation notes

The comparison of Stacks 04KF is already available as
`AlgebraicGeometry.Space.chartStrictHenselizationEquiv`, identifying the étale local ring with
the strict henselization chosen in `AlgebraicGeometry.Space.chartHenselizationTower`; the
algebra structure transported along it is the canonical map of Stacks 05VP, so the comparison
is a map of algebras over the neighborhood stalk by construction. What that tower prescribes as
the residue extension is the separable closure of the residue field inside the field of the
geometric point, and an arbitrary chosen separable closure is matched to it by uniqueness of
separable closures; the two transports are
`IsLocalRing.IsHenselization.of_ringEquiv` and `IsLocalRing.IsHenselization.of_algEquiv`.

For an elementary étale neighborhood the point of the chart scheme at which the stalk is taken
is the image of the closed point of the field spectrum of the geometric point, and the lift
factors through the residue-field point of the distinguished point, whose image is that point.

## References

* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 08HT](https://stacks.math.columbia.edu/tag/08HT)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing

universe u v w

namespace IsLocalRing.IsHenselization

/-- A henselization with a prescribed residue extension is a henselization with respect to any
isomorphic extension of the residue field. -/
theorem of_algEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {L' : Type w} [Field L'] [Algebra (ResidueField R) L']
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [IsHenselization R L Rh] (φ : L' ≃ₐ[ResidueField R] L) :
    IsHenselization R L' Rh where
  henselian := IsHenselization.henselian (R := R) (L := L) (Rh := Rh)
  ind_etale := IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh)
  exists_residueFieldEquiv := by
    obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
    refine ⟨φ.toRingEquiv.trans e, fun y ↦ ?_⟩
    change e (φ (algebraMap (ResidueField R) L' (residue R y))) = _
    rw [φ.commutes]
    exact he y

/-- A ring isomorphic to a henselization of `R`, over `R`, is a henselization of `R`. -/
theorem of_ringEquiv {R : Type u} [CommRing R] [IsLocalRing R]
    {L : Type v} [Field L] [Algebra (ResidueField R) L]
    {Rh : Type*} [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh] [IsHenselization R L Rh]
    {Rh' : Type*} [CommRing Rh'] [IsLocalRing Rh'] [Algebra R Rh'] (ψ : Rh ≃+* Rh')
    (hψ : ∀ r : R, ψ (algebraMap R Rh r) = algebraMap R Rh' r) :
    IsHenselization R L Rh' := by
  have : HenselianLocalRing Rh := IsHenselization.henselian (R := R) (L := L) (Rh := Rh)
  have hloc : IsLocalHom (ψ : Rh →+* Rh') := IsLocalHom.of_surjective _ ψ.surjective
  refine ⟨HenselianLocalRing.of_ringEquiv ψ,
    DCAG.indEtale_of_equiv (RingEquiv.refl R) ψ hψ
      (IsHenselization.ind_etale (R := R) (L := L) (Rh := Rh)), ?_⟩
  obtain ⟨e, he⟩ := IsHenselization.exists_residueFieldEquiv (R := R) (L := L) (Rh := Rh)
  refine ⟨e.trans (ResidueField.mapEquiv (ψ : Rh ≃+* Rh')), fun y ↦ ?_⟩
  change ResidueField.mapEquiv (ψ : Rh ≃+* Rh') (e _) = _
  rw [he y]
  change ResidueField.map (ψ : Rh →+* Rh') (residue Rh (algebraMap R Rh y)) = _
  rw [ResidueField.map_residue]
  exact congrArg (residue Rh') (hψ y)

end IsLocalRing.IsHenselization

end
