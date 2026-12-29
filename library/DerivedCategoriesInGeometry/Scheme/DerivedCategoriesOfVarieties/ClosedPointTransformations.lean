/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProperFiniteHom
public import SchemeTheory.EtaleCohomology.Trace.PointCountMonotone
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# The transformations of the identity attached to the closed points of a smooth proper curve

Let `X` be a smooth proper curve over a field `k`. A closed point `x` defines a transformation
`ζ_x : 𝟭 ⟶ [1]` of `D^b_coh(X)` that commutes with the shifts, is nonzero at the skyscraper sheaf
`𝒪_x` and is zero at every indecomposable coherent sheaf not isomorphic to `𝒪_x`
([CS12, proof of Proposition 2.3]). No finite-dimensional space of transformations contains all of
them.

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main results

* `AlgebraicGeometry.exists_natTrans_shift_one_pointObject`: the transformation `ζ_x`.
* `AlgebraicGeometry.exists_natTrans_shift_one_notMem`: for a finite-dimensional space `V` of
  transformations `𝟭 ⟶ [1]`, there is a transformation that commutes with the shifts and is not in
  `V`.

## References

* [CS12] A. Canonaco, P. Stellari, *Non-uniqueness of Fourier–Mukai kernels*, Proposition 2.3.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DerivedCategoryB
open AlgebraicGeometry.Scheme.Modules DerivedCategory
open DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard shiftFunctorSignedCommShift

section PointObject

variable (X : Scheme.{u}) [IsLocallyNoetherian X] (x : X) (hx : IsClosed ({x} : Set X))

/-- The skyscraper sheaf `𝒪_x` at a closed point `x`, as an object of `D^b_coh(X)`. -/
def pointObject : BoundedCoherentDerived X :=
  ⟨(singleFunctor X.Modules 0).obj (residueFieldSkyscraperSheaf X x),
    boundedCoherentDerived_single (isCoherent_residueFieldSkyscraperSheaf X x hx)⟩

variable {X x}

/-- The residue field of `𝒪_{X,x}` is `𝒪_{X,x} ⧸ (t)`, for a generator `t` of the maximal ideal. -/
def quotientEquivResidueField {t : PointRing X x}
    (ht : IsLocalRing.maximalIdeal (PointRing X x) = Ideal.span {t}) :
    (PointRing X x ⧸ Ideal.span {t ^ 1}) ≃ₗ[PointRing X x]
      (IsLocalRing.maximalIdeal (PointRing X x)).ResidueField :=
  (Submodule.quotEquivOfEq _ _ (by rw [pow_one, ht])).trans (LinearEquiv.ofBijective
    (IsScalarTower.toAlgHom (PointRing X x)
      (PointRing X x ⧸ IsLocalRing.maximalIdeal (PointRing X x)) _).toLinearMap
    (Ideal.bijective_algebraMap_quotient_residueField _))

/-- The skyscraper sheaf `𝒪_x` is the skyscraper sheaf with value `𝒪_{X,x} ⧸ (t)`, for a generator
`t` of the maximal ideal. -/
def quotientSkyscraperIso {t : PointRing X x}
    (ht : IsLocalRing.maximalIdeal (PointRing X x) = Ideal.span {t}) :
    quotientSkyscraper t 1 ≅ residueFieldSkyscraperSheaf X x :=
  (pointSkyscraper X x).mapIso (quotientEquivResidueField ht).toModuleIso

omit [IsLocallyNoetherian X] in
/-- Let `x` be a closed point. The stalk of the skyscraper sheaf `𝒪_x` at every point `y ≠ x` is
zero. -/
theorem isZero_pointStalk_residueFieldSkyscraperSheaf (hx : IsClosed ({x} : Set X)) {y : X}
    (hy : y ≠ x) : IsZero ((pointStalk X y).obj (residueFieldSkyscraperSheaf X x)) :=
  isZero_stalkFunctor_residueFieldSkyscraperSheaf_of_ne X x hx hy

/-- The skyscraper sheaves at different closed points are not isomorphic. -/
theorem isEmpty_pointObject_iso {y : X} (hy : IsClosed ({y} : Set X)) (hxy : x ≠ y) :
    IsEmpty (pointObject X x hx ≅ pointObject X y hy) := by
  refine ⟨fun e ↦ ?_⟩
  let i := (singleFunctor X.Modules 0).preimageIso
    ((boundedCoherentDerived X).ι.mapIso e)
  exact not_isZero_stalkFunctor_residueFieldSkyscraperSheaf X x
    ((isZero_pointStalk_residueFieldSkyscraperSheaf hy hxy).of_iso ((pointStalk X x).mapIso i))

end PointObject

section Curve

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom] [Smooth X.hom]
  [IsCurve k X.hom]

/-- A proper scheme over a field is Noetherian. -/
instance isNoetherian_left_of_isProper : IsNoetherian X.left :=
  isNoetherian_of_locallyOfFiniteType X.hom

omit [IsProper X.hom] in
/-- The local ring at a closed point of a smooth curve is a discrete valuation ring. -/
theorem isDiscreteValuationRing_pointRing {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    ∃ _ : IsDomain (PointRing X.left x), IsDiscreteValuationRing (PointRing X.left x) := by
  have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed k X.hom hx
  let e : X.left.presheaf.stalk x ≃+* PointRing X.left x :=
    (DCAG.StalkRingComparison.stalkRingEquiv X.left x).symm
  have : IsDomain (PointRing X.left x) := e.symm.toMulEquiv.isDomain
  exact ⟨this, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩

/-- **The transformation `ζ_x : 𝟭 ⟶ [1]` of `D^b_coh(X)` attached to a closed point `x`** of a
smooth proper curve: it commutes with the shifts, it is nonzero at `𝒪_x`, and it is zero at every
indecomposable coherent sheaf not isomorphic to `𝒪_x` ([CS12, proof of Proposition 2.3]). -/
theorem exists_natTrans_shift_one_pointObject {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    ∃ ζ : 𝟭 (BoundedCoherentDerived X.left) ⟶
        shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ),
      NatTrans.CommShift ζ ℤ ∧ ζ.app (pointObject X.left x hx) ≠ 0 ∧
        ∀ K, indecomposableCoherent X.left K → IsEmpty (K ≅ pointObject X.left x hx) →
          ζ.app K = 0 := by
  let : Linear k X.left.Modules := modulesLinear k X
  have hX : IsRegular X.left := isRegular_of_smooth_over_field X.hom
  have hk (F : X.left.Modules) (hF : F.IsCoherent) : FiniteDimensional k (F ⟶ F) := by
    have := finiteDimensional_hom_shift_of_isRegular X hX (boundedCoherentDerived_single hF)
      (boundedCoherentDerived_single hF) 0
    let S := singleFunctor X.left.Modules 0
    exact FiniteDimensional.of_injective ((Linear.rightComp k (S.obj F)
      ((shiftFunctorZero (DerivedCategory X.left.Modules) ℤ).inv.app (S.obj F))) ∘ₗ
        S.mapLinearMap k) fun f g h ↦ S.map_injective ((cancel_mono _).1 h)
  obtain ⟨_, _⟩ := isDiscreteValuationRing_pointRing X hx
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (PointRing X.left x)
  let j := quotientSkyscraperIso (X := X.left) ht.maximalIdeal_eq
  have hZ : (quotientSkyscraper t 1).IsCoherent := (coherentModules X.left).prop_of_iso j.symm
    (isCoherent_residueFieldSkyscraperSheaf X.left x hx)
  obtain ⟨ζ, hζ, h₁, h₂⟩ := exists_natTrans_shift_one_quotientSkyscraper hX
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := X.hom)) k hk hx ht hZ
  let i : (⟨_, boundedCoherentDerived_single hZ⟩ : BoundedCoherentDerived X.left) ≅
      pointObject X.left x hx :=
    (boundedCoherentDerived X.left).isoMk ((singleFunctor X.left.Modules 0).mapIso j)
  refine ⟨ζ, hζ, fun h ↦ h₁ ?_, fun K hK hne ↦ h₂ K hK ⟨fun e ↦ hne.elim (e ≪≫ i)⟩⟩
  rw [← cancel_mono (i.hom⟦(1 : ℤ)⟧'), zero_comp]
  exact (ζ.naturality i.hom).symm.trans ((congr_arg (i.hom ≫ ·) h).trans comp_zero)

omit [IsProper X.hom] in
/-- The skyscraper sheaf `𝒪_x` is an indecomposable coherent sheaf. -/
theorem indecomposableCoherent_pointObject {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    indecomposableCoherent X.left (pointObject X.left x hx) := by
  obtain ⟨_, _⟩ := isDiscreteValuationRing_pointRing X hx
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (PointRing X.left x)
  let j := quotientSkyscraperIso (X := X.left) ht.maximalIdeal_eq
  have hj : (quotientSkyscraper t 1).IsCoherent := (coherentModules X.left).prop_of_iso j.symm
    (isCoherent_residueFieldSkyscraperSheaf X.left x hx)
  exact indecomposableCoherent_iff.2 ⟨quotientSkyscraper t 1,
    ⟨hj, indecomposable_quotientSkyscraper ht⟩, ⟨(singleFunctor X.left.Modules 0).mapIso j⟩⟩

/-- **No finite-dimensional space contains all transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` that
commute with the shifts**, for a smooth proper curve `X` over a field: the transformations `ζ_x`
attached to the infinitely many closed points are linearly independent. -/
theorem exists_natTrans_shift_one_notMem :
    letI : Linear k X.left.Modules := modulesLinear k X
    ∀ (V : Submodule k (𝟭 (BoundedCoherentDerived X.left) ⟶
        shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ))) [FiniteDimensional k V],
      ∃ ζ : 𝟭 (BoundedCoherentDerived X.left) ⟶
          shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ),
        NatTrans.CommShift ζ ℤ ∧ ζ ∉ V := by
  let : Linear k X.left.Modules := modulesLinear k X
  intro V _
  choose ζ hζ h₁ h₂ using fun x : closedPoints X.left ↦
    exists_natTrans_shift_one_pointObject X (mem_closedPoints_iff.1 x.2)
  have : Infinite (closedPoints X.left) :=
    (DCAG.EtaleCohomology.infinite_closedPoints_of_isCurve (k := k) X.hom).to_subtype
  obtain ⟨x, hx⟩ := exists_notMem_of_app_ne_zero
    (fun x : closedPoints X.left ↦ pointObject X.left x.1 (mem_closedPoints_iff.1 x.2)) ζ h₁
    (fun x y hxy ↦ h₂ x _ (indecomposableCoherent_pointObject X _)
      (isEmpty_pointObject_iso _ _ fun h ↦ hxy (Subtype.ext h.symm))) V
  exact ⟨ζ x, hζ x, hx⟩

end Curve

end AlgebraicGeometry
