/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.Orlov.PointSheaf
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.PointTransformation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProperFiniteHom
public import SchemeTheory.ConstructionsOfSchemes.FieldToResidue
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# The transformations of the identity attached to the closed points of a smooth proper curve

Let `X` be a smooth proper curve over a field `k`. A closed point `x` defines a transformation
`ζ_x : 𝟭 ⟶ [1]` of `D^b_coh(X)` that commutes with the shifts, is nonzero at the skyscraper sheaf
`𝒪_x` and is zero at every indecomposable coherent sheaf not isomorphic to `𝒪_x`
([CS12, proof of Proposition 2.3]).

The shift `[1]` carries the structure `CategoryTheory.shiftFunctorSignedCommShift`, with the sign
`(-1)^(m * n)`, for which it is a triangulated functor.

## Main results

* `AlgebraicGeometry.exists_natTrans_shift_one_pointObject`: the transformation `ζ_x`.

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

/-- A nonzero endomorphism of the image of a simple object under a full functor is an
isomorphism. -/
private theorem isIso_map_of_ne_zero_of_simple {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Preadditive D] (F : C ⥤ D) [F.Full] [F.PreservesZeroMorphisms] {S : C} [Simple S]
    (a : F.obj S ⟶ F.obj S) (h : a ≠ 0) : IsIso a := by
  obtain ⟨g, rfl⟩ := F.map_surjective a
  have := isIso_of_hom_simple (f := g) fun hg ↦ h (by rw [hg, F.map_zero])
  infer_instance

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

omit [IsLocallyNoetherian X] in
variable (X x) in
/-- The residue field of the local ring at `x` is a simple module. -/
theorem simple_residueField_pointRing : Simple (ModuleCat.of (PointRing X x)
    (IsLocalRing.maximalIdeal (PointRing X x)).ResidueField) := by
  let R := PointRing X x
  let I := IsLocalRing.maximalIdeal R
  have hI : I.IsMaximal := IsLocalRing.maximalIdeal.isMaximal R
  have : IsSimpleModule R (R ⧸ I) := isSimpleModule_iff_isCoatom.2 (Ideal.isMaximal_def.1 hI)
  have : IsSimpleModule R I.ResidueField := .congr (LinearEquiv.ofBijective
    (IsScalarTower.toAlgHom R (R ⧸ I) I.ResidueField).toLinearMap
      (Ideal.bijective_algebraMap_quotient_residueField I)).symm
  exact simple_of_isSimpleModule

/-- A nonzero endomorphism of `𝒪_x` is an isomorphism, since the residue field is a simple
module. -/
theorem isIso_of_ne_zero_pointObject {a : pointObject X x hx ⟶ pointObject X x hx} (h : a ≠ 0) :
    IsIso a := by
  have := simple_residueField_pointRing X x
  have : IsIso ((boundedCoherentDerived X).ι.map a) :=
    isIso_map_of_ne_zero_of_simple (pointSkyscraper X x ⋙ singleFunctor X.Modules 0)
      (S := ModuleCat.of _ (IsLocalRing.maximalIdeal (PointRing X x)).ResidueField) a.hom
      fun h' ↦ h (ObjectProperty.hom_ext _ h')
  exact isIso_of_fully_faithful (boundedCoherentDerived X).ι a

/-- The identity of `𝒪_x` is not zero. -/
theorem nontrivial_end_pointObject : Nontrivial (pointObject X x hx ⟶ pointObject X x hx) :=
  ⟨𝟙 _, 0, fun h ↦ not_isZero_stalkFunctor_residueFieldSkyscraperSheaf X x
    ((pointStalk X x).map_isZero (IsZero.of_full_of_faithful_of_isZero (singleFunctor X.Modules 0) _
      ((boundedCoherentDerived X).ι.map_isZero ((IsZero.iff_id_eq_zero _).2 h))))⟩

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

/-- A proper scheme over a field is Noetherian. -/
instance instIsNoetherianLeftOfIsProper : IsNoetherian X.left :=
  isNoetherian_of_locallyOfFiniteType X.hom

/-- The spaces `Hom(𝒪_x, 𝒪_x[n])` are finite-dimensional. -/
theorem finiteDimensional_hom_pointObject {x : X.left} (hx : IsClosed ({x} : Set X.left)) (n : ℤ) :
    letI : Linear k X.left.Modules := modulesLinear k X
    FiniteDimensional k (pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦n⟧) := by
  let : Linear k X.left.Modules := modulesLinear k X
  let ι := (boundedCoherentDerived X.left).ι
  let Z := pointObject X.left x hx
  have : FiniteDimensional k
      (Z.obj ⟶ (ι ⋙ shiftFunctor (DerivedCategory X.left.Modules) n).obj Z) :=
    finiteDimensional_hom_shift_of_isRegular X (isRegular_of_smooth_over_field X.hom)
      Z.property Z.property n
  exact FiniteDimensional.of_injective ((Linear.rightComp k Z.obj ((ι.commShiftIso n).hom.app Z)) ∘ₗ
    ι.mapLinearMap k) fun f g h ↦ ι.map_injective ((cancel_mono _).1 h)

/-- The space `Hom(𝒪_x, 𝒪_x)` is finite-dimensional. -/
theorem finiteDimensional_end_pointObject {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    letI : Linear k X.left.Modules := modulesLinear k X
    FiniteDimensional k (pointObject X.left x hx ⟶ pointObject X.left x hx) := by
  let : Linear k X.left.Modules := modulesLinear k X
  have := finiteDimensional_hom_pointObject X hx 0
  exact this.equiv (Linear.homCongr k (Iso.refl (pointObject X.left x hx))
    ((shiftFunctorZero (BoundedCoherentDerived X.left) ℤ).app (pointObject X.left x hx)))

variable [IsCurve k X.hom]

omit [IsProper X.hom] in
/-- The local ring at a closed point of a smooth curve is a discrete valuation ring. -/
theorem isDiscreteValuationRing_pointRing {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    ∃ _ : IsDomain (PointRing X.left x), IsDiscreteValuationRing (PointRing X.left x) := by
  have := IsCurve.isDiscreteValuationRing_stalk_of_isClosed k X.hom hx
  let e : X.left.presheaf.stalk x ≃+* PointRing X.left x :=
    (DCAG.StalkRingComparison.stalkRingEquiv X.left x).symm
  have : IsDomain (PointRing X.left x) := e.symm.toMulEquiv.isDomain
  exact ⟨this, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e⟩

omit [IsCurve k X.hom] in
/-- Coherent modules on a proper scheme over a field have finite-dimensional endomorphism rings. -/
theorem finiteDimensional_end_of_isCoherent (F : X.left.Modules) (hF : F.IsCoherent) :
    letI : Linear k X.left.Modules := modulesLinear k X
    FiniteDimensional k (F ⟶ F) := by
  let : Linear k X.left.Modules := modulesLinear k X
  have := finiteDimensional_hom_shift_of_isRegular X
    (isRegular_of_smooth_over_field X.hom) (boundedCoherentDerived_single hF)
    (boundedCoherentDerived_single hF) 0
  let S := singleFunctor X.left.Modules 0
  exact FiniteDimensional.of_injective ((Linear.rightComp k (S.obj F)
    ((shiftFunctorZero (DerivedCategory X.left.Modules) ℤ).inv.app (S.obj F))) ∘ₗ
      S.mapLinearMap k) fun f g h ↦ S.map_injective ((cancel_mono _).1 h)

/-- **The transformations `𝟭 ⟶ [1]` of `D^b_coh(X)` attached to a closed point `x`** of a smooth
proper curve.  There is a nonzero `e₀ : 𝒪_x ⟶ 𝒪_x[1]`, the class of the extension
$0 \to \mathcal{O}_x \to \mathcal{O}_{2x} \to \mathcal{O}_x \to 0$, such that for every
endomorphism `a` of `𝒪_x` there is a transformation which commutes with the shifts, is `a ≫ e₀` at
`𝒪_x`, and is zero at every indecomposable coherent sheaf not isomorphic to `𝒪_x`
([CS12, proof of Proposition 2.3]). -/
theorem exists_natTrans_shift_one_pointObject {x : X.left} (hx : IsClosed ({x} : Set X.left)) :
    ∃ e₀ : pointObject X.left x hx ⟶ (pointObject X.left x hx)⟦(1 : ℤ)⟧, e₀ ≠ 0 ∧
      ∀ a : pointObject X.left x hx ⟶ pointObject X.left x hx,
        ∃ ζ : 𝟭 (BoundedCoherentDerived X.left) ⟶
            shiftFunctor (BoundedCoherentDerived X.left) (1 : ℤ),
          NatTrans.CommShift ζ ℤ ∧ ζ.app (pointObject X.left x hx) = a ≫ e₀ ∧
            ∀ K, indecomposableCoherent X.left K → IsEmpty (K ≅ pointObject X.left x hx) →
              ζ.app K = 0 := by
  let : Linear k X.left.Modules := modulesLinear k X
  have hX : IsRegular X.left := isRegular_of_smooth_over_field X.hom
  have hk := finiteDimensional_end_of_isCoherent X
  obtain ⟨_, _⟩ := isDiscreteValuationRing_pointRing X hx
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible (PointRing X.left x)
  let j := quotientSkyscraperIso (X := X.left) ht.maximalIdeal_eq
  have hZ : (quotientSkyscraper t 1).IsCoherent := (coherentModules X.left).prop_of_iso j.symm
    (isCoherent_residueFieldSkyscraperSheaf X.left x hx)
  let i : (⟨_, boundedCoherentDerived_single hZ⟩ : BoundedCoherentDerived X.left) ≅
      pointObject X.left x hx :=
    (boundedCoherentDerived X.left).isoMk ((singleFunctor X.left.Modules 0).mapIso j)
  let e := homShiftOne (Z := ⟨_, boundedCoherentDerived_single hZ⟩)
    (residueExtension (pointSkyscraper X.left x) (mem_nonZeroDivisors_of_ne_zero ht.ne_zero))
  refine ⟨i.inv ≫ e ≫ i.hom⟦(1 : ℤ)⟧', fun h ↦ ?_, fun a ↦ ?_⟩
  · refine homShiftOne_ne_zero (Z := ⟨_, boundedCoherentDerived_single hZ⟩)
      (residueExtension_ne_zero (pointSkyscraper X.left x) ht) (?_ : e = 0)
    rwa [← cancel_epi i.inv, ← cancel_mono (i.hom⟦(1 : ℤ)⟧'), Category.assoc, comp_zero, zero_comp]
  obtain ⟨ζ, hζ, h₁, h₂⟩ := exists_natTrans_shift_one_quotientSkyscraper hX
    (IsCurve.topologicalKrullDim_eq_one (k := k) (f := X.hom)) k hk hx ht hZ
      (i.hom ≫ a ≫ i.inv).hom
  refine ⟨ζ, hζ, ?_, fun K hK hne ↦ h₂ K hK ⟨fun e ↦ hne.elim (e ≪≫ i)⟩⟩
  have h : ζ.app _ = (i.hom ≫ a ≫ i.inv) ≫ e := h₁.trans
    ((boundedCoherentDerived X.left).ι.map_injective (Category.assoc _ _ _))
  rw [← cancel_epi i.hom]
  refine (ζ.naturality i.hom).trans ((congr_arg (· ≫ i.hom⟦(1 : ℤ)⟧') h).trans ?_)
  simp only [Category.assoc]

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

end Curve

end AlgebraicGeometry
