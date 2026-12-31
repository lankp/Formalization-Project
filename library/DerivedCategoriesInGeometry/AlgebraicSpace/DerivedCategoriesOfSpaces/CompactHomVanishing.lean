/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CompactHomVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.CompactGeneration.SquareQcqs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffinePullbackGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CompactLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExtRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisExtTag
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedGlobalSectionsCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.KoszulTruncatedOrthogonality
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# Morphisms from a perfect object into objects bounded far above

Let `X` be a quasi-compact and quasi-separated algebraic space and `P` a perfect, equivalently
compact, object of `D_QCoh(𝒪_X)`. There is an integer `N` such that every morphism `P ⟶ L` into an
object `L` of `D_QCoh(𝒪_X)` with `H^i(L) = 0` for `i > -N` vanishes. This is the half of
Stacks 09MB (1) bounding the degrees from above.

## Main results

* `CategoryTheory.Pretriangulated.upHomVanishing`: the objects `P` with `Hom(P, L) = 0` for every
  `L` of a shift-stable class lying far enough to the left.
* `AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`: the bound.

## References

* [Stacks Project, Tag 09MB](https://stacks.math.columbia.edu/tag/09MB)
* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

/-- The objects `P` of `D(C)` such that `Hom(P, L) = 0` for all `L` satisfying `Q` and lying in
degrees `≤ -N`, for some `N`. -/
def upHomVanishing (Q : ObjectProperty (DerivedCategory C)) : ObjectProperty (DerivedCategory C) :=
  fun P ↦ ∃ N : ℤ, ∀ L : DerivedCategory C, Q L → L.IsLE (-N) → Subsingleton (P ⟶ L)

variable (Q : ObjectProperty (DerivedCategory C)) [Q.IsStableUnderShift ℤ]

/-- `upHomVanishing Q` is stable under retracts. -/
instance : (upHomVanishing Q).IsStableUnderRetracts where
  of_retract {X Y} r := by
    rintro ⟨N, hN⟩
    refine ⟨N, fun L hL hLN ↦ ⟨fun f g ↦ ?_⟩⟩
    have key : ∀ f : X ⟶ L, f = r.i ≫ (r.r ≫ f) := fun f ↦ by
      rw [← Category.assoc, r.retract, Category.id_comp]
    rw [key f, key g, (hN L hL hLN).elim (r.r ≫ f) (r.r ≫ g)]

/-- `upHomVanishing Q` is closed under isomorphisms. -/
instance : (upHomVanishing Q).IsClosedUnderIsomorphisms where
  of_iso e h := (upHomVanishing Q).prop_of_retract
    { i := e.inv, r := e.hom, retract := e.inv_hom_id } h

/-- `upHomVanishing Q` contains a zero object. -/
instance : (upHomVanishing Q).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := DerivedCategory C)
    exact ⟨Z, hZ, 0, fun _ _ _ ↦ ⟨fun f g ↦ hZ.eq_of_src f g⟩⟩

/-- `upHomVanishing Q` is stable under shifts. -/
instance : (upHomVanishing Q).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun P ↦ by
    rintro ⟨N, hN⟩
    refine ⟨N + a, fun L hL hLN ↦ ?_⟩
    have h₁ : (L⟦-a⟧).IsLE (-N) :=
      DerivedCategory.TStructure.t.isLE_shift L (-(N + a)) (-a) (-N) (by lia)
    exact ((shiftEquiv' (DerivedCategory C) a (-a) (by lia)).toAdjunction.homEquiv P L
      ).subsingleton_congr.2 (hN _ (Q.le_shift (-a) L hL) h₁)⟩

/-- `upHomVanishing Q` contains the middle object of a distinguished triangle whose other two
objects it contains. -/
instance : (upHomVanishing Q).IsTriangulatedClosed₂ :=
  ObjectProperty.IsTriangulatedClosed₂.mk' (fun T hT ⟨N₁, h₁⟩ ⟨N₃, h₃⟩ ↦ by
    refine ⟨max N₁ N₃, fun L hL hLN ↦ ⟨fun f g ↦ ?_⟩⟩
    have key : ∀ f : T.obj₂ ⟶ L, ∃ w : T.obj₃ ⟶ L, f = T.mor₂ ≫ w := fun f ↦
      Triangle.yoneda_exact₂ _ hT f ((h₁ L hL
        (DerivedCategory.TStructure.t.isLE_of_le L (-max N₁ N₃) (-N₁) (by lia))).elim _ _)
    obtain ⟨w, rfl⟩ := key f
    obtain ⟨w', rfl⟩ := key g
    rw [(h₃ L hL (DerivedCategory.TStructure.t.isLE_of_le L (-max N₁ N₃) (-N₃)
      (by lia))).elim w w'])

/-- `upHomVanishing Q` is a triangulated subcategory. -/
instance : (upHomVanishing Q).IsTriangulated where

end CategoryTheory.Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

attribute [local instance] smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The bound for one compact object `K` of `D_QCoh(𝒪_X)`. -/
def HomVanishingFarLeft (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (K : DerivedCategory (Modules.{u, u} B S hS X hX)) : Prop :=
  ∃ N : ℤ, ∀ L : DerivedCategory (Modules.{u, u} B S hS X hX), QcohDerived B S hS ⟨X, hX⟩ L →
    L.IsLE (-N) → ∀ f : K ⟶ L, f = 0

/-- The objects of `D(𝒪_X)` with quasi-coherent cohomology are stable under shifts. -/
instance (X : AlgebraicSpaces B S hS) : (QcohDerived B S hS X).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun E hE ↦ qcohDerived_shift E a hE⟩

/-- `HomVanishingFarLeft` is `upHomVanishing` for the objects with quasi-coherent cohomology. -/
theorem homVanishingFarLeft_iff (X : AlgebraicSpaces B S hS)
    (K : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    HomVanishingFarLeft X.1 X.2 K ↔ upHomVanishing (QcohDerived B S hS X) K :=
  ⟨fun ⟨N, h⟩ ↦ ⟨N, fun L hL hLN ↦ ⟨fun f g ↦ (h L hL hLN f).trans (h L hL hLN g).symm⟩⟩,
    fun ⟨N, h⟩ ↦ ⟨N, fun L hL hLN f ↦ (h L hL hLN).elim f 0⟩⟩

/-- **The affine case**: on an affine algebraic space every compact object of `D_QCoh(𝒪_X)` has the
bound, `𝒪_X` having it with `N = 1`. -/
theorem homVanishingFarLeft_of_isAffineSpace {X : AlgebraicSpaces B S hS}
    (hXa : IsAffineSpace B S hS X.1) (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hK : IsCompactObject.{u} K) : HomVanishingFarLeft X.1 X.2 K.obj := by
  obtain ⟨hOc, hOg⟩ := isCompactObject_and_isWeakTriangulatedGenerator_unitQuasicoherent
    (hX := X.2) hXa
  have := ObjectProperty.isStableUnderRetracts_inverseImage (upHomVanishing (QcohDerived B S hS X))
    (QcohDerived B S hS X).ι
  rw [homVanishingFarLeft_iff]
  refine prop_of_isCompactObject_of_isWeakTriangulatedGenerator _ hOc hOg
    ((upHomVanishing (QcohDerived B S hS X)).inverseImage (QcohDerived B S hS X).ι) ?_ K hK
  obtain ⟨T₀, hT₀, ⟨i⟩⟩ := hXa
  have hT := isTerminalChartOfIso (B := B) (S := S) (hS := hS) T₀ i
  have hTa : IsAffineChart B S hS X.1 (chartOfIso B S hS T₀ i) := hT₀
  refine (homVanishingFarLeft_iff X _).1 ⟨1, fun L hL hLN f ↦ ?_⟩
  exact homFromUnit_eq_zero_of_isLE _ hT hTa L hL hLN f

/-- Restriction along an étale morphism preserves the vanishing of the cohomology sheaves above a
degree. -/
theorem isLE_etaleModulePullback_mapDerivedCategory_obj {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsEtale B S hS f.hom) (L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (n : ℤ)
    (hL : L.IsLE n) :
    ((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategory.obj L).IsLE n := by
  rw [DerivedCategory.isLE_iff] at hL ⊢
  intro q hq
  exact ((etaleModulePullback.{u, u} B S hS f hf).map_isZero (hL q hq)).of_iso
    (((etaleModulePullback.{u, u} B S hS f hf).mapDerivedCategoryHomologyIso q).app L)

/-- A shift of an object bounded above by `m` is bounded above by `n` if `m ≤ n + a`. -/
private theorem isLE_shift_of_isLE_of_le {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (L : DerivedCategory C) (a : ℤ) {m n : ℤ} (h : L.IsLE m) (hmn : m ≤ n + a) :
    (L⟦a⟧).IsLE n :=
  have := DerivedCategory.TStructure.t.isLE_shift L m a (m - a) (by lia)
  DerivedCategory.TStructure.t.isLE_of_le _ (m - a) n (by lia)

/-- **The bound after an étale restriction.** Let `j : Z ⟶ W` be étale, quasi-compact and
quasi-separated, and let every compact object of `D_QCoh(𝒪_Z)` have the bound. For a compact object
`K` of `D_QCoh(𝒪_W)` there is `N` such that every morphism `j^*K ⟶ (j^*L)[a]` vanishes for `L` in
`D_QCoh(𝒪_W)` in degrees `≤ a - N`. -/
theorem exists_forall_hom_etaleModulePullback_eq_zero {W Z : AlgebraicSpaces B S hS} (j : Z ⟶ W)
    (hj : IsEtale B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom)
    (hZ : ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2, IsCompactObject.{u} K →
      HomVanishingFarLeft _ _ K.obj)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) (hK : IsCompactObject.{u} K) :
    ∃ N : ℤ, ∀ L : DerivedCategory (Modules.{u, u} B S hS W.1 W.2), QcohDerived B S hS W L →
      ∀ a n : ℤ, L.IsLE n → n ≤ -N + a →
        ∀ f : (etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj K.obj ⟶
          ((etaleModulePullback.{u, u} B S hS j hj).mapDerivedCategory.obj L)⟦a⟧, f = 0 := by
  obtain ⟨N, hN⟩ := hZ _
    (isCompactObject_quasicoherentDerivedEtalePullback_obj B S hS _ hj hjqc hjqs hK)
  exact ⟨N, fun L hL a n hn hle f ↦
    hN _ (qcohDerived_shift _ _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ L hL))
      (isLE_shift_of_isLE_of_le _ _
        (isLE_etaleModulePullback_mapDerivedCategory_obj j hj L _ hn) hle) f⟩

section Step

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}

/-- **Morphisms on an elementary distinguished square.** Let `(U ⊆ W, V ⟶ W)` be an elementary
distinguished square. A morphism `K ⟶ L` in `D(𝒪_W)` is zero if every morphism `K ⟶ L` on `U` and on
`V` and every morphism `K ⟶ L[-1]` on `U ×_W V` is. -/
theorem hom_eq_zero_of_isElementaryDistinguishedSquare
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (K L : DerivedCategory (Modules.{u, u} B S hS W.1 W.2))
    (hU : ∀ f : (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj K ⟶
      ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj L)⟦(-1 : ℤ) + 1⟧, f = 0)
    (hV : ∀ f : (etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj K ⟶
      ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
        (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj L)⟦(-1 : ℤ) + 1⟧, f = 0)
    (hP : ∀ f : (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
            (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj K) ⟶
      ((etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
            (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj L))⟦(-1 : ℤ)⟧, f = 0)
    (f : K ⟶ L) : f = 0 := by
  obtain ⟨res, dif, bd, hex⟩ :=
    exists_mayerVietoris_derivedHom_longExactSequence_of_eds_lowerShriek B S hS hsq K L
  have h0 : ((-1 : ℤ) + 1) = 0 := by norm_num
  let x : K ⟶ L⟦(-1 : ℤ) + 1⟧ := f ≫ (shiftFunctorZero' _ ((-1 : ℤ) + 1) h0).inv.app L
  obtain ⟨y, hy⟩ := ((hex (-1)).2.2 x).1 (Prod.ext (hU _) (hV _))
  let e : (etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
      (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory ≅
      (etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
        (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory ⋙
      (etaleModulePullback.{u, u} B S hS (edsFst B S hS hsq)
        (isEtale_edsFst B S hS hsq)).mapDerivedCategory :=
    (Dualizing.mapDerivedCategoryCompNatIso _ _ _ (edsFactorIsoOpen B S hS hsq)).symm
  have hy0 : y = 0 := by
    let φ := Iso.homCongr (e.app K) ((shiftFunctor _ (-1 : ℤ)).mapIso (e.app L))
    exact (φ.subsingleton_congr.2 ⟨fun a b ↦ (hP a).trans (hP b).symm⟩).elim _ _
  have hx : x = 0 := by rw [← hy, hy0, map_zero]
  have : f = x ≫ (shiftFunctorZero' _ ((-1 : ℤ) + 1) h0).hom.app L := by
    simp only [x, Category.assoc, Iso.inv_hom_id_app]
    exact (Category.comp_id f).symm
  rw [this, hx, zero_comp]

/-- A common bound for the three pieces of an elementary distinguished square. -/
private theorem exists_neg_le_of_three (a b c : ℤ) :
    ∃ m : ℤ, -m ≤ -a + (-1 + 1) ∧ -m ≤ -b + (-1 + 1) ∧ -m ≤ -c + -1 :=
  ⟨max a (max b (c + 1)), by lia⟩

/-- **The induction step.** Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `W`
quasi-separated, `U` quasi-compact and `V` affine. If every compact object of `D_QCoh` on `U`, on
`V` and on `U ×_W V` has the bound, then so does every compact object of `D_QCoh(𝒪_W)`. -/
theorem homVanishingFarLeft_of_eds
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) (hVa : IsAffineSpace B S hS V)
    (hUqc : IsQuasiCompactSpace B S hS Uo.toFunctor)
    (hWqs : IsAbsolutelyQuasiSeparated B S hS W.1)
    (hU : ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS (edsOpen B S hS hsq).1
      (edsOpen B S hS hsq).2, IsCompactObject.{u} K → HomVanishingFarLeft _ _ K.obj)
    (hV : ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS (edsEtale B S hS hsq).1
      (edsEtale B S hS hsq).2, IsCompactObject.{u} K → HomVanishingFarLeft _ _ K.obj)
    (hP : ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS (edsInter B S hS hsq).1
      (edsInter B S hS hsq).2, IsCompactObject.{u} K → HomVanishingFarLeft _ _ K.obj)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) (hK : IsCompactObject.{u} K) :
    HomVanishingFarLeft W.1 W.2 K.obj := by
  have hVqc : IsQuasiCompactSpace B S hS V := hVa.isQuasiCompactSpace
  have hVqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hVa
  have hUq := isQuasiCompact_edsOpenHom B S hS (hsq := hsq) hWqs hUqc
  have hUs := isQuasiSeparated_edsOpenHom B S hS hsq
  have hPqc := isQuasiCompactSpace_edsInter B S hS (hsq := hsq) hUqc hVqc hWqs
  obtain ⟨NU, hNU⟩ := exists_forall_hom_etaleModulePullback_eq_zero (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq) hUq hUs hU K hK
  obtain ⟨NV, hNV⟩ := exists_forall_hom_etaleModulePullback_eq_zero (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq) (isQuasiCompact_edsEtaleHom B S hS (hsq := hsq) hWqs hVqc)
    (isQuasiSeparated_edsEtaleHom B S hS (hsq := hsq) hVqs) hV K hK
  obtain ⟨NP, hNP⟩ := exists_forall_hom_etaleModulePullback_eq_zero (edsFst B S hS hsq)
    (isEtale_edsFst B S hS hsq) (isQuasiCompact_edsFst B S hS (hsq := hsq) hWqs hPqc)
    (isQuasiSeparated_edsFst B S hS (hsq := hsq) hVqs) hP _
    (isCompactObject_quasicoherentDerivedEtalePullback_obj B S hS _
      (isEtale_edsOpenHom B S hS hsq) hUq hUs hK)
  obtain ⟨M, h₁, h₂, h₃⟩ : ∃ M : ℤ, -M ≤ -NU + (-1 + 1) ∧ -M ≤ -NV + (-1 + 1) ∧ -M ≤ -NP + -1 :=
    exists_neg_le_of_three NU NV NP
  exact ⟨M, fun L hL hLN f ↦
    hom_eq_zero_of_isElementaryDistinguishedSquare hsq K.obj L
      (hNU L hL _ _ hLN h₁) (hNV L hL _ _ hLN h₂)
      (hNP _ (derivedQuasicoherent_etaleModulePullback B S hS _ _ L hL) _ _
        (isLE_etaleModulePullback_mapDerivedCategory_obj (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) L _ hLN) h₃) f⟩

end Step

attribute [-instance] CategoryTheory.Limits.Types.instHasPushoutsType in
/-- **Morphisms from a compact object into objects far to the left vanish** (half of Stacks 09MB
(1)). Let `X` be a quasi-compact and quasi-separated algebraic space and `K` a compact object of
`D_QCoh(𝒪_X)`. There is `N` such that every morphism `K ⟶ L` into an object `L` of `D_QCoh(𝒪_X)`
with `H^i(L) = 0` for `i > -N` is zero. -/
theorem exists_hom_eq_zero_of_isCompactObject (X : AlgebraicSpaces B S hS)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hK : IsCompactObject.{u} K) :
    HomVanishingFarLeft X.1 X.2 K.obj :=
  qcqs_induction_on_self B S hS X hqc hqs
    (fun Z _ ↦ ∀ hZ' : IsAlgebraicSpace B S hS Z,
      ∀ K : QuasicoherentDerivedCategory.{u, u} B S hS Z hZ', IsCompactObject.{u} K →
        HomVanishingFarLeft Z hZ' K.obj)
    (fun _ hV hZ' K hK ↦ homVanishingFarLeft_of_isAffineSpace (X := ⟨_, hZ'⟩) hV K hK)
    (fun _ _ _ _ _ hsq _ hWqs hUqc hVa hPU hPV hPP _ K hK ↦
      homVanishingFarLeft_of_eds hsq hVa hUqc hWqs
        (hPU hsq.isOpenSubspace.1) (hPV hsq.isAlgebraicSpace) (hPP (edsInter B S hS hsq).2) K hK)
    X.2 K hK

end AlgebraicGeometry.Space

end
