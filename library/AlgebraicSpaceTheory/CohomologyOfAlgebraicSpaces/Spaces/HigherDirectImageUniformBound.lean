/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HigherDirectImageUniformBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtensionAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteMorphismSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingSpacesGraph
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisRightDerived
public import Preliminaries.DerivedCategories.WeakSerreRightDerivedOfAcyclicComplex
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# A uniform vanishing bound for higher direct images

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over `S` with
`Y` quasi-compact.  There is an integer `N` such that for every base change `f' : X' ⟶ Y'` of `f`
and every quasi-coherent module `𝓕'` on `X'` one has `R^q f'_*𝓕' = 0` for `q ≥ N`.

For affine `Y` this follows by induction along elementary distinguished squares, with the
Mayer–Vietoris sequence.  In general one passes to an affine étale cover of `Y`.

## Main definitions

* `IsUniformHigherDirectImageBound`: `N` is such a bound for `f`.

## Main results

* `isZero_of_isZero_etaleModulePullback_of_isSurjective`: a surjective étale morphism detects the
  zero module.
* `isZero_rightDerived_modulePushforward_succ_of_eds`: vanishing of higher direct images across an
  elementary distinguished square.
* `exists_isUniformHigherDirectImageBound`: a bound exists.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03F3, 03H6, 03LX, 072C, 073G, 073H, 08GN,
  08GP, 08GW, 08JK
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

/-! ### Sections over an object covered by objects with no sections -/

namespace CategoryTheory.Sheaf

/-- A sheaf has zero sections over an object that is covered by objects over which it has zero
sections. -/
theorem isZero_obj_of_mem_of_forall_isZero {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {A : Type*} [Category* A] [Preadditive A] (F : Sheaf J A)
    {V : C} {R : Sieve V} (hR : R ∈ J V)
    (h : ∀ ⦃W : C⦄ (g : W ⟶ V), R g → IsZero (F.obj.obj (Opposite.op W))) :
    IsZero (F.obj.obj (Opposite.op V)) := by
  rw [IsZero.iff_id_eq_zero]
  obtain ⟨_, -, hu⟩ := F.property (F.obj.obj (Opposite.op V)) R hR
    (fun W _ _ ↦ (0 : F.obj.obj (Opposite.op V) ⟶ F.obj.obj (Opposite.op W))) (by
    intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ w
    exact (h (g₁ ≫ f₁) (R.downward_closed h₁ g₁)).eq_of_tgt _ _)
  exact (hu _ (by intro W g hg; exact (h g hg).eq_of_tgt _ _)).trans
    (hu _ (by intro W g hg; exact (h g hg).eq_of_tgt _ _)).symm

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.Space

open CategoryTheory.PushforwardMayerVietoris

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Detecting the zero module along a surjective étale morphism -/

/-- A chart of `Y` with a morphism to the chart `T ⟶ Z ⟶ Y`, for an étale `c : Z ⟶ Y` and an étale
chart `t : T ⟶ Z`, is the image of a chart of `Z`. -/
private theorem exists_smallEtalePostcomp_iso_of_hom {Z Y : AlgebraicSpaces B S hS} (c : Z ⟶ Y)
    (hc : IsEtale B S hS c.hom) {T : BigFppfOver B S hS} (t : yoneda.obj T ⟶ Z.1)
    (ht : IsEtale B S hS t) (W : SmallEtale B S hS Y.1)
    (φ : W ⟶ ⟨CostructuredArrow.mk (t ≫ c.hom),
      (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_comp B S hS ht hc)⟩) :
    ∃ W' : SmallEtale B S hS Z.1, Nonempty ((smallEtalePostcomp B S hS c hc).obj W' ≅ W) := by
  have hW' : IsEtale B S hS (yoneda.map φ.hom.left ≫ t) :=
    isEtale_of_presheaf_etale B S hS (etale_comp_of_scheme B S hS φ.hom.left t
      (etale_toScheme_toOver_map B S hS Y.1 φ) (presheaf_etale_of_isEtale B S hS ht))
  refine ⟨⟨CostructuredArrow.mk (yoneda.map φ.hom.left ≫ t),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1 hW'⟩,
    ⟨ObjectProperty.isoMk _ (CostructuredArrow.isoMk (Iso.refl _) ?_)⟩⟩
  exact (Category.id_comp W.1.hom).trans
    ((CostructuredArrow.w φ.hom).symm.trans (Category.assoc _ t c.hom).symm)

/-- Let `c : Z ⟶ Y` be étale and surjective.  An `𝒪_Y`-module `M` with `c^*M = 0` is zero. -/
theorem isZero_of_isZero_etaleModulePullback_of_isSurjective {Z Y : AlgebraicSpaces B S hS}
    (c : Z ⟶ Y) (hc : IsEtale B S hS c.hom) (hsurj : IsSurjective B S hS c.hom)
    (M : Modules.{u, u} B S hS Y.1 Y.2)
    (hM : IsZero ((etaleModulePullback.{u, u} B S hS c hc).obj M)) : IsZero M := by
  obtain ⟨T, t, htsurj, htet⟩ := Z.2.exists_atlas
  have ht : IsEtale B S hS t := (isEtale_iff_presheaf_of_yoneda B S hS t).2 htet
  let U : SmallEtale B S hS Y.1 :=
    ⟨CostructuredArrow.mk (t ≫ c.hom),
      (isEtale_iff_presheaf_of_yoneda B S hS _).1 (isEtale_comp B S hS ht hc)⟩
  have hUsurj : IsSurjective B S hS U.1.hom :=
    isSurjective_comp B S hS ((presheafSurjective_iff_isSurjective_yoneda B S hS Z.1 Z.2 T t).1
      htsurj) hsurj
  have hcov := SmallEtale.coversTop_of_isSurjective B S hS Y.1 Y.2 U hUsurj
  rw [SheafOfModules.isZero_iff_forall_isZero_obj]
  intro W
  suffices hAb : IsZero (((SheafOfModules.toSheaf _).obj M).obj.obj (Opposite.op W)) from
    ModuleCat.isZero_iff_subsingleton.2 (AddCommGrpCat.isZero_iff_subsingleton.1 hAb)
  refine CategoryTheory.Sheaf.isZero_obj_of_mem_of_forall_isZero
    ((SheafOfModules.toSheaf _).obj M) (hcov W) ?_
  rintro W' g ⟨_, ⟨φ⟩⟩
  obtain ⟨W'', ⟨e⟩⟩ := exists_smallEtalePostcomp_iso_of_hom B S hS c hc t ht W' φ
  have h0 : IsZero (M.val.obj (Opposite.op ((smallEtalePostcomp B S hS c hc).obj W''))) :=
    (SheafOfModules.isZero_iff_forall_isZero_obj _ _).1 hM W''
  have : Subsingleton (M.val.obj (Opposite.op ((smallEtalePostcomp B S hS c hc).obj W''))) :=
    ModuleCat.isZero_iff_subsingleton.1 h0
  exact (AddCommGrpCat.isZero_iff_subsingleton.2 this).of_iso (M.val.presheaf.mapIso e.op)

/-! ### Mayer–Vietoris vanishing for higher direct images -/

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  {Z : AlgebraicSpaces B S hS} (h : W ⟶ Z)

/-- For an étale `j : Y ⟶ W` and `h : W ⟶ Z` the derived functors of `F ↦ (j ≫ h)_*(F|_Y)` are the
higher direct images of `F|_Y` along `j ≫ h`. -/
def rightDerivedRestrictPushPushforwardIso {Y : AlgebraicSpaces B S hS} (j : Y ⟶ W)
    (hj : IsEtale B S hS j.hom)
    (Φ : Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) [Φ.Additive]
    (e : Φ ≅ etaleModulePullback.{u, u} B S hS j hj ⋙ modulePushforward B S hS (j ≫ h))
    (F : Modules.{u, u} B S hS W.1 W.2) (n : ℕ) :
    (Φ.rightDerived n).obj F ≅
      ((modulePushforward B S hS (j ≫ h)).rightDerived n).obj
        ((etaleModulePullback.{u, u} B S hS j hj).obj F) :=
  have := preservesInjectiveObjects_etaleModulePullback B S hS j hj
  have := modulePushforward_additive B S hS (j ≫ h)
  (Functor.rightDerivedIsoOfNatIso e n).app F ≪≫
    DCAG.RightDerivedComp.objIso (etaleModulePullback.{u, u} B S hS j hj)
      (injectiveResolution F) (fun m hm ↦ Functor.isZero_rightDerived_of_exact _ F m hm)
      (modulePushforward B S hS (j ≫ h)) n

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P = U ×_W V`, and
`h : W ⟶ Z`.  If the higher direct images along `h` of the restrictions of `F` vanish in degree `n +
1` for `U` and `V` and in degree `n` for `P`, then `R^{n+1} h_*F = 0`. -/
theorem isZero_rightDerived_modulePushforward_succ_of_eds (F : Modules.{u, u} B S hS W.1 W.2)
    (n : ℕ)
    (hU : IsZero (((modulePushforward B S hS (edsOpenHom B S hS hsq ≫ h)).rightDerived
        (n + 1)).obj ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj F)))
    (hV : IsZero (((modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ h)).rightDerived
        (n + 1)).obj ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).obj F)))
    (hP : IsZero (((modulePushforward B S hS (edsInterHom B S hS hsq ≫ h)).rightDerived
        n).obj ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj F))) :
    IsZero (((modulePushforward B S hS h).rightDerived (n + 1)).obj F) := by
  have := modulePushforward_additive B S hS h
  have := modulePushforward_additive B S hS (edsOpenHom B S hS hsq)
  have := modulePushforward_additive B S hS (edsEtaleHom B S hS hsq)
  have := modulePushforward_additive B S hS (edsInterHom B S hS hsq)
  exact isZero_rightDerived_succ_of_natural_shortExact (edsAdjOpen B S hS hsq).unit
    (edsAdjEtale B S hS hsq).unit
    (conjugateEquiv ((edsAdjOpen B S hS hsq).comp (edsLowerShriekAdjOpen B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekOpenComparison B S hS hsq (edsLowerShriekAdjOpen B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (conjugateEquiv ((edsAdjEtale B S hS hsq).comp (edsLowerShriekAdjEtale B S hS hsq))
      ((edsAdjInter B S hS hsq).comp (edsLowerShriekAdjInter B S hS hsq))
      (edsShriekEtaleComparison B S hS hsq (edsLowerShriekAdjEtale B S hS hsq)
        (edsLowerShriekAdjInter B S hS hsq)))
    (modulePushforward B S hS h) (zero_edsRestrictPushMayerVietorisLowerShriek B S hS hsq)
    (shortExact_edsRestrictPushMayerVietorisLowerShriek B S hS hsq) F n
    (hU.of_iso (rightDerivedRestrictPushPushforwardIso B S hS h _ _ _
      (edsRestrictPushOpenPushforwardIso B S hS hsq h) F (n + 1)))
    (hV.of_iso (rightDerivedRestrictPushPushforwardIso B S hS h _ _ _
      (edsRestrictPushEtalePushforwardIso B S hS hsq h) F (n + 1)))
    (hP.of_iso (rightDerivedRestrictPushPushforwardIso B S hS h _ _ _
      (edsRestrictPushInterPushforwardIso B S hS hsq h) F n))

end Square

/-! ### Uniform bounds for the higher direct images -/

/-- `N` is a uniform vanishing bound for the higher direct images of `k : W ⟶ Y`: for every base
change `k' : W' ⟶ Y'` of `k` and every quasi-coherent `𝒪_{W'}`-module `F`, `R^q k'_*F = 0` for `q ≥
N`. -/
def IsUniformHigherDirectImageBound {W Y : AlgebraicSpaces B S hS} (k : W ⟶ Y) (N : ℕ) :
    Prop :=
  ∀ (Y' W' : AlgebraicSpaces B S hS) (g : Y' ⟶ Y) (i : W' ⟶ W) (k' : W' ⟶ Y'),
    IsPullback i k' k g → ∀ F : Modules.{u, u} B S hS W'.1 W'.2, F.IsQuasicoherentOnSite →
      ∀ q : ℕ, N ≤ q → IsZero (((modulePushforward B S hS k').rightDerived q).obj F)

/-- The number `1` is a uniform bound for an affine morphism. -/
theorem isUniformHigherDirectImageBound_one_of_isAffineHom {W Y : AlgebraicSpaces B S hS}
    (k : W ⟶ Y) (hk : IsAffineHom B S hS k.hom) : IsUniformHigherDirectImageBound B S hS k 1 :=
  fun _ _ _ _ k' sq F hF q hq ↦
    isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS k'
      (isAffineHom_of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq) hk) F hF q
      (by lia)

/-- The base change of an elementary distinguished square `(U ⊆ W, V ⟶ W)` along `i : W' ⟶ W`: the
intersection `U' ×_{W'} V'` is the base change of `U ×_W V` along `U' ⟶ U`. -/
private theorem exists_isPullback_edsFst {W W' : AlgebraicSpaces B S hS}
    {V V' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {Uo' : Subfunctor W'.1}
    {fV : V ⟶ W.1} {fV' : V' ⟶ W'.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
    (hsq' : IsElementaryDistinguishedSquare B S hS W'.2 Uo' fV') {i : W' ⟶ W}
    (iU : edsOpen B S hS hsq' ⟶ edsOpen B S hS hsq)
    (iV : edsEtale B S hS hsq' ⟶ edsEtale B S hS hsq)
    (sqU : IsPullback iU (edsOpenHom B S hS hsq') (edsOpenHom B S hS hsq) i)
    (sqV : IsPullback iV (edsEtaleHom B S hS hsq') (edsEtaleHom B S hS hsq) i) :
    ∃ iP : edsInter B S hS hsq' ⟶ edsInter B S hS hsq,
      IsPullback iP (edsFst B S hS hsq') (edsFst B S hS hsq) iU := by
  have A := isPullback_edsInter B S hS hsq
  have A' := isPullback_edsInter B S hS hsq'
  let iP : edsInter B S hS hsq' ⟶ edsInter B S hS hsq :=
    A.lift (edsFst B S hS hsq' ≫ iU) (edsSnd B S hS hsq' ≫ iV) (by
      rw [Category.assoc, Category.assoc, sqU.w, sqV.w, ← Category.assoc, ← Category.assoc, A'.w])
  have hPs : iP ≫ edsSnd B S hS hsq = edsSnd B S hS hsq' ≫ iV := A.lift_snd _ _ _
  have hPf : iP ≫ edsFst B S hS hsq = edsFst B S hS hsq' ≫ iU := A.lift_fst _ _ _
  have big : IsPullback (iP ≫ edsSnd B S hS hsq) (edsFst B S hS hsq') (edsEtaleHom B S hS hsq)
      (iU ≫ edsOpenHom B S hS hsq) := by
    rw [hPs]
    convert A'.flip.paste_horiz sqV using 1
    exact sqU.w
  exact ⟨iP, IsPullback.of_right big hPf A.flip⟩

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P = U ×_W V`, and
`k : W ⟶ Y`.  If the restrictions of `k` to `U`, `V` and `P` have the uniform bounds `N_U`, `N_V`
and `N_P`, then `max (N_U, N_V, N_P + 1, 1)` is a uniform bound for `k`. -/
theorem isUniformHigherDirectImageBound_of_eds {W : AlgebraicSpaces B S hS}
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
    (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) {Y : AlgebraicSpaces B S hS}
    (k : W ⟶ Y) {NU NV NP : ℕ}
    (hU : IsUniformHigherDirectImageBound B S hS (edsOpenHom B S hS hsq ≫ k) NU)
    (hV : IsUniformHigherDirectImageBound B S hS (edsEtaleHom B S hS hsq ≫ k) NV)
    (hP : IsUniformHigherDirectImageBound B S hS (edsInterHom B S hS hsq ≫ k) NP) :
    IsUniformHigherDirectImageBound B S hS k (max (max (max NU NV) (NP + 1)) 1) := by
  intro Y' W' g i k' sq F hF q hq
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by lia⟩
  have hsq' := isElementaryDistinguishedSquare_preimage B S hS W.2 W'.2 Uo fV hsq i.hom
  -- The three members of the base-changed square are base changes of the three members.
  let iU : edsOpen B S hS hsq' ⟶ edsOpen B S hS hsq := ObjectProperty.homMk (Uo.fromPreimage i.hom)
  have sqU : IsPullback iU (edsOpenHom B S hS hsq') (edsOpenHom B S hS hsq) i :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _)
      (Subfunctor.isPullback_preimage i.hom Uo)
  let iV : edsEtale B S hS hsq' ⟶ edsEtale B S hS hsq :=
    ObjectProperty.homMk (pullback.fst fV i.hom)
  have sqV : IsPullback iV (edsEtaleHom B S hS hsq') (edsEtaleHom B S hS hsq) i :=
    IsPullback.of_map_of_faithful (F := ObjectProperty.ι _) (IsPullback.of_hasPullback fV i.hom)
  obtain ⟨iP, D⟩ := exists_isPullback_edsFst B S hS hsq hsq' iU iV sqU sqV
  have sqP : IsPullback iP (edsInterHom B S hS hsq') (edsInterHom B S hS hsq) i :=
    D.paste_vert sqU
  refine isZero_rightDerived_modulePushforward_succ_of_eds B S hS hsq' k' F n ?_ ?_ ?_
  · exact hU Y' _ g iU _ (sqU.paste_vert sq) _
      (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ F hF) (n + 1) (by lia)
  · exact hV Y' _ g iV _ (sqV.paste_vert sq) _
      (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ F hF) (n + 1) (by lia)
  · exact hP Y' _ g iP _ (sqP.paste_vert sq) _
      (isQuasicoherentOnSite_etaleModulePullback B S hS _ _ F hF) n (by lia)

/-! ### The uniform bound over an affine base -/

/-- The source of a quasi-compact morphism to a quasi-compact algebraic space is quasi-compact. -/
theorem isQuasiCompactSpace_of_isQuasiCompact {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsQuasiCompact B S hS f) : IsQuasiCompactSpace B S hS X := by
  have : IsIso (pullback.snd (𝟙 Y) f) := (IsPullback.of_hasPullback (𝟙 Y) f).flip.isIso_fst_of_isIso
  exact IsQuasiCompactSpace.of_iso B S hS (hf Y hY hYqc (𝟙 Y)) (asIso (pullback.snd (𝟙 Y) f))

variable {B S hS} in
/-- A uniform bound for a morphism `m` with `m = a ≫ k` is one for `a ≫ k`. -/
private theorem IsUniformHigherDirectImageBound.comp_of_hom_eq {T W Y : AlgebraicSpaces B S hS}
    {m : T ⟶ Y} {N : ℕ} (hm : IsUniformHigherDirectImageBound B S hS m N) (a : T ⟶ W) (k : W ⟶ Y)
    (h : m.hom = a.hom ≫ k.hom) : IsUniformHigherDirectImageBound B S hS (a ≫ k) N :=
  (ObjectProperty.hom_ext _ h : m = a ≫ k) ▸ hm

/-- A quasi-compact and quasi-separated morphism to an affine algebraic space has a uniform bound.
-/
theorem exists_isUniformHigherDirectImageBound_of_isAffineSpace {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) : ∃ N, IsUniformHigherDirectImageBound B S hS f N := by
  have hXqs : IsAbsolutelyQuasiSeparated B S hS X.1 :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY) hfqs
  have hXqc : IsQuasiCompactSpace B S hS X.1 :=
    isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 (IsAffineSpace.isQuasiCompactSpace hY) f.hom
      hfqc
  obtain ⟨N, hN⟩ := qcqs_induction_on_self B S hS X hXqc hXqs
    (fun Wp s ↦ ∀ hW : IsAlgebraicSpace B S hS Wp, ∃ N : ℕ,
      IsUniformHigherDirectImageBound B S hS
        (ObjectProperty.homMk (s ≫ f.hom) : (⟨Wp, hW⟩ : AlgebraicSpaces B S hS) ⟶ Y) N)
    (fun V hVaff hW ↦ ⟨1, isUniformHigherDirectImageBound_one_of_isAffineHom B S hS _
      (isAffineHom_of_isAffineSpace B S hS _ hVaff hY)⟩)
    (by
      intro W V U fv hfv hsq _ _ _ _ hPU hPV hPP hW
      let kW : W.1.left ⟶ Y := ObjectProperty.homMk (W.1.hom.hom ≫ f.hom)
      obtain ⟨NU, hNU⟩ := hPU (edsOpen B S hS hsq).2
      obtain ⟨NV, hNV⟩ := hPV (edsEtale B S hS hsq).2
      obtain ⟨NP, hNP⟩ := hPP (edsInter B S hS hsq).2
      exact ⟨_, isUniformHigherDirectImageBound_of_eds B S hS hsq kW
        (hNU.comp_of_hom_eq (edsOpenHom B S hS hsq) kW (Category.assoc _ _ _))
        (hNV.comp_of_hom_eq (edsEtaleHom B S hS hsq) kW (by
          change V.1.hom.hom ≫ f.hom = fv ≫ W.1.hom.hom ≫ f.hom
          rw [← hfv, Category.assoc]))
        (hNP.comp_of_hom_eq (edsInterHom B S hS hsq) kW (Category.assoc _ _ _))⟩) X.2
  refine ⟨N, ?_⟩
  have e : (ObjectProperty.homMk (𝟙 X.1 ≫ f.hom) : (⟨X.1, X.2⟩ : AlgebraicSpaces B S hS) ⟶ Y) =
      f := ObjectProperty.hom_ext _ (Category.id_comp _)
  rwa [e] at hN

/-! ### The uniform bound over a quasi-compact base -/

/-- Let `X' = X ×_Y Y'` and `V ⟶ Y`.  Then the base change of `X' ⟶ Y'` along `Y' ×_Y V ⟶ Y'` is a
base change of `X ×_Y V ⟶ V`. -/
private theorem exists_isPullback_snd_snd {C : Type*} [Category* C] [HasPullbacks C]
    {X Y X' Y' V : C} {f : X ⟶ Y} {g : Y' ⟶ Y} {i : X' ⟶ X} {f' : X' ⟶ Y'}
    (sq : IsPullback i f' f g) (v : V ⟶ Y) :
    ∃ k, IsPullback k (pullback.snd f' (pullback.fst g v)) (pullback.snd f v)
      (pullback.snd g v) := by
  have sqV := IsPullback.of_hasPullback f v
  have sqY := IsPullback.of_hasPullback g v
  have big := (IsPullback.of_hasPullback f' (pullback.fst g v)).paste_horiz sq
  refine ⟨sqV.lift (pullback.fst f' (pullback.fst g v) ≫ i)
    (pullback.snd f' (pullback.fst g v) ≫ pullback.snd g v)
    (by rw [big.w, sqY.w, Category.assoc]), ?_⟩
  refine IsPullback.of_right ?_ (sqV.lift_snd _ _ _) sqV
  rw [sqV.lift_fst, ← sqY.w]
  exact big

/-- A quasi-compact and quasi-separated morphism to a quasi-compact algebraic space has a uniform
bound. -/
theorem exists_isUniformHigherDirectImageBound {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) : ∃ N, IsUniformHigherDirectImageBound B S hS f N := by
  obtain ⟨V, v, hVaff, hvsurj, hvet⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hYqc
  let vA : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Y := ObjectProperty.homMk v
  have hvA : IsEtale B S hS vA.hom := hvet
  have hvAs : IsSurjective B S hS vA.hom :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS Y.1 Y.2 V v).1 hvsurj
  have sqV := IsPullback.of_hasPullback f vA
  obtain ⟨N, hN⟩ := exists_isUniformHigherDirectImageBound_of_isAffineSpace B S hS
    (pullback.snd f vA)
    (isQuasiCompact_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sqV) hfqc)
    (isQuasiSeparated_of_isPullback B S hS (AlgebraicSpaces.isPullback_hom B S hS sqV) hfqs)
    (isAffineSpace_yoneda B S hS V hVaff)
  refine ⟨N, fun Y' X' g i' f' sq F hF q hq ↦ ?_⟩
  have sqY := IsPullback.of_hasPullback g vA
  have hc : IsEtale B S hS (pullback.fst g vA).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqY.flip hvA
  have hcs : IsSurjective B S hS (pullback.fst g vA).hom :=
    isSurjective_of_isPullback B S hS sqY.flip hvAs
  have sqX := IsPullback.of_hasPullback f' (pullback.fst g vA)
  have ha : IsEtale B S hS (pullback.fst f' (pullback.fst g vA)).hom :=
    isEtale_of_isPullback B S hS _ _ _ _ sqX.flip hc
  obtain ⟨k, hk⟩ := exists_isPullback_snd_snd sq vA
  have hz := hN _ _ (pullback.snd g vA) k _ hk _
    (isQuasicoherentOnSite_etaleModulePullback B S hS _ ha F hF) q hq
  exact isZero_of_isZero_etaleModulePullback_of_isSurjective B S hS _ hc hcs _
    (hz.of_iso ((moduleHigherPushforwardEtaleBaseChangeIso B S hS _ _ _ _
      sqX hc q).app F).symm)

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces over `S`
with `Y` quasi-compact.  There is an integer `N` such that for every cartesian square over `f` with
`f' : X' ⟶ Y'` and every quasi-coherent `𝒪_{X'}`-module `𝓕'`, `R^q f'_*𝓕' = 0` for `q ≥ N`. -/
@[stacks 073G]
theorem exists_forall_isZero_rightDerived_modulePushforward_of_qcqs {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    ∃ N : ℕ, ∀ (Y' X' : AlgebraicSpaces B S hS) (g : Y' ⟶ Y) (i' : X' ⟶ X) (f' : X' ⟶ Y'),
      IsPullback i' f' f g →
      ∀ F' : Modules.{u, u} B S hS X'.1 X'.2, F'.IsQuasicoherentOnSite → ∀ q : ℕ, N ≤ q →
        IsZero (((modulePushforward B S hS f').rightDerived q).obj F') :=
  exists_isUniformHigherDirectImageBound B S hS f hfqc hfqs hYqc

end AlgebraicGeometry.Space

end
