/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/PerfectTensorFlatPullbackBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePullbackPermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.FlatOverDerivedTensorPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.StrictlyPerfectTensorBound
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackUnit
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral

/-!
# A uniform lower bound for `(E ⊗^L 𝒢^•) ⊗^L Lf^*ℱ`

Let `f : X ⟶ Y` be a morphism of algebraic spaces with `X` quasi-compact, `E` a perfect object of
`D(𝒪_X)` and `𝒢^•` a bounded complex of `𝒪_X`-modules flat over `Y`. Then there is an integer
`m` with `(E ⊗^L 𝒢^•) ⊗^L Lf^*ℱ ∈ D^{≥ m}` for every `𝒪_Y`-module `ℱ`.

## Main results

* `AlgebraicGeometry.Space.exists_isGE_smallEtaleDerivedTensor_tensor_pullback`
* `AlgebraicGeometry.Space.exists_isLE_smallEtaleDerivedTensor_of_isPerfect`: `E ⊗^L 𝒢^•` is
  bounded above for `𝒢^•` bounded above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- If the pullback of modules along an étale `w : Y ⟶ X` is faithful, then `Hᵏ(M) = 0` as soon as
`Hᵏ(Lw^*M) = 0`. -/
theorem isZero_homology_of_isZero_homology_smallEtaleDerivedModulePullback (w : Y ⟶ X)
    (hw : IsEtale B S hS w.hom) [(modulePullback B S hS w).Faithful]
    (M : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {N : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (e : (smallEtaleDerivedModulePullback B S hS w).obj M ≅ N) (k : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ k).obj N)) :
    IsZero ((DerivedCategory.homologyFunctor _ k).obj M) := by
  have hz := (h.of_iso ((DerivedCategory.homologyFunctor _ k).mapIso e)).of_iso
    (smallEtaleDerivedModulePullbackHomologyIsoOfIsEtale w hw M k).symm
  exact (IsZero.iff_id_eq_zero _).2 ((modulePullback B S hS w).map_injective (hz.eq_of_src _ _))

/-- A perfect object `E` of `D(𝒪_X)` on a quasi-compact algebraic space `X` has a strictly perfect
model on an affine étale `w : U ⟶ X` along which the pullback of modules is faithful. -/
theorem exists_isEtale_hasStrictlyPerfectModel_of_isPerfect (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E) :
    ∃ (U : BigFppfOver B S hS) (w : schemeSpace U ⟶ X), IsEtale B S hS w.hom ∧
      (modulePullback B S hS w).Faithful ∧
      HasStrictlyPerfectModel B S hS ((smallEtaleDerivedModulePullback B S hS w).obj E) := by
  obtain ⟨U, φ, hUa, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hX
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hUa
  let w : schemeSpace U ⟶ X := ObjectProperty.homMk φ
  have hw : IsEtale B S hS w.hom := het
  have hEW := isPerfect_smallEtaleDerivedModulePullback w E hE
  exact ⟨U, w, hw, faithful_modulePullback B S hS U w hw hsurj,
    hasStrictlyPerfectModel_of_isCompactObject_yoneda U
      ⟨_, qcohDerived_of_isPerfect_derivedCategoryB (schemeSpace U) _ hEW⟩
      (isCompactObject_of_isPerfect_yoneda U _ hEW)⟩

/-- A bounded complex has finitely many nonzero terms. -/
theorem _root_.CochainComplex.finite_setOf_not_isZero_X {C : Type*} [Category* C]
    [HasZeroMorphisms C] (P : CochainComplex C ℤ) (a b : ℤ) [P.IsStrictlyGE a] [P.IsStrictlyLE b] :
    {i : ℤ | ¬ IsZero (P.X i)}.Finite :=
  (Set.finite_Icc a b).subset fun i hi ↦ ⟨not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyGE a i h),
    not_lt.1 fun h ↦ hi (P.isZero_of_isStrictlyLE b i h)⟩

/-- For an étale `w : Y ⟶ X` and `Lw^*E ≅ P`, `Lw^*(E ⊗^L 𝒢^•) ≅ P ⊗^L w^*𝒢^•`. -/
def smallEtaleDerivedModulePullbackTensorIsoOfIsEtale (w : Y ⟶ X) (hw : IsEtale B S hS w.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    {P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))}
    (e : (smallEtaleDerivedModulePullback B S hS w).obj E ≅ P) :
    (smallEtaleDerivedModulePullback B S hS w).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)) ≅
      ((smallEtaleDerivedTensor B S hS Y).obj P).obj (DerivedCategory.Q.obj
        (((modulePullback B S hS w).mapHomologicalComplex (ComplexShape.up ℤ)).obj G)) :=
  (smallEtaleDerivedPullbackTensorIso w).app (E, DerivedCategory.Q.obj G) ≪≫
    ((smallEtaleDerivedTensor B S hS Y).mapIso e).app _ ≪≫
    ((smallEtaleDerivedTensor B S hS Y).obj P).mapIso
      (smallEtaleDerivedModulePullbackObjQIsoOfIsEtale w hw G)

/-- **A uniform lower bound for `(E ⊗^L 𝒢^•) ⊗^L Lf^*ℱ`** with `X` quasi-compact, `E` perfect
and `𝒢^•` a bounded complex of modules flat over `Y` vanishing below `a`. -/
theorem exists_isGE_smallEtaleDerivedTensor_tensor_pullback (f : X ⟶ Y)
    (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (a : ℤ) (hGa : ∀ i, i < a → IsZero (G.X i))
    (hG : ∀ n x, IsFlatOverAtGeometricPoint B S hS f (G.X n) x) :
    ∃ m : ℤ, ∀ F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y),
      (((smallEtaleDerivedTensor B S hS X).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))).obj
          ((smallEtaleDerivedModulePullback B S hS f).obj
            ((DerivedCategory.singleFunctor _ 0).obj F))).IsGE m := by
  obtain ⟨U, w, hw, _, P, hP, ⟨c, d, hc, hd⟩, ⟨eP⟩⟩ :=
    exists_isEtale_hasStrictlyPerfectModel_of_isPerfect hX E hE
  let G' := ((modulePullback B S hS w).mapHomologicalComplex (ComplexShape.up ℤ)).obj G
  have hG'b : {i : ℤ | ¬ IsZero (G'.X i)}.Finite :=
    hGb.subset fun i hi h ↦ hi ((modulePullback B S hS w).map_isZero h)
  have hG'a : ∀ i, i < a → IsZero (G'.X i) := fun i hi ↦
    (modulePullback B S hS w).map_isZero (hGa i hi)
  have hG' : ∀ n x, IsFlatOverAtGeometricPoint B S hS (w ≫ f) (G'.X n) x := fun n x ↦
    (isFlatOverAtGeometricPoint_modulePullback_iff_of_isFlatAt B S hS w f (G.X n) x
      (isFlatAt_of_isFlat B S hS _ (isFlat_of_isEtale B S hS hw) x.image)).1 (hG n _)
  refine ⟨c + a, fun F ↦ ?_⟩
  let L' := (smallEtaleDerivedModulePullback B S hS (w ≫ f)).obj
    ((DerivedCategory.singleFunctor _ 0).obj F)
  have hW := isGE_smallEtaleDerivedTensor_tensor_of_strictlyPerfect P hP
    (P.finite_setOf_not_isZero_X c d) c
    (fun i hi ↦ P.isZero_of_isStrictlyGE c i hi) (DerivedCategory.Q.obj G') L' a
    (isGE_smallEtaleDerivedTensor_pullback_of_isFlatOver (w ≫ f) G' hG'b a hG'a hG' F)
  let e₁ := smallEtaleDerivedModulePullbackTensorIsoOfIsEtale w hw E G eP
  let e := (smallEtaleDerivedPullbackTensorIso w).app
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G),
        (smallEtaleDerivedModulePullback B S hS f).obj
          ((DerivedCategory.singleFunctor _ 0).obj F)) ≪≫
      ((smallEtaleDerivedTensor B S hS (schemeSpace U)).mapIso e₁).app _ ≪≫
      ((smallEtaleDerivedTensor B S hS (schemeSpace U)).obj _).mapIso
        ((smallEtaleDerivedModulePullbackCompIso B S hS w f).app _)
  rw [DerivedCategory.isGE_iff] at hW ⊢
  exact fun k hk ↦
    isZero_homology_of_isZero_homology_smallEtaleDerivedModulePullback w hw _ e k (hW k hk)

/-- **`E ⊗^L 𝒢^•` is bounded above** for `X` quasi-compact, `E` perfect and `𝒢^•` a complex
vanishing above `b`. -/
theorem exists_isLE_smallEtaleDerivedTensor_of_isPerfect (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (b : ℤ) (hGb : ∀ i, b < i → IsZero (G.X i)) :
    ∃ m : ℤ, (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)).IsLE m := by
  obtain ⟨U, w, hw, _, P, hP, ⟨_, d, _, hd⟩, ⟨eP⟩⟩ :=
    exists_isEtale_hasStrictlyPerfectModel_of_isPerfect hX E hE
  let G' : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      (schemeSpace U))) ℤ :=
    ((modulePullback B S hS w).mapHomologicalComplex (ComplexShape.up ℤ)).obj G
  have : CochainComplex.IsStrictlyLE G' b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ (modulePullback B S hS w).map_isZero (hGb i hi)
  have hPd : (DerivedCategory.Q.obj P).IsLE d := by
    rw [DerivedCategory.isLE_Q_obj_iff]
    have := hd
    infer_instance
  have hG'd : (DerivedCategory.Q.obj G').IsLE b := by
    rw [DerivedCategory.isLE_Q_obj_iff]
    infer_instance
  have hW := DCAG.SheafOfModules.DerivedTensorProduct.isBoundedAboveBy_tensor_general
    (smallEtaleDerivedTensorProduct B S hS (schemeSpace U))
    ((DCAG.DerivedCategory.isBoundedAboveBy_iff_isLE _ d).2 hPd)
    ((DCAG.DerivedCategory.isBoundedAboveBy_iff_isLE _ b).2 hG'd)
  refine ⟨d + b, ?_⟩
  let e := smallEtaleDerivedModulePullbackTensorIsoOfIsEtale w hw E G eP
  rw [DerivedCategory.isLE_iff]
  exact fun k hk ↦
    isZero_homology_of_isZero_homology_smallEtaleDerivedModulePullback w hw _ e k (hW k hk)

/-- **`E ⊗^L 𝒢^•` is bounded below** for `X` quasi-compact, `E` perfect and `𝒢^•` a bounded complex
of modules flat over `Y`. -/
theorem exists_isGE_smallEtaleDerivedTensor_of_isFlatOver (f : X ⟶ Y)
    (hX : IsQuasiCompactSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (a : ℤ) (hGa : ∀ i, i < a → IsZero (G.X i))
    (hG : ∀ n x, IsFlatOverAtGeometricPoint B S hS f (G.X n) x) :
    ∃ m : ℤ, (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)).IsGE m := by
  obtain ⟨m, hm⟩ := exists_isGE_smallEtaleDerivedTensor_tensor_pullback f hX E hE G hGb a hGa hG
  refine ⟨m, ?_⟩
  let M := ((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G)
  let OY := SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y)
  let e₁ : (smallEtaleDerivedModulePullback B S hS f).obj
      ((DerivedCategory.singleFunctor _ 0).obj OY) ≅
      DerivedCategory.Q.obj (DCAG.SheafOfModules.singleUnitComplex
        (smallEtaleRingedTopos B S hS X).O 0) :=
    (smallEtaleDerivedModulePullback B S hS f).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app OY) ≪≫
      DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackSingleUnitIso
        (smallEtaleRingedToposHom B S hS f) 0
  let e : ((smallEtaleDerivedTensor B S hS X).obj M).obj
      ((smallEtaleDerivedModulePullback B S hS f).obj
        ((DerivedCategory.singleFunctor _ 0).obj OY)) ≅
      M :=
    ((smallEtaleDerivedTensor B S hS X).obj M).mapIso e₁ ≪≫
      ((smallEtaleDerivedTensorProduct B S hS X).rightSingleUnitNatIso 0).app M ≪≫
      (shiftFunctorZero' _ (-0 : ℤ) (by simp)).app M
  have h := hm OY
  rw [DerivedCategory.isGE_iff] at h ⊢
  exact fun k hk ↦ (h k hk).of_iso ((DerivedCategory.homologyFunctor _ k).mapIso e.symm)

end AlgebraicGeometry.Space

end
