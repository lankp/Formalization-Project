/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjointBaseChangeAffineIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FppfMorphismDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocusRelativeSizeBound
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteCoproductLargeValued
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeProper
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjointBaseChangeAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPullbackBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceProper
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceGeneral
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt

/-!
# Base change for the right adjoint of the derived direct image over an affine base

Let a cartesian square of quasi-compact quasi-separated algebraic spaces have `X` and `Y'` Tor
independent over `Y` and `g : Y' ⟶ Y` affine. Morphisms out of the shifts of a perfect generator `M`
of `D_QCoh(𝒪_X)`, pulled back to `X'`, detect isomorphisms. So `L(g')^* a(K) ⟶ a'(Lg^* K)` is an
isomorphism if the trace maps for `M` and `L(g')^* M` are and `RHom(Rf_* M, K)` commutes with
`Lg^*`.

## Main results

* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso`: the
  reduction to a perfect generator.
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isPerfect_pushforward`: the case in
  which `Rf_*` preserves perfect objects.
* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat`: the
  case of a proper flat morphism `f` of finite presentation.
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimensionRingHom`: the
  case of `K` bounded below, `g` of finite Tor dimension and `Y` Noetherian.

## References

* [Stacks Project, Tag 0E5I](https://stacks.math.columbia.edu/tag/0E5I)
* [Stacks Project, Tag 0E4R](https://stacks.math.columbia.edu/tag/0E4R)
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The pullback of the shift `𝒪_{Y'}[a]`, tensored with `G`, is the shift `G[a]`. -/
def pullbackStructureShiftTensorIso {X' Y' : AlgebraicSpaces B S hS} (f' : X' ⟶ Y')
    (G : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X'))) (a : ℤ) :
    (smallEtaleDerivedModulePullback B S hS f' ⋙ (smallEtaleDerivedTensor B S hS X').flip.obj G).obj
        ((structureDerived Y')⟦a⟧) ≅ G⟦a⟧ :=
  letI : ((smallEtaleDerivedTensor B S hS X').flip.obj G).CommShift ℤ :=
    (smallEtaleDerivedTensorProduct B S hS X').commShift_left _
  ((smallEtaleDerivedTensor B S hS X').flip.obj G).mapIso
      (((smallEtaleDerivedModulePullback B S hS f').commShiftIso a).app (structureDerived Y') ≪≫
        (shiftFunctor _ a).mapIso (smallEtaleDerivedModulePullbackUnitIso (B := B) (S := S)
          (hS := hS) f')) ≪≫
    (((smallEtaleDerivedTensor B S hS X').flip.obj G).commShiftIso a).app (structureDerived X') ≪≫
    (shiftFunctor _ a).mapIso ((smallEtaleDerivedTensorLeftUnitor X').app G)

/-- If `a`, `b`, `c`, `d` and `a ≫ b ≫ x ≫ c ≫ d` are isomorphisms, then so is `x`. -/
theorem isIso_of_isIso_comp₅ {C : Type*} [Category C] {P Q R T V W : C} (a : P ⟶ Q) (b : Q ⟶ R)
    (x : R ⟶ T) (c : T ⟶ V) (d : V ⟶ W) (ha : IsIso a) (hb : IsIso b) (hc : IsIso c)
    (hd : IsIso d) (h : IsIso (a ≫ b ≫ x ≫ c ≫ d)) : IsIso x := by
  have := IsIso.of_isIso_comp_left a (b ≫ x ≫ c ≫ d)
  have := IsIso.of_isIso_comp_left b (x ≫ c ≫ d)
  exact IsIso.of_isIso_comp_right x (c ≫ d)

/-- For an isomorphism `e`, the composite `m ≫ x` is `e⁻¹ ≫ (e ≫ m) ≫ x`. -/
theorem comp_eq_inv_comp_hom_comp_comp {C : Type*} [Category C] {A B T T' : C} (e : A ≅ B)
    (m : B ⟶ T) (x : T ⟶ T') : m ≫ x = e.inv ≫ (e.hom ≫ m) ≫ x := by
  simp

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- The base change identity of the trace maps for `(M, K)`: if all other maps in it are
isomorphisms, then so is `Rf'_* RHom(L(g')^* M, -)` of `L(g')^* a(K) ⟶ a'(Lg^* K)`. -/
private theorem isIso_derivedPushforward_map_sheafHom_map_baseChangeMap
    (M : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hBCH : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w
      (((smallEtaleDerivedSheafHom B S hS X).obj (op M.obj)).obj
        ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)))
    (hTr : IsIso (smallEtalePushforwardTrace f hXqc hXqs hYqs M K))
    (hTr' : IsIso (smallEtalePushforwardTrace f'
      (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs
      ((quasicoherentDerivedModulePullback g').obj M)
      ((quasicoherentDerivedModulePullback g).obj K)))
    (hρ : IsIso (smallEtaleDerivedPullbackSheafHomMap g
      ((derivedModulePushforward B S hS f).obj M.obj) K.obj))
    (hρ' : IsIso (smallEtaleDerivedPullbackSheafHomMap g' M.obj
      ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)) :
    IsIso ((derivedModulePushforward B S hS f').map
      (((smallEtaleDerivedSheafHom B S hS X').obj
        (op ((smallEtaleDerivedModulePullback B S hS g').obj M.obj))).map
        (((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs
          hTor).app K).hom : (smallEtaleDerivedModulePullback B S hS g').obj
            ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj ⟶ _))) := by
  have hρ := (congrArg IsIso (smallEtaleDerivedPullbackSheafHomMap_eq g
    ((derivedModulePushforward B S hS f).obj M.obj) K.obj)).mp hρ
  have hρ' := (congrArg IsIso (smallEtaleDerivedPullbackSheafHomMap_eq g' M.obj
    ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj)).mp hρ'
  have h := smallEtalePushforwardTrace_baseChange sq hXqc hXqs hYqs hY'qc hY'qs hTor M K
  have h₀ := (congrArg IsIso h).mpr
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ hTr) hρ)
  refine isIso_of_isIso_comp₅ _ _ _ _ _ ?_ ?_ ?_ ?_ h₀
  · exact hBCH
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hρ'
  · exact hTr'
  · exact NatIso.hom_app_isIso _ _

/-- Let `G` be a generator of `D_QCoh(𝒪_X)`, `f : X ⟶ Y` a morphism and `α` a morphism of
`D_QCoh(𝒪_X)`. If `Rf_* RHom(G, α)` is an isomorphism, then so is `α`. -/
theorem isIso_of_isIso_derivedPushforward_map_sheafHom_map {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hG : (ObjectProperty.singleton G).IsWeakTriangulatedGenerator)
    {E F : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2} (α : E ⟶ F)
    (h : IsIso ((derivedModulePushforward B S hS f).map
      (((smallEtaleDerivedSheafHom B S hS X).obj (op G.obj)).map α.hom))) : IsIso α := by
  refine Pretriangulated.isIso_of_generator_hom_bijective G hG _ fun P hP => ?_
  obtain ⟨_, a, e, hP⟩ := hP
  rw [ObjectProperty.singleton_iff] at hP
  subst hP
  have hD := InternalHomTrace.bijective_comp_of_isIso_map
    ((smallEtaleDerivedModuleAdjunction B S hS f).comp
      (smallEtaleDerivedTensorSheafHomAdjunction B S hS X G.obj)) _ h ((structureDerived Y)⟦a⟧)
  let eD := pullbackStructureShiftTensorIso f G.obj a ≪≫
    (((QcohDerived B S hS X).ι.commShiftIso a).app G).symm ≪≫ (QcohDerived B S hS X).ι.mapIso e.symm
  let e (T : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) : (P ⟶ T) ≃ (_ ⟶ T.obj) :=
    { toFun := fun φ => eD.hom ≫ φ.hom
      invFun := fun u => ObjectProperty.homMk (eD.inv ≫ u)
      left_inv := fun φ => by ext; exact eD.inv_hom_id_assoc _
      right_inv := fun u => eD.hom_inv_id_assoc u }
  have key : (fun φ : P ⟶ E => φ ≫ α) = (e _).symm ∘ (fun u => u ≫ α.hom) ∘ e _ := by
    funext φ
    ext
    exact comp_eq_inv_comp_hom_comp_comp eD φ.hom α.hom
  rw [key]
  exact (e _).symm.bijective.comp (hD.comp (e _).bijective)

/-- Let `g` be affine and `M` a perfect generator of `D_QCoh(𝒪_X)`. If the trace maps for `(M, K)`
and `(L(g')^* M, Lg^* K)` and the map `Lg^* RHom(Rf_* M, K) ⟶ RHom(Lg^* Rf_* M, Lg^* K)` are
isomorphisms, then so is `L(g')^* a(K) ⟶ a'(Lg^* K)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso
    (hg : IsAffineHom B S hS g.hom)
    (M : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M.obj)
    (hMgen : (ObjectProperty.singleton M).IsWeakTriangulatedGenerator)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (hTr : IsIso (smallEtalePushforwardTrace f hXqc hXqs hYqs M K))
    (hTr' : IsIso (smallEtalePushforwardTrace f'
      (isQuasiCompactSpace_of_isPullback sq hXqc hYqs hY'qc)
      (isAbsolutelyQuasiSeparated_of_isPullback sq hXqs hY'qs) hY'qs
      ((quasicoherentDerivedModulePullback g').obj M)
      ((quasicoherentDerivedModulePullback g).obj K)))
    (hρ : IsIso (smallEtaleDerivedPullbackSheafHomMap g
      ((derivedModulePushforward B S hS f).obj M.obj) K.obj)) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).app K) := by
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom
  have hg' : IsAffineHom B S hS g'.hom :=
    isAffineHom_of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq).flip hg
  have hg'qc := isQuasiCompact_of_isAffineHom_hom g' hg'
  have hg'qs := isQuasiSeparated_of_isAffineHom_hom g' hg'
  let aK := (quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K
  -- `L(g')^* M` is a generator of `D_QCoh(𝒪_{X'})`
  have := (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs).left_adjoint_additive
  have hgen := ObjectProperty.isWeakTriangulatedGenerator_singleton_map_of_reflects_isZero
    (quasicoherentDerivedModuleAdjunction B S hS g' hg'qc hg'qs) (fun E hE =>
      (isZero_quasicoherentDerivedPushforward_obj_iff_of_isAffineHom g' hg'qc hg'qs hg' E).1 hE)
    hMgen
  exact isIso_of_isIso_derivedPushforward_map_sheafHom_map f' _ hgen _
    (isIso_derivedPushforward_map_sheafHom_map_baseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs hTor
      M K
      (isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor _
        (qcohDerived_smallEtaleDerivedSheafHom X _ _ (Or.inr ⟨hM, aK.property⟩))) hTr hTr' hρ
      (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom g' hg' M.obj aK.obj hM
        aK.property))

end Square

/-- The category `D_QCoh(𝒪_X)` of a quasi-compact quasi-separated algebraic space has a perfect weak
generator. -/
private theorem exists_isPerfect_isWeakTriangulatedGenerator_of_qcqs (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) :
    ∃ G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) G.obj ∧
        (ObjectProperty.singleton G).IsWeakTriangulatedGenerator := by
  obtain ⟨G, hGc, hG⟩ := exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS X
    hXqc hXqs
  exact ⟨G, (isCompactObject_iff_isPerfect X hXqc hXqs G).1 hGc, hG⟩

/-- Let a cartesian square have `Y` and `Y'` affine, `X` quasi-compact and quasi-separated, and `X`
and `Y'` Tor independent over `Y`. If `Rf_*` preserves perfect objects, then `L(g')^* a(K) ⟶ a'(Lg^*
K)` is an isomorphism for every `K` in `D_QCoh(𝒪_Y)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isPerfect_pushforward
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f g) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1) (hY : IsAffineSpace B S hS Y.1)
    (hY' : IsAffineSpace B S hS Y'.1) (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)
    (hperf : ∀ E : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2,
      RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E.obj →
        RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
          ((derivedModulePushforward B S hS f).obj E.obj))
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY) hY'.isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY') hTor).app K) := by
  have hYqs := IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY
  have hfqc := isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom
  have hfqs := isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom
  obtain ⟨G, hGp, hG⟩ := exists_isPerfect_isWeakTriangulatedGenerator_of_qcqs X hXqc hXqs
  have hfG := hperf G hGp
  have hg := isAffineHom_of_isAffineSpace B S hS g.hom hY' hY
  have hBC := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs
    hTor G.obj G.property
  refine isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso sq _ _ _ _ _ _ hg G hGp
    hG K ?_ ?_ ?_
  · exact isIso_smallEtalePushforwardTrace_of_isPerfect f _ _ _ G K hY.isQuasiCompactSpace hGp
      hfG
  · exact isIso_smallEtalePushforwardTrace_of_isPerfect f' _ _ _ _ _ hY'.isQuasiCompactSpace
      (isPerfect_smallEtaleDerivedModulePullback g' _ hGp)
      (isPerfect_of_iso (hE := isPerfect_smallEtaleDerivedModulePullback g _ hfG)
        (e := @asIso _ _ _ _ _ hBC))
  · exact isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom g hg _ K.obj hfG K.property

/-- Let a cartesian square have `Y` and `Y'` affine and `f` proper, flat and of finite presentation.
Then `L(g')^* a(K) ⟶ a'(Lg^* K)` is an isomorphism for every `K` in `D_QCoh(𝒪_Y)`. -/
@[stacks 0E5I "(1)"]
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isFlat
    {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f g) (hf : IsProper B S hS f.hom) (hfl : IsFlat B S hS f.hom)
    (hfp : IsFinitePresentation B S hS f.hom) (hY : IsAffineSpace B S hS Y.1)
    (hY' : IsAffineSpace B S hS Y'.1) (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq
      (isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f hfp.2.1 hY)
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS f hfp.2.2 hY)
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY) hY'.isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY')
      (torIndependent_of_isFlat_left f g hfl)).app K) :=
  isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isPerfect_pushforward
    sq _ _ hY hY' _ (fun E hE =>
      (isPerfect_derivedModulePushforward_and_isIso_baseChange_of_isFlat f hf hfl hfp E.obj hE).1) K

/-- Let `f : X ⟶ Y` be a proper morphism of Noetherian algebraic spaces. The derived direct image of
a pseudo-coherent complex in `D_QCoh(𝒪_X)` is pseudo-coherent. -/
theorem isPseudoCoherent_derivedModulePushforward_of_isProper
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsProper B S hS f.hom)
    (hX : IsNoetherian B S hS X.1) (hY : IsNoetherian B S hS Y.1)
    (G : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (hG : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) G.obj) :
    RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj G.obj) := by
  have hL := (isPseudoCoherent_iff_isCoherent_homology X hX G).1 hG
  have hfL := derivedCategoryBMinus_derivedModulePushforward f hf hY G.obj ⟨hL.1, hL.2⟩
  exact (isPseudoCoherent_iff_isCoherent_homology Y hY
    ⟨_, fun i => (hfL.2 i).toIsQuasicoherentOnSite⟩).2 ⟨hfL.1, hfL.2⟩

/-- An object isomorphic to a pseudo-coherent one is pseudo-coherent. -/
private theorem isPseudoCoherent_of_iso {X : AlgebraicSpaces B S hS}
    {E E' : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)} (ε : E ≅ E')
    (h : (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E) :
    (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E' := by
  obtain ⟨K, hK, ⟨eK⟩⟩ := h
  exact ⟨K, hK, ⟨eK ≪≫ ε⟩⟩

/-- An algebraic space that is proper over a Noetherian affine scheme is Noetherian. -/
private theorem isNoetherian_of_isProper_yoneda {U : BigFppfOver B S hS}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] {X : AlgebraicSpaces B S hS}
    (f : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩) (hf : IsProper B S hS f.hom)
    (hY : IsNoetherian B S hS (yoneda.obj U)) : IsNoetherian B S hS X.1 :=
  have hYa := isAffineSpace_yoneda B S hS U inferInstance
  ⟨isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f hf.2.1.2 hYa,
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS f
      (isQuasiSeparated_of_isSeparated B S hS hf.1) hYa,
    isLocallyNoetherian_of_isLocallyOfFiniteType B S hS X.2 (isAlgebraicSpace_yoneda B S hS U)
      f.hom hf.2.1.1 hY.2.2⟩

/-- Let `g : U' ⟶ U` be a morphism of affine schemes given by a ring map of finite Tor dimension,
with `U` Noetherian. Let `f : X ⟶ U` be proper, with `X` and `U'` Tor independent over `U`. Then
`L(g')^* a(K) ⟶ a'(Lg^* K)` is an isomorphism for every bounded below `K` in `D_QCoh(𝒪_U)`. -/
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimensionRingHom
    {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g₀ : U' ⟶ U)
    {X X' : AlgebraicSpaces B S hS} {f : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩}
    {f' : X' ⟶ ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g₀)) (hf : IsProper B S hS f.hom)
    (hY : IsNoetherian B S hS (yoneda.obj U))
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g₀).hom)
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g₀).hom)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq
      (isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f hf.2.1.2
        (isAffineSpace_yoneda B S hS U inferInstance))
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS f
        (isQuasiSeparated_of_isSeparated B S hS hf.1) (isAffineSpace_yoneda B S hS U inferInstance))
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
        (isAffineSpace_yoneda B S hS U inferInstance))
      (isAffineSpace_yoneda B S hS U' inferInstance).isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
        (isAffineSpace_yoneda B S hS U' inferInstance)) hTor).app K) := by
  have hYa := isAffineSpace_yoneda B S hS U inferInstance
  have hY'a := isAffineSpace_yoneda B S hS U' inferInstance
  have hfqs := isQuasiSeparated_of_isSeparated B S hS hf.1
  have hXN := isNoetherian_of_isProper_yoneda f hf hY
  obtain ⟨G, hGp, hG⟩ := exists_isPerfect_isWeakTriangulatedGenerator_of_qcqs X hXN.1 hXN.2.1
  have hGpc := RingedSite.isPseudoCoherent_of_isPerfect_general _ hGp
  have hfGpc := isPseudoCoherent_derivedModulePushforward_of_isProper f hf hXN hY G hGpc
  have hg := isAffineHom_of_isAffineSpace B S hS (representedSpaceMap B S hS g₀).hom hY'a hYa
  have hBC := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f _ f' g' sq hf.2.1.2
    hfqs hTor G.obj G.property
  have hgK := isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap B S hS g₀ hR
    K.obj K.property hK
  have hfin := hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj B S hS _ _
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))) _
    (hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap B S hS g₀ hR)
  refine isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isIso sq _ _ _ _ _ _ hg G hGp
    hG K ?_ ?_ ?_
  · exact isIso_smallEtalePushforwardTrace_of_isPseudoCoherent f _ _ _ G K
      hYa.isQuasiCompactSpace hK hGpc hfGpc
  · refine isIso_smallEtalePushforwardTrace_of_isPseudoCoherent f' _ _ _ _ _
      hY'a.isQuasiCompactSpace hgK (isPseudoCoherent_smallEtaleDerivedModulePullback g' _ hGpc) ?_
    exact isPseudoCoherent_of_iso (@asIso _ _ _ _ _ hBC)
      (isPseudoCoherent_smallEtaleDerivedModulePullback (representedSpaceMap B S hS g₀) _ hfGpc)
  · exact isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent _ hg _ K.obj
      hfGpc ⟨hK, K.property⟩ hgK hfin

end AlgebraicGeometry.Space

end
