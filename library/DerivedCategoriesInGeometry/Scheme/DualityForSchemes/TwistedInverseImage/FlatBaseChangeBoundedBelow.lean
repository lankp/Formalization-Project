/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/FlatBaseChangeBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeFiniteTorDimension
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.AffineBaseChangeLocal

/-!
# Flat base change of the twisted inverse image of a proper morphism

For a cartesian square of schemes

```
X' --g'--> X
|          |
f'         f
v          v
Y' --g---> Y
```

with `f` proper, `g` flat and `Y`, `Y'` Noetherian, the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)` of
[Stacks, Tag 0AA6] is invertible for every `K ∈ D⁺_QCoh(𝒪_Y)`.

## Main results

* `DCAG.Duality.hasFiniteTorDimensionRingHom_of_flat`: a flat ring homomorphism has finite Tor
  dimension.
* `DCAG.Duality.isBoundedBelow_quasiCoherentDerivedPullback_obj_of_flat`: `Lg^*` preserves bounded
  below objects for `g` flat.
* `DCAG.Duality.isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat_right`: the base
  change map is invertible on `D⁺_QCoh(𝒪_Y)`.

## References

* [Stacks Project, Tag 0AA6](https://stacks.math.columbia.edu/tag/0AA6)
* [Stacks Project, Tag 0AA8](https://stacks.math.columbia.edu/tag/0AA8)
* [Stacks Project, Tag 0E9U](https://stacks.math.columbia.edu/tag/0E9U)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- **A flat ring homomorphism has finite Tor dimension.** -/
theorem hasFiniteTorDimensionRingHom_of_flat {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : φ.Flat) : HasFiniteTorDimensionRingHom φ := by
  let := φ.toAlgebra
  have : Module.Flat R S := hφ
  refine ⟨0, 0, (DCAG.TorAmplitude.hasTorAmplitudeCanonical_iff_hasFlatRepresentative
    R _ 0 0).2 ⟨(CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R S),
      fun i ↦ ?_, inferInstance, inferInstance, ⟨Iso.refl _⟩⟩⟩
  obtain rfl | h := eq_or_ne i 0
  · exact Module.Flat.of_linearEquiv
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R S)).toLinearEquiv)
  · have : Subsingleton (((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj
        (ModuleCat.of R S)).X i) :=
      ModuleCat.subsingleton_of_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i h)
    infer_instance

/-- **Derived pullback along a flat morphism preserves bounded below objects.** -/
theorem isBoundedBelow_quasiCoherentDerivedPullback_obj_of_flat {Z W : Scheme.{u}} (e : Z ⟶ W)
    [Flat e] (K : quasiCoherentDerivedCategory W)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    DerivedCategoryB.IsBoundedBelow ((quasiCoherentDerivedPullback' e).obj K).obj := by
  have := preservesFiniteLimits_modulesPullback_of_flat e
  have := AlgebraicGeometry.preservesFiniteColimits_modulesPullback e
  obtain ⟨n₀, hn₀⟩ := hK
  exact ⟨n₀, fun m hm ↦ ((Scheme.Modules.pullback e).map_isZero (hn₀ m hm)).of_iso
    ((DerivedCategory.homologyFunctor Z.Modules m).mapIso
        ((derivedPullbackMapDerivedIso e).app K.obj) ≪≫
      (CategoryTheory.Functor.mapDerivedCategoryHomologyIso (Scheme.Modules.pullback e) m).app
        K.obj)⟩

section Chart

variable {X' X Y' Y : Scheme.{u}} [CompactSpace X'] [QuasiSeparatedSpace X'] [CompactSpace X]
  [QuasiSeparatedSpace X] [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
  {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
  [IsProper f] [Flat g] [IsNoetherian Y] [IsNoetherian Y']

omit [AlgebraicGeometry.IsNoetherian Y'] in
/-- [Stacks, Tag 0AA8], part (3), for `g` flat, for the base change map as
`DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange`. -/
private theorem isIso_rightAdjointBaseChange_app_of_flat_right_of_isAffine
    (sq : IsPullback g' f' f g) [IsAffine Y] [IsAffine Y'] (K : quasiCoherentDerivedCategory Y)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI := isIso_rightAdjointSquare_of_torIndependent sq (torIndependent_of_flat_right f g)
    IsIso ((DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
      (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
      (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
      (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
      (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
        (isQuasicoherent_homology_derivedPushforward_of_qcqs g'))
      (quasiCoherentDerivedPullbackCompIso f' g)
      (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
      (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
      (twistedInverseImageAdjunction f'
        (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))).app K) := by
  have hT := torIndependent_of_flat_right f g
  have hflat : g.appTop.hom.Flat := by
    have h := g.flat_appLE (isAffineOpen_top Y) (isAffineOpen_top Y') (by simp)
    have happ : g.appLE ⊤ ⊤ (by simp) = g.appTop := Scheme.Hom.appLE_eq_app g
    rwa [happ] at h
  have h := isIso_twistedInverseImageBaseChangeMap_app_of_finiteTorDimension sq hT
    (hasFiniteTorDimensionRingHom_of_flat _ hflat) K hK
  have := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq hT
  have := isIso_rightAdjointSquare_of_torIndependent sq hT
  rwa [twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange] at h

/-- For `f` proper, `g` flat, `Y` and `Y'` Noetherian and affine opens `V ⊆ Y` and `V' ⊆ g⁻¹(V)`,
the base change map `L(g')^*a(K) ⟶ a'(Lg^*K)` of [Stacks, Tag 0AA6] is invertible on `f'⁻¹(V')` for
`K` bounded below. -/
theorem isIso_map_rightAdjointBaseChange_app_of_isAffineOpen_of_flat_right
    (sq : IsPullback g' f' f g) (V : Y.Opens) (hV : IsAffineOpen V) (V' : Y'.Opens)
    (hV' : IsAffineOpen V') (hVV' : V' ≤ g ⁻¹ᵁ V) (K : quasiCoherentDerivedCategory Y)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI := isIso_rightAdjointSquare_of_torIndependent sq (torIndependent_of_flat_right f g)
    IsIso ((quasiCoherentDerivedPullback' (f' ⁻¹ᵁ V').ι).map
      ((DCAG.CategoryTheory.BaseChange.rightAdjointBaseChange
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (quasiCoherentDerivedAdjunction f' (isQuasicoherent_homology_derivedPullback' f')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))
        (quasiCoherentDerivedAdjunction g (isQuasicoherent_homology_derivedPullback' g)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g))
        (quasiCoherentDerivedAdjunction g' (isQuasicoherent_homology_derivedPullback' g')
          (isQuasicoherent_homology_derivedPushforward_of_qcqs g'))
        (quasiCoherentDerivedPullbackCompIso f' g)
        (quasiCoherentDerivedPullbackCompIso g' f ≪≫ quasiCoherentDerivedPullbackCongr sq.w)
        (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
        (twistedInverseImageAdjunction f'
          (isQuasicoherent_homology_derivedPushforward_of_qcqs f'))).app K)) := by
  have : IsAffine V.toScheme := hV
  have : IsAffine V'.toScheme := hV'
  have : IsNoetherian V.toScheme := isNoetherian_of_isOpenImmersion V.ι
  have : IsProper f' := MorphismProperty.of_isPullback sq inferInstance
  have sq₂ := (isPullback_morphismRestrict f' V').flip
  have sqC := (isPullback_morphismRestrict f V).flip
  have : IsNoetherian V'.toScheme := isNoetherian_of_isOpenImmersion V'.ι
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_preimage f' V'
  obtain ⟨_, _⟩ := compactSpace_and_quasiSeparatedSpace_preimage f V
  have : IsProper (f ∣_ V) := MorphismProperty.of_isPullback sqC inferInstance
  have sqO := sq₂.paste_horiz sq
  have sqD := DCAG.Cohomology.DerivedBaseChange.isPullback_resLE_morphismRestrict sq hVV'
  have hD := isIso_rightAdjointBaseChange_app_of_flat_right_of_isAffine sqD
    ((quasiCoherentDerivedPullback' V.ι).obj K)
    (isBoundedBelow_quasiCoherentDerivedPullback_obj_of_flat V.ι K hK)
  have hC := isIso_rightAdjointBaseChange_app_of_isOpenImmersion _ _ _ _ sqC K hK
  have hO := (isIso_rightAdjointBaseChange_app_iff_of_paste_of_torIndependent sqC sqD sqO
    (Scheme.Hom.resLE_comp_ι _ _) (Scheme.Hom.resLE_comp_ι _ _)
    (torIndependent_of_flat_right f V.ι) (torIndependent_of_flat_right (f ∣_ V) _)
    (torIndependent_of_flat_right f (V'.ι ≫ g)) K hD).2 (Functor.map_isIso _ _)
  have hB := isIso_rightAdjointBaseChange_app_of_isOpenImmersion _ _ _ _ sq₂
    ((quasiCoherentDerivedPullback' g).obj K)
    (isBoundedBelow_quasiCoherentDerivedPullback_obj_of_flat g K hK)
  exact (isIso_rightAdjointBaseChange_app_iff_of_paste_of_torIndependent sq sq₂ sqO rfl rfl
    (torIndependent_of_flat_right f g) (torIndependent_of_flat_right f' V'.ι)
    (torIndependent_of_flat_right f (V'.ι ≫ g)) K hB).1 hO

end Chart

/-- **Flat base change of the twisted inverse image of a proper morphism.**  Let `f : X ⟶ Y` be
proper and `g : Y' ⟶ Y` flat, with `Y` and `Y'` Noetherian.  Then the base change map
`L(g')^*a(K) ⟶ a'(Lg^*K)` of [Stacks, Tag 0AA6] is invertible for every `K ∈ D⁺_QCoh(𝒪_Y)`.  See
also [Stacks, Tag 0E9U]. -/
theorem isIso_twistedInverseImageBaseChangeMap_app_of_isProper_of_flat_right
    {X' X Y' Y : Scheme.{u}} [QuasiSeparatedSpace Y'] [QuasiSeparatedSpace Y]
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (sq : IsPullback g' f' f g) [IsProper f] [Flat g] [IsNoetherian Y] [IsNoetherian Y']
    (K : quasiCoherentDerivedCategory Y) (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    haveI : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
    haveI : QuasiCompact f' := MorphismProperty.of_isPullback sq inferInstance
    haveI : QuasiSeparated f' := MorphismProperty.of_isPullback sq inferInstance
    haveI : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
    haveI : QuasiSeparatedSpace X' := quasiSeparatedSpace_of_quasiSeparated f'
    haveI := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq
      (torIndependent_of_flat_right f g)
    IsIso ((twistedInverseImageBaseChangeMap g' f' f g
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs g)
      sq).app K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : QuasiCompact f' := MorphismProperty.of_isPullback sq inferInstance
  have : QuasiSeparated f' := MorphismProperty.of_isPullback sq inferInstance
  have : CompactSpace X' := QuasiCompact.compactSpace_of_compactSpace f'
  have : QuasiSeparatedSpace X' := quasiSeparatedSpace_of_quasiSeparated f'
  have := isIso_twistedInverseImagePushforwardBaseChange_of_torIndependent sq
    (torIndependent_of_flat_right f g)
  have := isIso_rightAdjointSquare_of_torIndependent sq (torIndependent_of_flat_right f g)
  rw [twistedInverseImageBaseChangeMap_eq_rightAdjointBaseChange sq]
  exact isIso_of_forall_isIso_quasiCoherentDerivedPullback _
    (isOpenCover_preimage_affineOpens f' g) _ fun i ↦
      isIso_map_rightAdjointBaseChange_app_of_isAffineOpen_of_flat_right sq _ i.1.1.2 _ i.1.2.2
        i.2 K hK

end DCAG.Duality

end
