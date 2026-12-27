/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.Perfect.MayerVietoris
public import FourierMukai.WeakApproximability.AlgebraicSpace.Recollement
public import FourierMukai.WeakApproximability.AlgebraicSpace.OpenPushforward
public import StacksFrontier.AlgebraicGeometry.Spaces.SeparationCancellation

/-!
# GL26 Lemma 2.22 (`lem:neeman187`): `f^× ≅ f^!` for proper `f`, over algebraic spaces

Guisado Villalgordo–Lank (GL26), **Lemma 2.22** (`lem:neeman187`, [Nee23, Theorem 1.8.7]): let
`f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`; if `f` is proper, there is a natural
isomorphism `f^× ≅ f^!` on `D_qc`.

`nonempty_upperTimes_iso_upperShriek_of_isProperHom` proves it for **every** Nagata compactification
`f = p ∘ j` defining `f^!` (`upperShriek`); `upperTimesIsoUpperShriek` is the isomorphism.  It holds
more generally for `f : Y ⟶ X` proper with `Y` and `X` quasi-compact and quasi-separated
(`upperTimesIsoUpperShriek`).

## Main definitions

* `FourierMukai.Duality.pushPullAdj`: `Rj_* ⊣ Lj^*` on `D(𝒪)` for `j : U ⟶ X` an open immersion
  with closed image: the bijection `Hom(Rj_*M, E) ≃ Hom(Rj_*M, Rj_*Lj^*E) ≃ Hom(M, Lj^*E)`
  (`bijective_comp_unit`, then full faithfulness of `Rj_*`).
* `FourierMukai.Duality.pushQcPullQcAdj`: `Rj_* ⊣ Lj^*` on `D_qc` for an open immersion with
  closed image: the restriction of `pushPullAdj` to the full subcategories `D_qc` (Mathlib's
  `Adjunction.restrictFullyFaithful`).
* `FourierMukai.Duality.upperTimesIsoPullQc`: `j^× ≅ Lj^*` on `D_qc` for an open immersion `j`
  with closed image (uniqueness of right adjoints of `Rj_*`).
* `FourierMukai.Duality.upperTimesIsoUpperShriek`: the isomorphism `f^× ≅ f^!` of Lemma 2.22
  (`lem:neeman187`) for a proper `f : Y ⟶ X`, `Y` quasi-compact quasi-separated and `X`
  quasi-compact quasi-separated, and *any* Nagata compactification `c : f = p ∘ j` defining `f^! =
  Lj^* ∘ p^×`: `f^× ≅ (p ∘ j)^× ≅ j^× ∘ p^× ≅ Lj^* ∘ p^×` (`upperTimesCompIso`,
  `upperTimesIsoPullQc`; `j` is proper by Stacks 04NX (2), so its image is closed).

## Main results

* `FourierMukai.Duality.exists_triangle_unit`: the cone of the unit `E ⟶ Rj_*Lj^*E` is supported
  off the image of `j`, for `j` an open immersion: its restriction to `U` vanishes, the counit
  `Lj^*Rj_* ⟶ 1` being invertible (`Rj_*` is fully faithful,
  `AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`), and an object
  whose restriction to `U` vanishes is supported off `|U|` (Stacks 08GF,
  `AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`).
* `FourierMukai.Duality.bijective_comp_unit`: composing with the unit `E ⟶ Rj_*Lj^*E` is a
  bijection on morphisms out of `Rj_*M`, for `j` an open immersion with closed image: the cone of
  the unit and its desuspension are supported off the image of `j` (`exists_triangle_unit`), so
  morphisms from `Rj_*M` into them vanish (`hom_push_eq_zero`).
* `FourierMukai.Duality.nonempty_upperTimes_iso_upperShriek_of_isProperHom`: Lemma 2.22
  (`lem:neeman187`): let `f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`; if `f` is proper,
  there is a natural isomorphism `f^× ≅ f^!` on `D_qc`, for `f^! = Lj^* ∘ p^×` defined by any
  Nagata compactification `f = p ∘ j`.

## Implementation notes

### Proof

Let `f = p ∘ j`, `j : Y ⟶ Y'` an open immersion and `p : Y' ⟶ X` proper.

1. `j` is proper (Stacks 04NX (2): `p ∘ j = f` is proper and `p` is separated), so its image
   `|j|(|Y|)` is open (`j` is an open immersion) and closed (`j` is universally closed).
2. **`Rj_* ⊣ Lj^*` on `D(𝒪)`** for an open immersion `j : U ⟶ X` with closed image `W`
   (`pushPullAdj`).  Let `V ⊆ X` be the open subspace with `|V| = |X| ∖ W`.
   * For `M ∈ D(𝒪_U)` and `N` supported on `|X| ∖ W`, every `Rj_*M ⟶ N` is zero
     (`hom_push_eq_zero`), because `Rj_*M` is supported on the closed set `W` (Stacks 0AFJ).  This
     holds for every morphism from an object supported on a closed `T` to an object supported off an
     open `W₀ ⊇ T` (`hom_eq_zero_of_supported`): with `v : V ⟶ X` the open complement of `T`, the
     unit `N ⟶ Rv_*(N|_V)` is invertible (Stacks 08GG (1)(a), for the elementary distinguished
     square `(W₀ ⊆ X, v)`), and the source restricts to zero on `V` (Stacks 08GF, 04K5).
   * For `E ∈ D(𝒪_X)`, the cone `C` of the unit `E ⟶ Rj_*Lj^*E` restricts to zero on `U`
     (the counit `Lj^*Rj_* ⟶ 1` is invertible: `Rj_*` is fully faithful), so `C` is supported on
     `|X| ∖ W` (Stacks 08GF), and so are its shifts.  Hence composing with the unit is a
     bijection `Hom(Rj_*M, E) ≃ Hom(Rj_*M, Rj_*Lj^*E)` (`bijective_comp_unit`), and
     `Hom(Rj_*M, Rj_*Lj^*E) ≃ Hom(M, Lj^*E)` by full faithfulness of `Rj_*`.
3. Restricting to `D_qc` (Stacks 08FA, 08F4), `Lj^*` is a right adjoint of `Rj_*`, hence
   `j^× ≅ Lj^*` on `D_qc` (`upperTimesIsoPullQc`, uniqueness of adjoints).
4. `f^× ≅ (p ∘ j)^× ≅ j^× ∘ p^× ≅ Lj^* ∘ p^× = f^!` by `δ(j, p)` (`upperTimesCompIso`).

The proofs use AxiomMath's `AlgebraicGeometry.Space.qcohDerived_derivedModulePushforward_obj`,
`AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback`,
`AlgebraicGeometry.Space.isLeftAdjoint_quasicoherentDerivedPushforward`,
`AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated`, and
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isQuasiCompact`,
`AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`,
`AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`,
`AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset`,
`AlgebraicGeometry.Space.isIso_unit_derivedRestrict_of_cohomologySupportedOn`,
`AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint`,
`AlgebraicGeometry.Space.derivedCategoryB_supportedModules_derivedPushforward`,
`AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`, and
`AlgebraicGeometry.Space.isTriangulated_cohomologySupportedOn`.

## References

* [Nee23] Theorem 1.8.7.
* [GL26] Lemma 2.22.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04K5, 04NX, 08F4, 08FA, 08GF, 08GG,
  0AFJ.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

open FourierMukai.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective

attribute [local instance] pointTopology

attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A morphism from an object supported on a closed `T` to an object supported off an open
`W₀ ⊇ T` vanishes** (Stacks 08GG (1)(a), 0AFJ, 08GF): the elementary distinguished square
`(W₀, |X| ∖ T)` covers `X`, the target is `Rv_*` of its restriction to `V = |X| ∖ T`, and the
source restricts to zero on `V`, so the morphism vanishes (AxiomMath's
`eq_zero_of_isZero_obj_of_isIso_unit`). -/
theorem hom_eq_zero_of_supported {X : AlgebraicSpaces B S hS} (T W₀ : Set (points B S hS X.1))
    (hT : IsClosed T) (hW₀ : IsOpen W₀) (hTW : T ⊆ W₀) {A N : D B S hS X}
    (hA : CohomologySupportedOn B S hS X.1 X.2 T A)
    (hN : CohomologySupportedOn B S hS X.1 X.2 W₀ᶜ N) (φ : A ⟶ N) : φ = 0 := by
  have hUo := isOpenSubspace_openSubspaceOfPoints B S hS X.2 W₀ hW₀
  have hVo := isOpenSubspace_openSubspaceOfPoints B S hS X.2 Tᶜ hT.isOpen_compl
  have hrU := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1) W₀
  have hrV := range_pointsMap_ι_openSubspaceOfPoints B S hS (F := X.1) Tᶜ
  have hsq := AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_compl_subset B S hS X.2
    (openSubspaceOfPoints B S hS X.1 W₀) hUo hVo.1
    (openSubspaceOfPoints B S hS X.1 Tᶜ).ι hVo.2 (by
      rw [hrU, hrV]; exact Set.compl_subset_compl.2 hTW)
  let v := edsEtaleHom B S hS hsq
  let adjv := etaleDerivedModuleAdjunction B S hS v (isEtale_edsEtaleHom B S hS hsq)
  have hη : IsIso (adjv.unit.app N) :=
    AlgebraicGeometry.Space.isIso_unit_derivedRestrict_of_cohomologySupportedOn B S hS hsq adjv N
      (by rwa [edsComplementPoints, hrU])
  have h0 : IsZero ((smallEtaleDerivedModulePullback B S hS v).obj A) :=
    AlgebraicGeometry.Space.isZero_smallEtaleDerivedModulePullback_of_disjoint v T _ hA (by
      rw [edsEtaleHom_hom]
      exact disjoint_compl_left.mono_left hrV.le)
  have h0' : IsZero ((etaleModulePullback.{u, u} B S hS v
      (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj A) :=
    h0.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS v _).app _).symm
  have := adjv.right_adjoint_additive
  exact Stacks.Duality.QcqsGeneration.eq_zero_of_isZero_obj_of_isIso_unit adjv h0' hη φ

/-! ### `Rj_* ⊣ Lj^*` for an open immersion with closed image -/

section OpenClosed

variable {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)

/-- **Morphisms from `Rj_*M` to an object supported off the image of `j` vanish**, for `j` an
open immersion with closed image (Stacks 08GG (1)(a), 0AFJ, 08GF): `Rj_*M` is supported on the image
(`hom_eq_zero_of_supported`). -/
theorem hom_push_eq_zero (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (M : D B S hS U)
    {N : D B S hS X}
    (hN : CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS U.1 j.hom))ᶜ N)
    (φ : (push j).obj M ⟶ N) : φ = 0 :=
  hom_eq_zero_of_supported _ _ hcl
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj).isOpen_range subset_rfl
    (push_supported _ j hcl fun i ↦ by rw [Set.preimage_range]; exact Set.subset_univ _) hN φ

/-- **The cone of the unit `E ⟶ Rj_*Lj^*E` is supported off the image of `j`**, for `j` an open
immersion: its restriction to `U` vanishes, the counit `Lj^*Rj_* ⟶ 1` being invertible (`Rj_*`
is fully faithful, `AlgebraicGeometry.Space.isIso_etaleDerivedModuleAdjunction_counit_of_mono`), and
an object whose restriction to `U` vanishes is supported off `|U|` (Stacks 08GF,
`AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback`). -/
theorem exists_triangle_unit (hj : IsOpenImmersion B S hS j.hom)
    (E : D B S hS X) :
    ∃ (C : D B S hS X)
      (g : (push j).obj ((pull j).obj E) ⟶ C) (h : C ⟶ E⟦(1 : ℤ)⟧),
      Pretriangulated.Triangle.mk ((pullPushAdj j).unit.app E) g h ∈ distTriang _ ∧
        CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS U.1 j.hom))ᶜ C := by
  obtain ⟨C, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle
    ((pullPushAdj j).unit.app E)
  refine ⟨C, g, h, hT, ?_⟩
  have hff := pushFullyFaithful j hj
  have := hff.full
  have := hff.faithful
  have hiso : IsIso ((pull j).map ((pullPushAdj j).unit.app E)) := by
    have h1 := (pullPushAdj j).left_triangle_components E
    have : IsIso ((pull j).map ((pullPushAdj j).unit.app E) ≫
        (pullPushAdj j).counit.app ((pull j).obj E)) := by
      rw [h1]; exact CategoryTheory.IsIso.id _
    exact IsIso.of_isIso_comp_right _ ((pullPushAdj j).counit.app ((pull j).obj E))
  have hz : IsZero ((pull j).obj C) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ ((pull j).map_distinguished _ hT)).2 hiso
  have hét := isEtale_of_isOpenImmersion B S hS hj
  exact (AlgebraicGeometry.Space.cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S
    hS) j hét C (hz.of_iso ((smallEtaleDerivedModulePullbackIsoEtale B S hS j hét).app C).symm)

/-- **Composing with the unit `E ⟶ Rj_*Lj^*E` is a bijection on morphisms out of `Rj_*M`**, for
`j` an open immersion with closed image: the cone of the unit and its desuspension are supported
off the image of `j` (`exists_triangle_unit`), so morphisms from `Rj_*M` into them vanish
(`hom_push_eq_zero`). -/
theorem bijective_comp_unit (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (M : D B S hS U)
    (E : D B S hS X) :
    Function.Bijective (fun φ : (push j).obj M ⟶ E ↦ φ ≫ (pullPushAdj j).unit.app E) := by
  obtain ⟨C, g, h, hT, hC⟩ := exists_triangle_unit j hj E
  have hC' : CohomologySupportedOn B S hS X.1 X.2 (Set.range (pointsMap B S hS U.1 j.hom))ᶜ
      (C⟦(-1 : ℤ)⟧) :=
    ((isTriangulated_support X
      (Set.range (pointsMap B S hS U.1 j.hom))ᶜ).toIsStableUnderShift.isStableUnderShiftBy
        (-1 : ℤ)).le_shift C hC
  constructor
  · intro φ₁ φ₂ h12
    simp only at h12
    have h0 : (φ₁ - φ₂) ≫ (pullPushAdj j).unit.app E = 0 := by
      rw [Preadditive.sub_comp, h12, sub_self]
    obtain ⟨k, hk⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _
      (Pretriangulated.inv_rot_of_distTriang _ hT) (φ₁ - φ₂) h0
    have hk0 : k = 0 := hom_push_eq_zero j hj hcl M hC' k
    rw [hk0, zero_comp] at hk
    exact sub_eq_zero.1 hk
  · intro ψ
    obtain ⟨φ, hφ⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ hT ψ
      (hom_push_eq_zero j hj hcl M hC (ψ ≫ g))
    exact ⟨φ, hφ.symm⟩

/-- The bijection `Hom(Rj_*M, E) ≃ Hom(Rj_*M, Rj_*Lj^*E)`, composition with the unit
`E ⟶ Rj_*Lj^*E`, for `j` an open immersion with closed image (`bijective_comp_unit`). -/
def compUnitEquiv (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) (M : D B S hS U) (E : D B S hS X) :
    ((push j).obj M ⟶ E) ≃ ((push j).obj M ⟶ (push j).obj ((pull j).obj E)) :=
  Equiv.ofBijective _ (bijective_comp_unit j hj hcl M E)

theorem compUnitEquiv_apply (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) {M : D B S hS U} {E : D B S hS X}
    (φ : (push j).obj M ⟶ E) :
    compUnitEquiv j hj hcl M E φ = φ ≫ (pullPushAdj j).unit.app E :=
  rfl

@[simp]
theorem compUnitEquiv_symm_apply_comp (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) {M : D B S hS U} {E : D B S hS X}
    (ψ : (push j).obj M ⟶ (push j).obj ((pull j).obj E)) :
    (compUnitEquiv j hj hcl M E).symm ψ ≫ (pullPushAdj j).unit.app E = ψ := by
  rw [← compUnitEquiv_apply j hj hcl, Equiv.apply_symm_apply]

/-- **`Rj_* ⊣ Lj^*` on `D(𝒪)`** for `j : U ⟶ X` an open immersion with closed image: the
bijection `Hom(Rj_*M, E) ≃ Hom(Rj_*M, Rj_*Lj^*E) ≃ Hom(M, Lj^*E)` (`bijective_comp_unit`, then
full faithfulness of `Rj_*`). -/
def pushPullAdj (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) : push j ⊣ pull j :=
  let hff := pushFullyFaithful j hj
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M E ↦ (compUnitEquiv j hj hcl M E).trans hff.homEquiv.symm
      homEquiv_naturality_left_symm := fun {M' M E} f g ↦ by
        apply (compUnitEquiv j hj hcl M' E).injective
        simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
          compUnitEquiv_apply, Category.assoc, compUnitEquiv_symm_apply_comp,
          Functor.FullyFaithful.homEquiv_apply, Functor.map_comp]
      homEquiv_naturality_right := fun {M E E'} f g ↦ by
        apply hff.homEquiv.injective
        simp only [Equiv.trans_apply, compUnitEquiv_apply,
          Functor.FullyFaithful.homEquiv_apply, Functor.FullyFaithful.homEquiv_symm_apply,
          Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc,
          Adjunction.unit_naturality] }

/-- The bijection `Hom(Rj_*M, E) ≃ Hom(M, Lj^*E)` of the adjunction `Rj_* ⊣ Lj^*` is composition
with the unit `E ⟶ Rj_*Lj^*E`, followed by the inverse of `Rj_*` on morphisms. -/
theorem pushPullAdj_homEquiv (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) (M : D B S hS U) (E : D B S hS X) :
    (pushPullAdj j hj hcl).homEquiv M E =
      (compUnitEquiv j hj hcl M E).trans (pushFullyFaithful j hj).homEquiv.symm := by
  rw [pushPullAdj, Adjunction.mkOfHomEquiv_homEquiv]

/-- **`Rj_* ⊣ Lj^*` on `D_qc`** for an open immersion with closed image: the restriction of
`pushPullAdj` to the full subcategories `D_qc` (Mathlib's `Adjunction.restrictFullyFaithful`). -/
def pushQcPullQcAdj (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (hjqc : IsQuasiCompact B S hS j.hom) (hjqs : IsQuasiSeparated B S hS j.hom) :
    pushQc j hjqc hjqs ⊣ pullQc j :=
  (pushPullAdj j hj hcl).restrictFullyFaithful
    (Dqc U).fullyFaithfulι (Dqc X).fullyFaithfulι
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm

/-- The counit of `Rj_* ⊣ Lj^*` on `D_qc` is that on `D(𝒪)`. -/
theorem pushQcPullQcAdj_counit_app_hom (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (hjqc : IsQuasiCompact B S hS j.hom) (hjqs : IsQuasiSeparated B S hS j.hom)
    (G : (Dqc X).FullSubcategory) :
    ((pushQcPullQcAdj j hj hcl hjqc hjqs).counit.app G).hom =
      (pushPullAdj j hj hcl).counit.app G.obj :=
  ((pushPullAdj j hj hcl).map_restrictFullyFaithful_counit_app (Dqc U).fullyFaithfulι
    (Dqc X).fullyFaithfulι _ _ G).trans ((Category.id_comp _).trans
      ((congrArg (· ≫ _) ((push j).map_id _)).trans (Category.id_comp _)))

/-- **`j^× ≅ Lj^*` on `D_qc`** for an open immersion `j` with closed image (uniqueness of right
adjoints of `Rj_*`). -/
def upperTimesIsoPullQc (hjq : IsQcqsHom j) (hj : IsOpenImmersion B S hS j.hom)
    (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom))) :
    upperTimes j hjq ≅ pullQc j :=
  (upperTimesAdj j hjq).rightAdjointUniq
    (pushQcPullQcAdj j hj hcl hjq.qc hjq.qs)

/-- The isomorphism `j^× ≅ Lj^*` carries the counit of `Rj_* ⊣ Lj^*` to that of `Rj_* ⊣ j^×`. -/
theorem map_upperTimesIsoPullQc_hom_app_comp_counit (hjq : IsQcqsHom j)
    (hj : IsOpenImmersion B S hS j.hom) (hcl : IsClosed (Set.range (pointsMap B S hS U.1 j.hom)))
    (G : (Dqc X).FullSubcategory) :
    (pushQc j hjq.qc hjq.qs).map ((upperTimesIsoPullQc j hjq hj hcl).hom.app G) ≫
        (pushQcPullQcAdj j hj hcl hjq.qc hjq.qs).counit.app G =
      (upperTimesAdj j hjq).counit.app G :=
  Adjunction.rightAdjointUniq_hom_app_counit _ _ G

end OpenClosed

/-! ### Lemma 2.22 -/

section Lemma222

/-- **The isomorphism `f^× ≅ f^!` of Lemma 2.22** (`lem:neeman187`) for a proper `f : Y ⟶ X`,
`Y` quasi-compact quasi-separated and `X` quasi-compact quasi-separated, and *any* Nagata
compactification `c : f = p ∘ j` defining `f^! = Lj^* ∘ p^×`:
`f^× ≅ (p ∘ j)^× ≅ j^× ∘ p^× ≅ Lj^* ∘ p^×` (`upperTimesCompIso`, `upperTimesIsoPullQc`; `j` is
proper by Stacks 04NX (2), so its image is closed). -/
def upperTimesIsoUpperShriek {Y X : AlgebraicSpaces B S hS} {f : Y ⟶ X} (hf : IsQcqsHom f)
    (hfp : IsProper B S hS f.hom) (c : Compactification f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) :
    upperTimes f hf ≅ upperShriek c hXqc hf.tgtQs :=
  have hpq := c.isQcqsHom_p hXqc hf.tgtQs
  have hjp : IsProper B S hS (c.j.hom ≫ c.p.hom) := by
    have := c.fac
    rw [← this] at hfp
    exact hfp
  have hjprop : IsProper B S hS c.j.hom :=
    AlgebraicGeometry.Space.isProper_of_comp_of_isSeparated B S hS Y.2 c.space.2 X.2 c.j.hom c.p.hom
      hjp c.isProper_p.1
  have hcl : IsClosed (Set.range (pointsMap B S hS Y.1 c.j.hom)) :=
    (isClosedMap_pointsMap_of_pullback_fst_id B S hS c.j.hom
      (hjprop.2.2 _ c.space.2 (𝟙 _))).isClosed_range
  have hjq : IsQcqsHom c.j :=
    ⟨hf.srcQc, hf.srcQs, hpq.srcQs, (AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace B
      S hS) B.contains_terminal c.space.2 hpq.srcQs hf.srcQc c.j.hom,
      isQuasiSeparated_of_isOpenImmersion c.j c.isOpenImmersion_j⟩
  have hjpq : IsQcqsHom (c.j ≫ c.p) := by rw [c.fac]; exact hf
  upperTimesCongr c.fac.symm hf hjpq ≪≫
    upperTimesCompIso c.j c.p hjq hpq hjpq ≪≫
    Functor.isoWhiskerLeft (upperTimes c.p hpq)
      (upperTimesIsoPullQc c.j hjq
        c.isOpenImmersion_j hcl)

/-- **Lemma 2.22** (`lem:neeman187`): let `f : Y ⟶ X` be a 1-morphism of `(Sp/S)_{Noeth,sep,fp}`.
If `f` is proper, there is a natural isomorphism `f^× ≅ f^!` on `D_qc`, for `f^! = Lj^* ∘ p^×`
defined by any Nagata compactification `f = p ∘ j`.

Source statement: Let $f\colon Y \to X$ be a $1$-morphism in $(\operatorname{Sp}/S)_{Noeth,sep,fp}$.
If $f$ is proper, then there exists a natural isomorphism $f^\times \to f^!$ on
$D_{\operatorname{qc}}$. -/
@[paper GL26 "lem:neeman187"]
theorem nonempty_upperTimes_iso_upperShriek_of_isProperHom {Y X : AlgebraicSpaces B S hS} {f : Y ⟶
    X} (hf : IsNoethSepFpHom f)
    (hfp : AlgebraicSpace.IsProperHom f) (c : Compactification f) :
    Nonempty (upperTimes f hf.isQcqsHom ≅
      upperShriek c hf.noetherian_target.1 hf.noetherian_target.2.1) :=
  ⟨upperTimesIsoUpperShriek
    hf.isQcqsHom hfp c hf.noetherian_target.1⟩

end Lemma222

end FourierMukai.Duality
