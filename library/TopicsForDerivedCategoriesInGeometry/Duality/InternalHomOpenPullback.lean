/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.PullbackVanishing
public import Preliminaries.DerivedCategories.LocallySmallTransport
public import TopicsForDerivedCategoriesInGeometry.Duality.OpenKernel
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.InternalHom.FirstVariable

/-!
# Internal Homs and restriction to an open, for unbounded targets

Let `v : Y ⟶ Z` be a quasi-compact open immersion of quasi-compact quasi-separated algebraic spaces
and `P ∈ D_qc(Z)` pseudo-coherent and bounded below with `Lv^*P` perfect.  Then
`Lv^*𝐑𝓗om(P, E) ⟶ 𝐑𝓗om(Lv^*P, Lv^*E)` is an isomorphism for every `E ∈ D_qc(Z)`.

## Main results

* `isIso_pullQc_map_qcHomMapLeft`: `Lv^*𝐑𝓗om(-, E)` inverts a map with fibre `K₁` if
  `Lv^*𝐑𝓗om(K₁, E) = 0`.
* `isIso_qcHomPullbackMap_of_isOpenImmersion`: the comparison map is an isomorphism
  ([Nee23, Lemma 5.19 (i)], for an open immersion).

## References

* [Nee23], Lemma 5.19.
* [Stacks Project, Tag 08EK](https://stacks.math.columbia.edu/tag/08EK).

## Tags

internal hom, open immersion, pseudo-coherent, perfect complex, compact object
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  ZeroObject
  AlgebraicGeometry AlgebraicGeometry.Space CategoryTheory.Pretriangulated.Opposite

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y Z : AlgebraicSpaces B S hS}
  (v : Y ⟶ Z)
  {QZ : D B S hS Z ⥤ (AlgebraicSpace.Dqc Z).FullSubcategory} (adjZ : (AlgebraicSpace.Dqc Z).ι ⊣ QZ)
  {QY : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory} (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ QY)

/-- Let `T` be a distinguished triangle `K₁ ⟶ K₂ ⟶ K₃ ⟶` of `D_qc(Z)` with
`Lv^*𝐑𝓗om(K₁, E) = 0`.  Then `Lv^*𝐑𝓗om(K₃, E) ⟶ Lv^*𝐑𝓗om(K₂, E)` is an isomorphism. -/
theorem isIso_pullQc_map_qcHomMapLeft [(pullQc v).CommShift ℤ] [(pullQc v).IsTriangulated]
    (T : Triangle (AlgebraicSpace.Dqc Z).FullSubcategory) (hT : T ∈ distTriang _)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (h₁ : IsZero ((pullQc v).obj ((qcHom adjZ T.obj₁).obj E))) :
    IsIso ((pullQc v).map (qcHomMapLeft adjZ T.mor₂ E)) := by
  let := adjZ.rightAdjointCommShift ℤ
  have := adjZ.commShift_of_leftAdjoint ℤ
  have := adjZ.isTriangulated_rightAdjoint
  have h : IsZero ((qcHomFlip QZ E ⋙ pullQc v).obj (op T.obj₁)) := by
    rwa [Functor.comp_obj, qcHomFlip_obj adjZ]
  exact (isIso_map_qcHomMapLeft_iff adjZ (pullQc v) T.mor₂ E).mpr ((Triangle.isZero₃_iff_isIso₁ _
    ((qcHomFlip QZ E ⋙ pullQc v).map_distinguished _ (op_distinguished T hT))).1 h)

/-- The comparison map `Lv^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(Lv^*K, Lv^*E)` is an isomorphism if it is one for a
`G` with a map `α : G ⟶ K` inverted by `Lv^*` and by `Lv^*𝐑𝓗om(-, E)`. -/
theorem isIso_qcHomPullbackMap_of_isIso_map {G K : (AlgebraicSpace.Dqc Z).FullSubcategory}
    (α : G ⟶ K)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) (hα : IsIso ((pullQc v).map α))
    (hE : IsIso ((pullQc v).map (qcHomMapLeft adjZ α E)))
    (hG : IsIso (qcHomPullbackMap v adjZ adjY G E)) :
    IsIso (qcHomPullbackMap v adjZ adjY K E) := by
  have : IsIso (qcHomMapLeft adjY ((pullQc v).map α) ((pullQc v).obj E)) :=
    isIso_qcHomMapLeft adjY _ _
  have h := qcHomPullbackMap_naturality_left adjZ adjY v α E
  exact IsIso.of_isIso_fac_right h.symm

/-- The objects of `D_qc(Z)` which are pseudo-coherent and bounded below. -/
def pseudoCoherentPlus (Z : AlgebraicSpaces B S hS) :
    ObjectProperty (AlgebraicSpace.Dqc Z).FullSubcategory :=
  fun K ↦ AlgebraicSpace.IsPseudoCoherent Z K.obj ∧ DerivedCategoryB.IsBoundedBelow K.obj

/-- An object lies in `pseudoCoherentPlus Z` if and only if it is pseudo-coherent and bounded
below. -/
theorem pseudoCoherentPlus_iff {K : (AlgebraicSpace.Dqc Z).FullSubcategory} :
    pseudoCoherentPlus Z K ↔
      AlgebraicSpace.IsPseudoCoherent Z K.obj ∧ DerivedCategoryB.IsBoundedBelow K.obj :=
  .rfl

instance instIsClosedUnderIsomorphismsPseudoCoherentPlus :
    (pseudoCoherentPlus Z).IsClosedUnderIsomorphisms where
  of_iso e h :=
    let e' := (AlgebraicSpace.Dqc Z).ι.mapIso e
    ⟨(RingedSite.isPseudoCoherentObject (smallEtaleRingedSite B S hS Z.1 Z.2)).prop_of_iso e' h.1,
      DerivedCategoryB.isBoundedBelow_of_iso e' h.2⟩

/-- The pseudo-coherent and bounded below objects form a triangulated subcategory of `D_qc(Z)`. -/
instance instIsTriangulatedPseudoCoherentPlus : (pseudoCoherentPlus Z).IsTriangulated where
  exists_zero :=
    have h := (isZero_iff_isZero_obj (0 : (AlgebraicSpace.Dqc Z).FullSubcategory)).1 (isZero_zero _)
    ⟨0, isZero_zero _, RingedSite.isPseudoCoherent_of_isZero _ _ h,
      (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 ⟨0, (DerivedCategory.isGE_iff _ _).2
        fun _ _ ↦ Functor.map_isZero _ h⟩⟩
  isStableUnderShiftBy n := ⟨fun K hK ↦
    let e := ((AlgebraicSpace.Dqc Z).ι.commShiftIso n).app K
    ⟨(RingedSite.isPseudoCoherentObject (smallEtaleRingedSite B S hS Z.1 Z.2)).prop_of_iso
        e.symm
        (RingedSite.isPseudoCoherentObject_shift (smallEtaleRingedSite B S hS Z.1 Z.2) hK.1 n),
      DerivedCategoryB.isBoundedBelow_of_iso e.symm (DerivedCategoryB.isBoundedBelow_shift _ hK.2)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun _ hT h₁ h₃ ↦
    have hT' := (AlgebraicSpace.Dqc Z).ι.map_distinguished _ hT
    ⟨(RingedSite.isPseudoCoherent_of_distinguished
        (smallEtaleRingedSite B S hS Z.1 Z.2) _ hT').2.1 h₁.1 h₃.1,
      DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ hT' h₁.2 h₃.2⟩

section Lift

variable (hv : IsOpenImmersion B S hS v.hom)
  (hZqc : IsQuasiCompactSpace B S hS Z.1)
  (hZqs : IsQuasiSeparatedSpace Z)

include hv hZqc hZqs

/-- **[Nee23, Lemma 5.19 (i)] for an open immersion**: let `v : Y ⟶ Z` be an open
immersion of quasi-compact quasi-separated algebraic spaces and `P ∈ D_qc(Z)` pseudo-coherent and
bounded below with `Lv^*P` perfect.  Then `Lv^*𝐑𝓗om(P, E) ⟶ 𝐑𝓗om(Lv^*P, Lv^*E)` is an isomorphism
for every `E ∈ D_qc(Z)`. -/
theorem isIso_qcHomPullbackMap_of_isOpenImmersion (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (P : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hP : pseudoCoherentPlus Z P) (hPv : AlgebraicSpace.Perf Y ((pull v).obj P.obj))
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) : IsIso (qcHomPullbackMap v adjZ adjY P E) := by
  have hvqc := isQuasiCompact_of_isQuasiCompactSpace B S hS Z.2 hZqs hYqc v.hom
  have hYqs : IsQuasiSeparatedSpace Y :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS Y.2 hZqs
      (isQuasiSeparated_of_isOpenImmersion v hv)
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  have hvf : IsFlat B S hS v.hom := isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hv)
  obtain ⟨G, α, hG, hα⟩ := exists_isCompactObject_hom_biprod_shift v hv hvqc hZqc hZqs P
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Y hYqc hYqs _).2 hPv)
  have hGp := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Z hZqc hZqs G).1 hG
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hZqc G.obj hGp
  obtain ⟨K, i, j, hT⟩ := distinguished_cocone_triangle₁ α
  have hK : pseudoCoherentPlus Z K := (pseudoCoherentPlus Z).ext_of_isTriangulatedClosed₁ _ hT
    ⟨RingedSite.isPseudoCoherent_of_isPerfect_general _ hGp,
      (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 ⟨a, ha⟩⟩
    ((pseudoCoherentPlus Z).ext_of_isTriangulatedClosed₂ _
      (binaryBiproductTriangle_distinguished P (P⟦(1 : ℤ)⟧)) hP
      ((pseudoCoherentPlus Z).le_shift (1 : ℤ) _ hP))
  have hKv : IsZero ((pullQc v).obj K) :=
    (Triangle.isZero₁_iff_isIso₂ _ ((pullQc v).map_distinguished _ hT)).2 hα
  have h := isIso_qcHomPullbackMap_of_isIso_map v adjZ adjY α E hα
    (isIso_pullQc_map_qcHomMapLeft v adjZ _ hT E
      (isZero_pullQc_qcHom_of_isZero_pullQc v hvf adjZ adjY K hK.1 ⟨hK.2, K.property⟩ hKv E))
    (isIso_qcHomPullbackMap_of_perf v adjZ adjY G E hGp)
  let r : Retract P (P ⊞ P⟦(1 : ℤ)⟧) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  exact (isIso_qcHomPullbackNatTrans_app_iff adjZ adjY v P E).mp
    ((MorphismProperty.isomorphisms _).of_retract
      (NatTrans.retractArrowApp (qcHomPullbackNatTrans adjZ adjY v E) r.op)
      ((isIso_qcHomPullbackNatTrans_app_iff adjZ adjY v _ E).mpr h))

end Lift

end DCAG.Duality
