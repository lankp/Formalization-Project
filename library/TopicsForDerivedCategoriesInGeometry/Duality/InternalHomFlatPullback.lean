/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHom
public import TopicsForDerivedCategoriesInGeometry.Duality.InternalHomOpenPullback
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.TorAmplitudeSpace
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# Internal Homs and flat pullback, for unbounded targets

Let `v : Y ⟶ Z` be a flat morphism of quasi-compact quasi-separated algebraic spaces and
`P ∈ D_qc(Z)` pseudo-coherent and bounded below with `Lv^*P` perfect.  Then
`Lv^*𝐑𝓗om(P, E) ⟶ 𝐑𝓗om(Lv^*P, Lv^*E)` is an isomorphism for every `E ∈ D_qc(Z)`.

## Main results

* `isIso_qcHomPullbackMap_comp`: the comparison map of a composite is an isomorphism if those of
  the factors are.
* `isIso_qcHomPullbackMap_of_isFlat_of_perf_pull`: the comparison map is an isomorphism.
* `isIso_qcHomPullbackMap_of_range_subset_perfectLocus`: `Lv^*` commutes with the internal Hom out
  of an object that is perfect on the image of the flat morphism `v`, up to a perfect factor
  ([Nee23, Lemma 5.19 (i)]).

## References

* [Nee23], Lemma 5.19.

## Tags

internal hom, flat morphism, pseudo-coherent, perfect complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

open DCAG.WeakApproximability

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The comparison map `L(g ≫ f)^*𝐑𝓗om(K, E) ⟶ 𝐑𝓗om(L(g ≫ f)^*K, L(g ≫ f)^*E)` is an isomorphism if
the comparison maps of `f` at `(K, E)` and of `g` at `(Lf^*K, Lf^*E)` are. -/
theorem isIso_qcHomPullbackMap_comp {W Y X : AlgebraicSpaces B S hS}
    {QX : D B S hS X ⥤ (AlgebraicSpace.Dqc X).FullSubcategory}
    (adjX : (AlgebraicSpace.Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ QY)
    {QW : D B S hS W ⥤ (AlgebraicSpace.Dqc W).FullSubcategory}
    (adjW : (AlgebraicSpace.Dqc W).ι ⊣ QW)
    (g : W ⟶ Y) (f : Y ⟶ X) (K E : (AlgebraicSpace.Dqc X).FullSubcategory)
    (hf : IsIso (qcHomPullbackMap f adjX adjY K E))
    (hg : IsIso (qcHomPullbackMap g adjY adjW ((pullQc f).obj K) ((pullQc f).obj E))) :
    IsIso (qcHomPullbackMap (g ≫ f) adjX adjW K E) := by
  let c := quasicoherentDerivedModulePullbackCompIso g f
  have h₁ : IsIso ((pullQc g).map (qcHomPullbackMap f adjX adjY K E)) := inferInstance
  let e : (pullQc (g ≫ f)).obj K ≅ (pullQc g).obj ((pullQc f).obj K) := c.symm.app K
  have h₂ : IsIso (qcHomMapLeft adjW (c.inv.app K) ((pullQc g).obj ((pullQc f).obj E))) :=
    isIso_qcHomMapLeft adjW e.hom _
  have h₃ : IsIso ((qcHom adjW ((pullQc (g ≫ f)).obj K)).map (c.hom.app E)) :=
    ((qcHom adjW _).mapIso (c.app E)).isIso_hom
  rw [qcHomPullbackMap_comp adjX adjY adjW g f K E]
  exact IsIso.comp_isIso' (c.symm.app _).isIso_hom
    (IsIso.comp_isIso' h₁ (IsIso.comp_isIso' hg (IsIso.comp_isIso' h₂ h₃)))

/-- Let `v : Y ⟶ Z` be a flat morphism of quasi-compact quasi-separated
algebraic spaces and `P ∈ D_qc(Z)` pseudo-coherent and bounded below with `Lv^*P` perfect.  Then
`Lv^*𝐑𝓗om(P, E) ⟶ 𝐑𝓗om(Lv^*P, Lv^*E)` is an isomorphism for every `E ∈ D_qc(Z)`. -/
theorem isIso_qcHomPullbackMap_of_isFlat_of_perf_pull {Y Z : AlgebraicSpaces B S hS} (v : Y ⟶ Z)
    {QZ : D B S hS Z ⥤ (AlgebraicSpace.Dqc Z).FullSubcategory}
    (adjZ : (AlgebraicSpace.Dqc Z).ι ⊣ QZ)
    {QY : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ QY)
    (hvf : IsFlat B S hS v.hom)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hZqs : IsQuasiSeparatedSpace Z) (P : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hP : pseudoCoherentPlus Z P) (hPv : AlgebraicSpace.Perf Y ((pull v).obj P.obj))
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) : IsIso (qcHomPullbackMap v adjZ adjY P E) := by
  obtain ⟨c, hc⟩ :=
    (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1 (pseudoCoherentPlus_iff.1 hP).2
  obtain ⟨V, j, v', hj, hVqc, rfl, hjP⟩ :=
    Perfectness.exists_isQuasiCompactSpace_lift_isPerfect_of_isFlat P.obj P.property
      (pseudoCoherentPlus_iff.1 hP).1 c hc v
      hvf hYqc hPv
  have hVqs : IsQuasiSeparatedSpace V :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS V.2 hZqs
      (isQuasiSeparated_of_isOpenImmersion j hj)
  let adjV := coheratorAdj V hVqc hVqs
  exact isIso_qcHomPullbackMap_comp adjZ adjV adjY v' j P E
    (isIso_qcHomPullbackMap_of_isOpenImmersion j adjZ adjV hj hZqc hZqs hVqc P hP hjP E)
    (isIso_qcHomPullbackMap_of_perf v' adjV adjY _ _ hjP)

/-- **Lemma 5.19** (i): let `v : Y ⟶ Z` be a flat morphism of algebraic spaces with `Y`
quasi-compact and `Z` quasi-compact and quasi-separated, let `C'' ∈ D_qc(Z)` be pseudo-coherent and
bounded below, `D ∈ D_qc(Z)` perfect and `C' ≅ C'' ⊗ D`.  If the image of `v` is contained in the
set of points at which `C''` is perfect, then `Lv^*𝐑𝓗om(C', E) ⟶ 𝐑𝓗om(Lv^*C', Lv^*E)` is an
isomorphism for every `E ∈ D_qc(Z)`.

Source statement: Let `v : Y ⟶ Z` be a flat morphism of quasi-compact, quasi-separated stacks, and
let `C'`, `E` be objects in `D_qc(Z)`. Assume `C' = C'' ⊗ \tilde C`, with `C''` pseudo-coherent and
`\tilde C` compact. Assume further that (i) `Z` satisfies Thomason's condition, and the image of `v`
is contained in the subset `V = ⋃_{n ≫ 0} V_n ⊂ Z` given by Lemma 5.14 applied to the
pseudo-coherent object `C'' ∈ D_qc(Z)`. Then the map `v^* Hom_Z(C', E) ⟶ Hom_Y(v^*C', v^*E)` is an
isomorphism.

By Lemma 5.14 (`Perfectness.isOpen_and_iUnion_torAmplitudeLocus`), which is about bounded
pseudo-coherent objects, `V` is the set of points at which `C''` is perfect. The compact objects of
`D_qc(Z)` are the perfect ones. -/
@[paper Nee23 "5.19" "(i), algebraic spaces"]
theorem isIso_qcHomPullbackMap_of_range_subset_perfectLocus {Y Z : AlgebraicSpaces B S hS}
    (v : Y ⟶ Z) {QZ : D B S hS Z ⥤ (AlgebraicSpace.Dqc Z).FullSubcategory}
    (adjZ : (AlgebraicSpace.Dqc Z).ι ⊣ QZ)
    {QY : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ QY)
    (hvf : IsFlat B S hS v.hom)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hZqs : IsQuasiSeparatedSpace Z)
    {C' C'' D : (AlgebraicSpace.Dqc Z).FullSubcategory} (e : C'.obj ≅ tensorObj C''.obj D.obj)
    (hC : pseudoCoherentPlus Z C'') (hD : AlgebraicSpace.Perf Z D.obj)
    (hv : Set.range (pointsMap B S hS Y.1 v.hom) ⊆ Perfectness.perfectLocus C''.obj)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) : IsIso (qcHomPullbackMap v adjZ adjY C' E) := by
  refine isIso_qcHomPullbackMap_of_isFlat_of_perf_pull v adjZ adjY hvf hYqc hZqc hZqs C'
    (pseudoCoherentPlus_iff.2 ⟨?_, ?_⟩) ?_ E
  · exact (RingedSite.isPseudoCoherentObject (smallEtaleRingedSite B S hS Z.1 Z.2)).prop_of_iso
      e.symm (RelativelyQuasiPerfect.isPseudoCoherent_tensorObj (pseudoCoherentPlus_iff.1 hC).1
        (RingedSite.isPseudoCoherent_of_isPerfect_general _ hD))
  · obtain ⟨n, hn⟩ :=
      (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).1 (pseudoCoherentPlus_iff.1 hC).2
    obtain ⟨c, hc⟩ := exists_isGE_smallEtaleDerivedTensor_of_isPerfect hZqc D.obj hD
    exact DerivedCategoryB.isBoundedBelow_of_iso
      (((tensorBraiding Z).app D.obj).app C''.obj ≪≫ e.symm)
      ((DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 ⟨_, hc _ n hn⟩)
  · obtain ⟨V, j, v', -, -, rfl, hj⟩ :=
      Perfectness.exists_isQuasiCompactSpace_lift_isPerfect_of_range_subset C''.obj v hYqc hv
    exact RingedSite.IsPerfect.of_iso _ (RelativelyQuasiPerfect.perf_tensorObj
      (RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback v' _ hj)
        ((smallEtaleDerivedModulePullbackCompIso B S hS v' j).app C''.obj))
      (isPerfect_smallEtaleDerivedModulePullback (v' ≫ j) _ hD))
        (((smallEtaleDerivedPullbackTensorIso (v' ≫ j)).app (C''.obj, D.obj)).symm ≪≫
          (pull (v' ≫ j)).mapIso e.symm)

end DCAG.Duality
