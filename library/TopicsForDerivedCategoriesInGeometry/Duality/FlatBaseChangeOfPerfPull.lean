/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.Duality.Characterizations
public import TopicsForDerivedCategoriesInGeometry.Duality.InternalHomFlatPullback
public import TopicsForDerivedCategoriesInGeometry.Duality.PushInternalHom

/-!
# Flat base change for the right adjoint of the derived pushforward, for unbounded objects

Let `W = X ×_Z Y` be a cartesian square of quasi-compact quasi-separated algebraic spaces with
`v : Y ⟶ Z` flat.  If `Rg_*C` is pseudo-coherent and `Lv^*Rg_*C` is perfect for every compact
`C ∈ D_qc(X)`, then the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is an isomorphism for every
`E ∈ D_qc(Z)`.

## Main results

* `isIso_pull_smallEtalePushforwardTrace_comp`: the composite
  `Lv^*Rg_*𝐑𝓗om(C, g^×E) ⟶ Lv^*𝐑𝓗om(Rg_*C, E) ⟶ 𝐑𝓗om(Lv^*Rg_*C, Lv^*E)` is an isomorphism.
* `isIso_upperTimesBaseChange_app_of_perf_pull_push`: the base change map is an isomorphism; the
  form of [Nee23, Lemma 5.20 (i)] in which `Rg_*C` is pseudo-coherent and `Lv^*Rg_*C` perfect for
  compact `C`.

## References

* [Nee23], Lemma 5.20.
* [Stacks Project, Tag 0E5D](https://stacks.math.columbia.edu/tag/0E5D),
  [Tag 0E57](https://stacks.math.columbia.edu/tag/0E57).

## Tags

Grothendieck duality, base change, flat morphism, internal hom, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- If `q ≫ c = a ≫ t` and `b ≫ d = c ≫ r` with `a`, `q`, `b` and `d` invertible, then `t ≫ r` is
invertible. -/
private theorem isIso_of_comm {C : Type*} [Category* C] {A A' B' D E' F' : C} {a : A ⟶ B'}
    {t : B' ⟶ D} {r : D ⟶ F'} {q : A ⟶ A'} {c : A' ⟶ D} {b : A' ⟶ E'} {d : E' ⟶ F'}
    (h₁ : q ≫ c = a ≫ t) (h₂ : b ≫ d = c ≫ r) (ha : IsIso a) (hq : IsIso q) (hb : IsIso b)
    (hd : IsIso d) : IsIso (t ≫ r) := by
  have h : a ≫ t ≫ r = q ≫ b ≫ d := by rw [h₂, ← Category.assoc, ← h₁, Category.assoc]
  exact IsIso.of_isIso_fac_left h

/-- **The trace map after pullback** ([Nee23, Lemma 5.20], the maps (2) and (3) of the diagram): if
`C` and `Lv^*Rg_*C` are perfect and `Lv^*𝐑𝓗om(Rg_*C, E) ⟶ 𝐑𝓗om(Lv^*Rg_*C, Lv^*E)` is an isomorphism
in `D_qc(Y)`, then
`Lv^*Rg_*𝐑𝓗om(C, g^×E) ⟶ Lv^*𝐑𝓗om(Rg_*C, E) ⟶ 𝐑𝓗om(Lv^*Rg_*C, Lv^*E)` is an isomorphism. -/
theorem isIso_pull_smallEtalePushforwardTrace_comp (hg : IsQcqsHom g)
    {QZ : D B S hS Z ⥤ (AlgebraicSpace.Dqc Z).FullSubcategory}
    (adjZ : (AlgebraicSpace.Dqc Z).ι ⊣ QZ)
    {QY : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ QY)
    (C : (AlgebraicSpace.Dqc X).FullSubcategory) (E : (AlgebraicSpace.Dqc Z).FullSubcategory)
    (hC : AlgebraicSpace.Perf X C.obj)
    (hvC : AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj C).obj))
    (h : IsIso (qcHomPullbackMap v adjZ adjY ((pushQc g hg.qc hg.qs).obj C) E)) :
    IsIso ((pull v).map (smallEtalePushforwardTrace B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs
      C E) ≫
      smallEtaleDerivedPullbackSheafHomMap v ((derivedModulePushforward B S hS g).obj C.obj)
        E.obj) := by
  let P := (pushQc g hg.qc hg.qs).obj C
  let T := smallEtalePushforwardTrace B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs C E
  let H := (push g).obj (sheafHomObj C.obj
    ((quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs).obj E).obj)
  have hH : AlgebraicSpace.Dqc Z H :=
    ((pushQc g hg.qc hg.qs).obj ⟨_, sheafHomObj_mem_Dqc_of_perfect hC
    ((quasicoherentDerivedRightAdjoint B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs).obj
      E).property⟩).property
  have h₁ : IsIso (QZ.map T) :=
    isIso_coherator_map_smallEtalePushforwardTrace B.contains_terminal g hg.srcQc hg.srcQs hg.tgtQs
      adjZ C E
  have h₂ : IsIso (adjZ.counit.app H) := isIso_counit_app_of_mem adjZ hH
  have h₃ : IsIso (adjY.counit.app (sheafHomObj ((pull v).obj P.obj) ((pull v).obj E.obj))) :=
    isIso_counit_app_of_mem adjY (sheafHomObj_mem_Dqc_of_perfect hvC ((pullQc v).obj E).property)
  have hN : (AlgebraicSpace.Dqc Z).ι.map (QZ.map T) ≫ adjZ.counit.app (sheafHomObj P.obj E.obj) =
      adjZ.counit.app H ≫ T := adjZ.counit.naturality T
  have h₄ : (pull v).map ((AlgebraicSpace.Dqc Z).ι.map (QZ.map T)) ≫
      (pull v).map (adjZ.counit.app (sheafHomObj P.obj E.obj)) =
      (pull v).map (adjZ.counit.app H) ≫ (pull v).map T :=
    ((pull v).map_comp _ _).symm.trans ((congrArg (pull v).map hN).trans ((pull v).map_comp _ _))
  have h₅ : IsIso ((pull v).map ((AlgebraicSpace.Dqc Z).ι.map (QZ.map T))) := inferInstance
  have h₆ : IsIso ((AlgebraicSpace.Dqc Y).ι.map (qcHomPullbackMap v adjZ adjY P E)) :=
    ((AlgebraicSpace.Dqc Y).ι.mapIso (@asIso _ _ _ _ _ h)).isIso_hom
  have h₇ : IsIso ((pull v).map (adjZ.counit.app H)) := inferInstance
  exact isIso_of_comm h₄ (qcHomPullbackMap_comp_counit v adjZ adjY P E) h₇ h₅ h₆ h₃

/-- **Flat base change for `g^×`**, the form of [Nee23, Lemma 5.20 (i)] in which `Rg_*C` is
pseudo-coherent and `Lv^*Rg_*C` perfect for compact `C`: let `W = X ×_Z Y` be a cartesian square
of quasi-compact quasi-separated algebraic spaces with `v : Y ⟶ Z` flat.  Suppose that `Rg_*C` is
pseudo-coherent and `Lv^*Rg_*C` is perfect for every compact `C ∈ D_qc(X)`.  Then the base change
map `Lu^*g^×E ⟶ f^×Lv^*E` ([Stacks, Tag 0E5D]) is an isomorphism for every `E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_perf_pull_push (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hZqc : IsQuasiCompactSpace B S hS Z.1)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hvf : IsFlat B S hS v.hom)
    (hpc : ∀ C : (AlgebraicSpace.Dqc X).FullSubcategory, IsCompactObject.{u} C →
      AlgebraicSpace.IsPseudoCoherent Z ((pushQc g hg.qc hg.qs).obj C).obj)
    (hperf : ∀ C : (AlgebraicSpace.Dqc X).FullSubcategory, IsCompactObject.{u} C →
      AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj C).obj))
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  have hTor := torIndependent_of_isFlat g hvf
  obtain ⟨M, hMc, hMgen⟩ :=
    exists_isCompactObject_isWeakTriangulatedGenerator_of_qcqs B S hS B.contains_terminal X hg.srcQc
      hg.srcQs
  have hM := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs M).1 hMc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hg.srcQc M.obj hM
  have hP : pseudoCoherentPlus Z ((pushQc g hg.qc hg.qs).obj M) :=
    pseudoCoherentPlus_iff.2 ⟨hpc M hMc, (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
      ⟨a, isGE_derivedModulePushforward_obj_of_isGE B S hS g M.obj a ha⟩⟩
  have huM := isPerfect_smallEtaleDerivedModulePullback u M.obj hM
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
    hTor M.obj M.property
  refine isIso_of_isIso_push_sheafHom_pull_map sq hg hYqc hYqs _ hMgen (by
    rintro C ⟨_⟩; exact hM) _ fun C hC ↦ ?_
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hC
  rw [upperTimesBaseChange_eq]
  exact isIso_push_sheafHom_map_upperTimesBaseChangeMap sq hg.srcQc hg.srcQs hg.tgtQs hYqc hYqs
    hTor M hM E
    (isIso_pull_smallEtalePushforwardTrace_comp hg (coheratorAdj Z hZqc hg.tgtQs)
      (coheratorAdj Y hYqc hYqs) M E hM (hperf M hMc)
      (isIso_qcHomPullbackMap_of_isFlat_of_perf_pull v _ _ hvf hYqc hZqc hg.tgtQs _ hP
        (hperf M hMc) E))
    (isIso_smallEtalePushforwardTrace_of_isPerfect B.contains_terminal f hf.srcQc hf.srcQs hYqs _ _
      hYqc huM
      (RingedSite.IsPerfect.of_iso _ (hperf M hMc) (@asIso _ _ _ _ _ hbc)))
    (isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect u _ hM _)

end DCAG.Duality
