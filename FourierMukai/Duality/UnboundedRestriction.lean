/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Reflexivity.Basic
public import FourierMukai.Duality.ProperRestriction
public import StacksFrontier.CategoryTheory.Triangulated.LocallySmallTransport
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import StacksFrontier.AlgebraicGeometry.Spaces.CompactGeneration.QcqsCompactGeneration
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
public import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.TriangulatedSubcategory
public import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.Summands
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackAlongIso

/-!
# The functor `g^×` and restriction to open subspaces on all of `D_qc`

GL26 `lem:neeman188` (Lemma 2.23), second part, case (1), for an open immersion, in the form needed
for the independence of the compactification ([Nee23, Construction 9.4]): in a cartesian square
`W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian algebraic spaces and `v : Y ⟶ Z` a
quasi-compact open immersion, if `Lv^*Rg_*c` is perfect for every perfect `c` on `X` (for instance
when `g` is an isomorphism over `Y`), the base change map `Lu^*g^×E ⟶ f^×Lv^*E` of Stacks 0E5D is an
isomorphism for **every** `E ∈ D_qc(Z)` (`isIso_upperTimesBaseChange_app_of_isPerfect_pull`).

This is the open-immersion case of [Nee23, Lemma 5.20 (i)].  The steps, on global morphisms, are
those of [Nee23, Lemma 5.19 (i)]:

* `annihilates_of_isPerfect_pull`: let `P ∈ D_qc(Z)` be pseudo-coherent and bounded below with
  `Lv^*P` perfect.  Then every map `α : P ⟶ C` to an object `C` vanishing on `Y` (with no
  boundedness on `C`) is killed by `I ⊗^L P ⟶ P` for a perfect `s : I ⟶ 𝒪_Z` invertible on `Y`.
  Thomason's lift (Stacks 08EK, AxiomMath's
  `exists_isCompactObject_iso_biprod_shift_of_locallySmall`) and a roof give a compact `c'` and
  `c' ⟶ P ⊕ P[1]` invertible on `Y`; after killing `c' ⟶ P ⊕ P[1] ⟶ C` on a neighbourhood
  (`exists_kill_open`), `(α, 0)` factors through the cone `K`, which is pseudo-coherent,
  bounded below and zero on `Y`; its identity is annihilated by Stacks 0A9C
  (`exists_annihilator`).
* `isZero_pull_upperTimes_of_isPerfect_pull`: under the perfectness hypothesis, `g^×Q` vanishes
  on `W` for every `Q ∈ D_qc(Z)` vanishing on `Y`;
* `isPerfect_pull_push_of_isIso`, `isIso_upperTimesBaseChange_app_of_isIso`: the hypothesis holds
  when `f : W ⟶ Y` is an isomorphism, the case used for the independence of the compactification.

The perfectness hypothesis holds when `f : W ⟶ Y` is proper and perfect and `v` is flat ([Nee23,
Corollary 5.18 (i)], in the proper case: `isPerfect_pull_push_of_isPerfect`,
`Duality/PerfectBaseChange.lean`), in particular when `f` is of finite tor-dimension, `Y` being
Noetherian (Stacks 0687, 069C: `isPerfect_of_hasFiniteTorDimension`,
`Duality/FiniteTorDimension.lean`); this gives GL26 Lemma 2.23, second part, case (1)
(`isIso_upperTimesBaseChange_app_of_isFlat_of_hasFiniteTorDimension`,
`Duality/FlatPerfectBaseChange.lean`).

## Main results

* `isPseudoCoherent_isBoundedBelow_of_isCompactObject`: A compact object of `D_qc(Z)`, `Z`
  quasi-compact and quasi-separated, is pseudo-coherent and bounded below.
* `annihilates_of_isPerfect_pull`: Annihilating maps into unbounded objects supported off an open
  ([Nee23, Lemma 5.19 (i)], in global form).
* `isZero_pull_upperTimes_of_isPerfect_pull`: `g^×` of an unbounded object supported off an open
  ([Nee23, Lemma 5.20 (i)], for an open immersion).
* `isIso_upperTimesBaseChange_app_of_isPerfect_pull`: The base change map on all of `D_qc` (GL26
  `lem:neeman188`, second part, case (1), for an open immersion `v` such that `Lv^*Rg_*c` is perfect
  for every compact `c`).
* `isPerfect_pull_push_of_isIso`: The perfectness hypothesis when `g` is an isomorphism over `Y`.
* `isIso_upperTimesBaseChange_app_of_isIso`: `g^×` commutes with restriction to an open over which
  `g` is an isomorphism, on all of `D_qc` (a case of [Nee23, Lemma 5.20 (i)]).

## References

* [Nee23] Lemmas 5.19 and 5.20, Corollary 5.18, Construction 9.4.
* [GL26] Lemma 2.23.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0687, 069C, 08EK, 08G8, 08H6, 08IR,
  09M8, 0A9C, 0E5D.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Annihilator

variable {V Z : AlgebraicSpaces B S hS} (v : V ⟶ Z)
  (hv : IsOpenImmersion B S hS v.hom) (hvqc : IsQuasiCompact B S hS v.hom)
  (hZqc : IsQuasiCompactSpace B S hS Z.1) (hZqs : IsQuasiSeparatedSpace Z)

include hZqc hZqs in
/-- A compact object of `D_qc(Z)`, `Z` quasi-compact and quasi-separated, is pseudo-coherent and
bounded below (Stacks 09M8, 08G8 and AxiomMath's `exists_isGE_isLE_of_isPerfect`). -/
theorem isPseudoCoherent_isBoundedBelow_of_isCompactObject
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2) (hc : IsCompactObject.{u} c) :
    AlgebraicSpace.IsPseudoCoherent Z c.obj ∧ DerivedCategoryB.IsBoundedBelow c.obj := by
  have hperf := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect Z hZqc hZqs c).1 hc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hZqc c.obj hperf
  exact ⟨RingedSite.isPseudoCoherent_of_isPerfect_general _ hperf,
    (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2 ⟨a, ha⟩⟩

/-- For `P ∈ D_qc(Z)` pseudo-coherent and bounded below, so is `P ⊕ P[1]`. -/
private theorem isPseudoCoherent_isBoundedBelow_biprod_shift
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hPpc : AlgebraicSpace.IsPseudoCoherent Z P.obj) (hPb : DerivedCategoryB.IsBoundedBelow P.obj) :
    AlgebraicSpace.IsPseudoCoherent Z (P ⊞ P⟦(1 : ℤ)⟧).obj ∧
      DerivedCategoryB.IsBoundedBelow (P ⊞ P⟦(1 : ℤ)⟧).obj := by
  let eP : ((P⟦(1 : ℤ)⟧).obj : D B S hS Z) ≅ P.obj⟦(1 : ℤ)⟧ :=
    ((ObjectProperty.ι (AlgebraicSpace.Dqc Z)).commShiftIso (1 : ℤ)).app P
  have hP1pc : AlgebraicSpace.IsPseudoCoherent Z (P⟦(1 : ℤ)⟧).obj :=
    (RingedSite.isPseudoCoherentObject (smallEtaleRingedSite B S hS Z.1 Z.2)).prop_of_iso eP.symm
      (RingedSite.isPseudoCoherentObject_shift (smallEtaleRingedSite B S hS Z.1 Z.2) hPpc 1)
  have hP1b : DerivedCategoryB.IsBoundedBelow (P⟦(1 : ℤ)⟧).obj :=
    DerivedCategoryB.isBoundedBelow_of_iso eP.symm (DerivedCategoryB.isBoundedBelow_shift _ hPb)
  have hT := (ObjectProperty.ι (AlgebraicSpace.Dqc Z)).map_distinguished _
    (binaryBiproductTriangle_distinguished P (P⟦(1 : ℤ)⟧))
  exact ⟨(RingedSite.isPseudoCoherent_of_distinguished_general
      (smallEtaleRingedSite B S hS Z.1 Z.2) _ hT).2.1 hPpc hP1pc,
    DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ hT hPb hP1b⟩

/-- The cone of a morphism in `D_qc(Z)` between pseudo-coherent objects that are bounded below is
pseudo-coherent and bounded below. -/
private theorem isPseudoCoherent_isBoundedBelow_cone
    {c E K : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2} {g : c ⟶ E} {a : E ⟶ K}
    {b : K ⟶ c⟦(1 : ℤ)⟧} (hT : Triangle.mk g a b ∈ distTriang _)
    (hc : AlgebraicSpace.IsPseudoCoherent Z c.obj ∧ DerivedCategoryB.IsBoundedBelow c.obj)
    (hE : AlgebraicSpace.IsPseudoCoherent Z E.obj ∧ DerivedCategoryB.IsBoundedBelow E.obj) :
    AlgebraicSpace.IsPseudoCoherent Z K.obj ∧ DerivedCategoryB.IsBoundedBelow K.obj := by
  have hTD := (ObjectProperty.ι (AlgebraicSpace.Dqc Z)).map_distinguished _ hT
  exact ⟨(RingedSite.isPseudoCoherent_of_distinguished_general
      (smallEtaleRingedSite B S hS Z.1 Z.2) _ hTD).1 hc.1 hE.1,
    DerivedCategoryB.isBoundedBelow_mem_obj₂_of_distinguished _ (rot_of_distTriang _ hTD) hE.2
      (DerivedCategoryB.isBoundedBelow_shift _ hc.2)⟩

/-- For `s : I ⟶ 𝒪_Z` such that `I ⊗^L K ⟶ 𝒪_Z ⊗^L K ≅ K` is zero, `I ⊗^L P ⟶ 𝒪_Z ⊗^L P ≅ P` kills
every morphism out of `P` that factors through `K`. -/
private theorem tensor_map_comp_eq_zero_of_factor {I P K C : D B S hS Z} (s : I ⟶ structureObj Z)
    (hz : ((tensor Z).map s).app K ≫ (tensorLeftUnitor Z).hom.app K = 0) (y : P ⟶ K)
    (γ : K ⟶ C) :
    ((tensor Z).map s).app P ≫ (tensorLeftUnitor Z).hom.app P ≫ y ≫ γ = 0 := by
  have n1 : (tensorLeftUnitor Z).hom.app P ≫ y =
      ((tensor Z).obj (structureObj Z)).map y ≫ (tensorLeftUnitor Z).hom.app K :=
    ((tensorLeftUnitor Z).hom.naturality y).symm
  have n2 : ((tensor Z).map s).app P ≫ ((tensor Z).obj (structureObj Z)).map y =
      ((tensor Z).obj I).map y ≫ ((tensor Z).map s).app K :=
    (((tensor Z).map s).naturality y).symm
  have key : ((tensor Z).map s).app P ≫ (tensorLeftUnitor Z).hom.app P ≫ y = 0 := by
    rw [n1, ← Category.assoc, n2, Category.assoc, hz, comp_zero]
  rw [← Category.assoc ((tensorLeftUnitor Z).hom.app P) y γ,
    ← Category.assoc (((tensor Z).map s).app P), key, zero_comp]

include hv hvqc hZqc hZqs in
/-- Let `P ∈ D_qc(Z)` have `Lv^*P` perfect and let `C ∈ D_qc(Z)` vanish on `V`.  For every
`α : P ⟶ C` there is a compact `c` with a morphism `g : c ⟶ P ⊕ P[1]` invertible on `V` and killed
by `(α, 0)`: Thomason's lift of `Lv^*P ⊕ Lv^*P[1]` (Stacks 08EK), then `exists_kill_open`. -/
private theorem exists_isCompactObject_hom_biprod_shift_comp_desc_eq_zero
    (hVqc : IsQuasiCompactSpace B S hS V.1) (hVqs : IsQuasiSeparatedSpace V)
    {P C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2}
    (hPv : AlgebraicSpace.Perf V ((pull v).obj P.obj)) (hCv : IsZero ((pull v).obj C.obj))
    (α : P ⟶ C) :
    ∃ (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
      (g : c ⟶ P ⊞ P⟦(1 : ℤ)⟧), IsCompactObject.{u} c ∧
        IsIso ((quasicoherentDerivedModulePullback v).map g) ∧ g ≫ biprod.desc α 0 = 0 := by
  let L := quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v
  obtain ⟨c', g', hc', hLg'⟩ := exists_isCompactObject_hom_biprod_shift v hv hvqc hZqc hZqs P
    ((AlgebraicGeometry.Space.isCompactObject_iff_isPerfect V hVqc hVqs (L.obj P)).2 hPv)
  obtain ⟨c, s, hc, hs, hk⟩ := exists_kill_open v hv hvqc hZqc hZqs hc'
    (g' ≫ biprod.desc α 0) ((isZero_iff_isZero_obj _).2 hCv)
  refine ⟨c, s ≫ g', hc, ?_, (Category.assoc _ _ _).trans hk⟩
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' hs hLg'

include hv hvqc hZqc hZqs in
/-- **Annihilating maps into unbounded objects supported off an open** ([Nee23, Lemma 5.19 (i)], in
global form): let `v : V ⟶ Z` be a quasi-compact open immersion of a quasi-compact quasi-separated
space, `P ∈ D_qc(Z)` pseudo-coherent and bounded below with `Lv^*P` perfect, and `C ∈ D_qc(Z)`
vanishing on `V`.  Every `α : P ⟶ C` is killed by `I ⊗^L P ⟶ 𝒪_Z ⊗^L P ≅ P` for some perfect
`s : I ⟶ 𝒪_Z` with `Lv^*s` invertible. -/
theorem annihilates_of_isPerfect_pull (hVqc : IsQuasiCompactSpace B S hS V.1)
    (hVqs : IsQuasiSeparatedSpace V)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hPpc : AlgebraicSpace.IsPseudoCoherent Z P.obj) (hPb : DerivedCategoryB.IsBoundedBelow P.obj)
    (hPv : AlgebraicSpace.Perf V ((pull v).obj P.obj))
    (C : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hCv : IsZero ((pull v).obj C.obj)) : Annihilates v P.obj C.obj := by
  refine annihilates_iff.2 fun α ↦ ?_
  have : (quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v).IsTriangulated :=
    (openAdj v hv hvqc).isTriangulated_leftAdjoint
  let L := quasicoherentDerivedModulePullback (B := B) (S := S) (hS := hS) v
  let αq : P ⟶ C := ObjectProperty.homMk α
  obtain ⟨c, g, hc, hLg, hk⟩ := exists_isCompactObject_hom_biprod_shift_comp_desc_eq_zero v hv
    hvqc hZqc hZqs hVqc hVqs hPv hCv αq
  -- `(α, 0)` factors through the cone `K` of `g`: pseudo-coherent, bounded below, zero on `V`
  obtain ⟨K, a, b, hT⟩ := distinguished_cocone_triangle g
  obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₂ _ hT (biprod.desc αq 0) hk
  have hKv : IsZero (L.obj K) :=
    (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ hT)).2 hLg
  obtain ⟨hKpc, hKb⟩ := isPseudoCoherent_isBoundedBelow_cone hT
    (isPseudoCoherent_isBoundedBelow_of_isCompactObject hZqc hZqs c hc)
    (isPseudoCoherent_isBoundedBelow_biprod_shift P hPpc hPb)
  -- annihilate the identity of `K` (Stacks 0A9C)
  let K' : D B S hS Z := K.obj
  obtain ⟨I, s, hIperf, hsv, hz⟩ := exists_annihilator v hv hvqc hZqc hZqs hKpc
    ⟨hKb, K.property⟩ ((isZero_iff_isZero_obj _).1 hKv) (𝟙 K')
  refine ⟨I, s, hIperf, hsv, ?_⟩
  have hαq : αq = (biprod.inl ≫ a) ≫ γ := by
    rw [Category.assoc]
    exact (biprod.inl_desc αq 0).symm.trans (congrArg (biprod.inl ≫ ·) hγ)
  have hα : α = (biprod.inl ≫ a).hom ≫ γ.hom := congrArg (fun f ↦ f.hom) hαq
  rw [hα]
  exact tensor_map_comp_eq_zero_of_factor s
    ((congrArg (((tensor Z).map s).app K.obj ≫ ·) (Category.comp_id _)).symm.trans hz) _ _

end Annihilator

section Locality

variable {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z}

/-- **`g^×` of an unbounded object supported off an open** ([Nee23, Lemma 5.20 (i)], for an open
immersion): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian spaces
and `v : Y ⟶ Z` a quasi-compact open immersion, suppose that `Lv^*Rg_*c` is perfect for every
compact `c ∈ D_qc(X)`.  If `Q ∈ D_qc(Z)` vanishes on `Y`, then `g^×Q` vanishes on `W`. -/
theorem isZero_pull_upperTimes_of_isPerfect_pull (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hgp : IsProper B S hS g.hom) (hXN : IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    (hperf : ∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} c →
      AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj))
    (Q : Space.QuasicoherentDerivedCategory.{u, u} B S hS Z.1 Z.2)
    (hQv : IsZero ((pull v).obj Q.obj)) :
    IsZero ((quasicoherentDerivedModulePullback u).obj ((upperTimesQ g hg).obj Q)) := by
  refine isZero_pull_of_forall_exists_comp_eq_zero u
    (isOpenImmersion_of_isPullback _ _ _ sq.flip hv) (isQuasiCompact_hom_of_isPullback sq.flip hvqc)
    hg.srcQc hg.srcQs _ fun c hc β ↦ ?_
  refine exists_comp_eq_zero_upperTimes_of_annihilator sq hg Q c ?_ β
  have hcperf := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  obtain ⟨a, -, ha, -⟩ := exists_isGE_isLE_of_isPerfect hg.srcQc c.obj hcperf
  have hb : DerivedCategoryB.IsBoundedBelow ((pushQc g hg.qc hg.qs).obj c).obj :=
    (DerivedCategoryB.isBoundedBelow_iff_exists_isGE _).2
      ⟨a, isGE_derivedModulePushforward_obj_of_isGE B S hS g c.obj a ha⟩
  exact annihilates_of_isPerfect_pull v hv hvqc hZN.1 hg.tgtQs hYqc hYqs _
    (isPseudoCoherent_pushQc_of_isCompactObject hg hgp hXN hZN c hc) hb (hperf c hc) Q hQv

/-- **The base change map on all of `D_qc`** (GL26 `lem:neeman188`, second part, case (1), for an
open immersion `v` under the perfectness hypothesis below; [Nee23, Lemma 5.20 (i)]): in a cartesian
square `W = X ×_Z Y` with `g : X ⟶ Z` proper between Noetherian spaces and `v : Y ⟶ Z` a
quasi-compact open immersion, if `Lv^*Rg_*c` is perfect for every compact `c ∈ D_qc(X)`, then
`Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every `E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_isPerfect_pull (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : IsFlat B S hS v.hom)
    (hperf : ∀ c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactObject.{u} c →
      AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj))
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isZero sq hg hv hvqc hYqc hYqs hvf E fun C hCv _ ↦
    isZero_pull_upperTimes_of_isPerfect_pull sq hg hgp hXN hZN hv hvqc hYqc hYqs hperf C hCv

/-- **The perfectness hypothesis when `g` is an isomorphism over `Y`**: in a cartesian square
`W = X ×_Z Y` with `v` flat and `f : W ⟶ Y` an isomorphism, `Lv^*Rg_*c ≅ Rf_*Lu^*c`
(Tor-independent base change, Stacks 08IR, AxiomMath's
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`) is perfect for every compact `c`:
`Lu^*` preserves perfect objects (Stacks 08H6) and `Rf_*` is `L(f⁻¹)^*`. -/
theorem isPerfect_pull_push_of_isIso (sq : IsPullback u f g v) (hg : IsQcqsHom g)
    (hvf : IsFlat B S hS v.hom) (hf : IsIso f)
    (c : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hc : IsCompactObject.{u} c) :
    AlgebraicSpace.Perf Y ((pull v).obj ((pushQc g hg.qc hg.qs).obj c).obj) := by
  have hcperf := (AlgebraicGeometry.Space.isCompactObject_iff_isPerfect X hg.srcQc hg.srcQs c).1 hc
  have hbc := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS g v f u sq hg.qc hg.qs
    (torIndependent_of_isFlat g hvf) c.obj c.property
  let e := asIso f
  have h1 := isPerfect_smallEtaleDerivedModulePullback u c.obj hcperf
  have iso : push f ≅ smallEtaleDerivedModulePullback B S hS e.inv :=
    (pullPushAdj f).rightAdjointUniq
      (smallEtaleDerivedModulePullbackEquivalence B S hS e).toAdjunction
  have h2 := RingedSite.IsPerfect.of_iso _ (isPerfect_smallEtaleDerivedModulePullback e.inv _ h1)
    (iso.app ((pull u).obj c.obj)).symm
  exact RingedSite.IsPerfect.of_iso _ h2
    (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS g v f u sq.w c.obj)).symm

/-- **`g^×` commutes with restriction to an open over which `g` is an isomorphism, on all of
`D_qc`** (the case of [Nee23, Lemma 5.20 (i)], used for the independence of the compactification,
[Nee23, Construction 9.4]): in a cartesian square `W = X ×_Z Y` with `g : X ⟶ Z` proper between
Noetherian spaces, `v : Y ⟶ Z` a quasi-compact open immersion and `f : W ⟶ Y` an isomorphism,
`Lu^*g^×E ⟶ f^×Lv^*E` (Stacks 0E5D) is an isomorphism for every `E ∈ D_qc(Z)`. -/
theorem isIso_upperTimesBaseChange_app_of_isIso (sq : IsPullback u f g v)
    (hg : IsQcqsHom g) (hgp : IsProper B S hS g.hom) (hXN :
      IsNoetherian B S hS B.contains_terminal X.1)
    (hZN : IsNoetherian B S hS B.contains_terminal Z.1) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y) (hvf : IsFlat B S hS v.hom) (hf : IsIso f)
    (E : (AlgebraicSpace.Dqc Z).FullSubcategory) :
    IsIso ((upperTimesBaseChange sq hg hYqc hYqs hvf).app E) :=
  isIso_upperTimesBaseChange_app_of_isPerfect_pull sq hg hgp hXN hZN hv hvqc hYqc hYqs hvf
    (isPerfect_pull_push_of_isIso sq hg hvf hf) E

end Locality

end FourierMukai.Duality

#print axioms FourierMukai.Duality.annihilates_of_isPerfect_pull
#print axioms FourierMukai.Duality.isZero_pull_upperTimes_of_isPerfect_pull
#print axioms FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isPerfect_pull
#print axioms FourierMukai.Duality.isPerfect_pull_push_of_isIso
#print axioms FourierMukai.Duality.isIso_upperTimesBaseChange_app_of_isIso
