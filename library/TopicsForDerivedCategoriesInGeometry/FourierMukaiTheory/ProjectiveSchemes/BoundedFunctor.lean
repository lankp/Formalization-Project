/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleVanishingOnClosedSupport
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedFibreOverField
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.KoszulTruncatedOrthogonality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ExtFinitenessLeray
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectHomVanishingWindow
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDegreeZeroDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProperFlatGlobalSectionsBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.PerfectBoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentCompactDualizable
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerived.QcqsPerfectIsCompact
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentPerfectColimit
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectPerfectObjectsCanonical
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CohomologyGapSplitting
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.DiagonalCover
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExtVanishingRegular
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ProjectionDisplay
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProjectiveSpace.TwistDetection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ProjectiveSpace.TwistTower
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.StrongGenerator.CohomologicalWindow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CompactlySupportedCohomology.ProperPushforwardCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtensionZeroCoherent.BoundedCoherentTriangulated
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingComplexFunctor
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RetractOfAPerfectObject
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude
public import Preliminaries.DerivedCategories.CompactObjects.ClassicalGenerator
public import Preliminaries.DerivedCategories.Resolution.ProjectiveDimensionTruncation
public import Preliminaries.DerivedCategories.TricomplexRotation
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsModelComp
public import Preliminaries.Tags.Attribute
public import Preliminaries.Topology.Dimension.CoheightClosedSubset
public import SchemeTheory.CohomologyOfSchemes.AffineCover.Basic
public import SchemeTheory.CohomologyOfSchemes.ExtFromStructureSheaf
public import SchemeTheory.CohomologyOfSchemes.RelativeSerreVanishing.Basic
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeNeighbourhood
public import SchemeTheory.PropertiesOfSchemes.Noetherian

/-!
# Functors with a left adjoint have bounded amplitude

Let `X` be a scheme and `Y` a projective scheme over a field `k`. Let `F` be a functor from a full
subcategory of `D(𝒪_X)` to one of `D^b_coh(Y)` that contains the perfect complexes, compatible with
the shifts, and suppose that `F` has a left adjoint `F^*` which preserves perfect complexes. There
are integers `a ≤ b` such that `F(C)` has cohomology only in degrees `a, …, b` for every
quasi-coherent sheaf `C` in the source of `F`.

Let `q : Y ⟶ ℙⁿ_k` be a closed immersion. For `N = Rq_*F(C)`, the group `Hom(𝒪(-l), N[i])` is
`Hom(F^*(Lq^*𝒪(-l)), C[i])`. For `0 ≤ l ≤ n` it vanishes outside a range of `i` which does not
depend on `C`, because `F^*(Lq^*𝒪(-l))` is perfect. Every `𝒪(-l)` is a direct summand of an
extension of boundedly many shifts of `𝒪, 𝒪(-1), …, 𝒪(-n)`, so the same holds for every `l`, with a
range which does not depend on `l`; and for large `l` these groups detect the cohomology of `N`.

## Main results

* `AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isClosedImmersion`: the statement for a
  closed subscheme of a projective space.
* `AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isAmple`: the statement for a proper
  scheme with an ample invertible module.
* `AlgebraicGeometry.exists_isZero_homology_functor_obj_of_isAmple_of_boundedCoherent`: the case of
  a functor from `D^b_coh(X)` to `D^b_coh(Y)`.

## References

* [Bal09, Lemma 7.2]
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite
open DCAG.AlgebraicGeometry DCAG.Ample
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open DCAG.AlgebraicGeometry.BeilinsonCoherentCharacterization
open DCAG.AlgebraicGeometry.RelativeSerreVanishing
open DCAG.Cohomology.PerfectComplexes (IsPerfect)

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}}

/-- For finitely many perfect complexes `P_0, …, P_n` there are `c ≤ d` with
`Hom(P_a, C[-i]) = 0` for all `i` outside `[c, d]` and all `C` with quasi-coherent cohomology
concentrated in degree zero. -/
theorem exists_forall_subsingleton_hom_shift [CompactSpace X] [QuasiSeparatedSpace X]
    (P : ℕ → DerivedCategory X.Modules) (hP : ∀ a, IsPerfect (X := X.toRingedSpace) (P a)) (n : ℕ) :
    ∃ c d : ℤ, ∀ a ≤ n, ∀ C : DerivedCategory X.Modules,
      (∀ i, ((DerivedCategory.homologyFunctor X.Modules i).obj C).IsQuasicoherent) →
      C.IsGE 0 → C.IsLE 0 → ∀ i : ℤ, i ∉ Set.Icc c d → Subsingleton (P a ⟶ C⟦-i⟧) := by
  choose c d hcd h using fun a ↦
    DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect X (P a) (hP a)
  refine ⟨(Finset.range (n + 1)).inf' ⟨0, by simp⟩ c, (Finset.range (n + 1)).sup' ⟨0, by simp⟩ d,
    fun a ha C hC h₀ h₁ i hi ↦ h a _ (fun j ↦ ?_) fun j hj hj' ↦ ?_⟩
  · exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
      (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso (-i) j (j - i) (by lia)).app C).symm
      (hC _)
  · refine IsZero.of_iso ?_
      (((DerivedCategory.homologyFunctor X.Modules 0).shiftIso (-i) j (j - i) (by lia)).app C)
    have hc := Finset.inf'_le c (Finset.mem_range_succ_iff.2 ha)
    have hd := Finset.le_sup' d (Finset.mem_range_succ_iff.2 ha)
    rcases lt_trichotomy j i with hji | rfl | hji
    · exact C.isZero_of_isGE 0 _ (by lia)
    · exact absurd ⟨hc.trans hj, hj'.trans hd⟩ hi
    · exact C.isZero_of_isLE 0 _ (by lia)

/-- `Hom(T[i], Rq_*M) = 0` if `Hom(Lq^*T, M[-i]) = 0`. -/
theorem subsingleton_shift_hom_derivedPushforward (q : X ⟶ Y) (T : DerivedCategory Y.Modules)
    (M : DerivedCategory X.Modules) (i : ℤ) (h : Subsingleton ((derivedPullback q).obj T ⟶ M⟦-i⟧)) :
    Subsingleton (T⟦i⟧ ⟶ (derivedPushforward q).obj M) := by
  let := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforwardCommShift
    q.toLRSHom.toShHom
  let adj := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction
    q.toLRSHom.toShHom
  let e₁ : ((derivedPullback q).obj T ⟶ M⟦-i⟧) ≃ (T ⟶ (derivedPushforward q).obj (M⟦-i⟧)) :=
      adj.homEquiv _ _
  let e₂ : (derivedPushforward q).obj (M⟦-i⟧) ≅ ((derivedPushforward q).obj M)⟦-i⟧ :=
    ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward
      q.toLRSHom.toShHom).commShiftIso (-i)).app M
  exact (((shiftEquiv' (DerivedCategory Y.Modules) i (-i) (by lia)).toAdjunction.homEquiv T
    ((derivedPushforward q).obj M)).trans (e₁.trans e₂.homToEquiv).symm).subsingleton_congr.2 h

variable (k) in
/-- There is a `t` such that the cohomology of a bounded complex `N` with coherent cohomology on
`ℙⁿ_k` vanishes outside `[-(d + t), n - c]` if `Hom(𝒪(-a)[j], N) = 0` for `a ≤ n` and `j` outside
`[c, d]`: every `𝒪(-l)` is a direct summand of an extension of the `𝒪(-a)[i]` with `a ≤ n` and
`-t ≤ i ≤ n`. -/
theorem exists_forall_isZero_homology_of_subsingleton_twistSingle_hom (n : ℕ) :
    ∃ t : ℕ, ∀ N : DerivedCategory (projectiveSpaceOverRing n (CommRingCat.of k)).Modules,
      DerivedCategoryB.derivedCategoryBBounded
        (fun G : (projectiveSpaceOverRing n (CommRingCat.of k)).Modules ↦ G.IsCoherent) N →
      ∀ c d : ℤ, (∀ a ≤ n, ∀ j : ℤ, j ∉ Set.Icc c d →
        Subsingleton ((twistSingle k n (-(a : ℤ)))⟦j⟧ ⟶ N)) →
      ∀ i : ℤ, i ∉ Set.Icc (-(d + t)) (n - c) →
        IsZero ((DerivedCategory.homologyFunctor _ i).obj N) := by
  let P := projectiveSpaceOverRing n (CommRingCat.of k)
  obtain ⟨t, ht⟩ := exists_forall_coherent_mem_twistTower k n
  refine ⟨t, fun N hN c d hcd i hi ↦ ?_⟩
  have hcoh (l : ℕ) : (twistOver n (Spec (.of k)) (-(l : ℤ))).IsCoherent :=
    have := isFiniteLocallyFree_twistOver k n (-(l : ℤ))
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFiniteLocallyFree _ _
  have hE ⦃Z : DerivedCategory P.Modules⦄ (hZ : twistFamily k n Z) (j : ℤ)
      (hj : j ∉ Set.Icc c d) : IsZero ((preadditiveYoneda.obj N).obj (op (Z⟦j⟧))) := by
    obtain ⟨a, ha, ⟨e⟩⟩ := hZ
    rw [AddCommGrpCat.isZero_iff_subsingleton]
    exact (((shiftFunctor _ j).mapIso e).homFromEquiv).subsingleton_congr.2 (hcd a ha j hj)
  obtain ⟨l₀, hl₀⟩ := exists_isZero_homology_of_subsingleton_hom_twist k n N hN
  refine hl₀ l₀ le_rfl i ?_
  have h :=
    DCAG.TriangulatedGenerators.isZero_obj_op_shift_of_retractClosure_extensionProductIter
    (preadditiveYoneda.obj N) (twistFamily k n) (fun _ hZ ↦ hE hZ) (-(n : ℤ)) t n
    (ht _ (hcoh l₀)) (i := -i) (Y := twistSingle k n (-(l₀ : ℤ)))
    (by simp only [Set.mem_Icc] at hi ⊢; lia)
  rw [AddCommGrpCat.isZero_iff_subsingleton] at h
  exact ((shiftEquiv' (DerivedCategory P.Modules) (-i) i (by lia)).toAdjunction.homEquiv
    (twistSingle k n (-(l₀ : ℤ))) N).subsingleton_congr.1 h

section Functor

variable {𝒜 : ObjectProperty (DerivedCategory X.Modules)} [𝒜.IsStableUnderShift ℤ]
  {ℬ : ObjectProperty (DerivedCategory Y.Modules)} [ℬ.IsStableUnderShift ℤ]
  {F : 𝒜.FullSubcategory ⥤ ℬ.FullSubcategory} [F.CommShift ℤ]
  {F' : ℬ.FullSubcategory ⥤ 𝒜.FullSubcategory} (adj : F' ⊣ F)

include adj

/-- For a functor `F` with a left adjoint `F'` between full subcategories of `D(𝒪_X)` and
`D(𝒪_Y)`, `Hom(A, F(C)[i]) = 0` if `Hom(F'(A), C[i]) = 0`. -/
theorem subsingleton_hom_functor_obj_shift (A : ℬ.FullSubcategory) (C : 𝒜.FullSubcategory) (i : ℤ)
    (h : Subsingleton ((F'.obj A).obj ⟶ C.obj⟦i⟧)) :
    Subsingleton (A.obj ⟶ (F.obj C).obj⟦i⟧) := by
  let eX := (𝒜.ι.commShiftIso i).app C
  let eY := (ℬ.ι.commShiftIso i).app (F.obj C)
  have h₁ : Subsingleton (F'.obj A ⟶ C⟦i⟧) :=
    (𝒜.fullyFaithfulι.homEquiv.trans eX.homToEquiv).subsingleton_congr.2 h
  have h₂ : Subsingleton (A ⟶ F.obj (C⟦i⟧)) := (adj.homEquiv A (C⟦i⟧)).subsingleton_congr.1 h₁
  have h₃ : Subsingleton (A ⟶ (F.obj C)⟦i⟧) :=
    ((F.commShiftIso i).app C).homToEquiv.subsingleton_congr.1 h₂
  exact (ℬ.fullyFaithfulι.homEquiv.trans eY.homToEquiv).subsingleton_congr.1 h₃

variable [CompactSpace X] [QuasiSeparatedSpace X] (g : Y ⟶ Spec (.of k)) [IsProper g]
  (hℬ : ∀ P : DerivedCategory Y.Modules, IsPerfect (X := Y.toRingedSpace) P → ℬ P)
  (hℬ' : ℬ ≤ boundedCoherentDerived Y)
  (hF : ∀ P : ℬ.FullSubcategory, IsPerfect (X := Y.toRingedSpace) P.obj →
    IsPerfect (X := X.toRingedSpace) (F'.obj P).obj)

include hℬ hℬ' hF g

/-- Let `X` be quasi-compact and quasi-separated, `Y` proper over `k` and `q : Y ⟶ ℙⁿ_k` a closed
immersion. Let `F` be a functor from a full subcategory of `D(𝒪_X)` to one of `D^b_coh(Y)` that
contains the perfect complexes, compatible with the shifts, with a left adjoint which preserves
perfect complexes. There are `a ≤ b` such that `F(C)` has cohomology only in degrees `a, …, b` for
every `C` which is a quasi-coherent sheaf in degree zero. -/
theorem exists_isZero_homology_functor_obj_of_isClosedImmersion {n : ℕ}
    (q : Y ⟶ projectiveSpaceOverRing n (CommRingCat.of k)) [IsClosedImmersion q] :
    ∃ a b : ℤ, a ≤ b ∧ ∀ C : 𝒜.FullSubcategory,
      (∀ j, ((DerivedCategory.homologyFunctor X.Modules j).obj C.obj).IsQuasicoherent) →
      C.obj.IsGE 0 → C.obj.IsLE 0 → ∀ i : ℤ, i ∉ Set.Icc a b →
        IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj (F.obj C).obj) := by
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k g
  let P := projectiveSpaceOverRing n (CommRingCat.of k)
  let p : P ⟶ Spec (.of k) := projectiveSpaceOver n (Spec (.of k)) ↘ Spec (.of k)
  have : IsNoetherian P := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k p
  -- The pullbacks of the twists are perfect, and so are their images under the left adjoint.
  have hA (a : ℕ) : IsPerfect (X := Y.toRingedSpace)
      ((derivedPullback q).obj (twistSingle k n (-(a : ℤ)))) :=
    RingedSpace.KFlatDerivedPullback.isPerfect_derivedPullback q.toLRSHom.toShHom _
      (isPerfect_single_of_isFiniteLocallyFree _ (isFiniteLocallyFree_twistOver k n _))
  let A (a : ℕ) : ℬ.FullSubcategory := ⟨_, hℬ _ (hA a)⟩
  obtain ⟨c, d, hcd⟩ := exists_forall_subsingleton_hom_shift
    (fun a ↦ (F'.obj (A a)).obj) (fun a ↦ hF _ (hA a)) n
  obtain ⟨t, ht⟩ := exists_forall_isZero_homology_of_subsingleton_twistSingle_hom k n
  refine ⟨-(d + t), max (-(d + t)) (n - c), le_max_left _ _, fun C hCqc h₀ h₁ i hi ↦ ?_⟩
  have hM := hℬ' _ (F.obj C).property
  have hMqc (j : ℤ) :
      ((DerivedCategory.homologyFunctor Y.Modules j).obj (F.obj C).obj).IsQuasicoherent :=
    have : ((DerivedCategory.homologyFunctor Y.Modules j).obj (F.obj C).obj).IsCoherent := hM.2 j
    SheafOfModules.isQuasicoherent_of_isCoherent _
  -- `Hom(𝒪(-a)[j], Rq_* F(C)) = 0` for `a ≤ n` and `j` outside `[c, d]`.
  refine AffinePushforwardTExactness.isZero_homology_of_isZero_homology_derivedPushforward
    q _ hMqc (ht _ (mem_boundedCoherentDerived_derivedPushforward q _ hM) c d
      (fun a ha j hj ↦ subsingleton_shift_hom_derivedPushforward q (twistSingle k n (-(a : ℤ))) _ j
        (subsingleton_hom_functor_obj_shift adj (A a) C (-j)
          (hcd a ha C.obj hCqc h₀ h₁ j hj))) i ?_)
  simp only [Set.mem_Icc, le_max_iff] at hi ⊢
  lia

/-- **Functors with a left adjoint have bounded amplitude** [Bal09, Lemma 7.2]. Let `X` be a
quasi-compact and quasi-separated scheme and `Y` a proper scheme over a field `k` with an ample
invertible module `L`. Let `F` be a functor from a full subcategory of `D(𝒪_X)` to one of
`D^b_coh(Y)` that contains the perfect complexes, compatible with the shifts, with a left adjoint
which preserves perfect complexes. There are `a ≤ b` such that `F(C)` has cohomology only in degrees
`a, …, b` for every `C` which is a quasi-coherent sheaf in degree zero.

Source statement: "If $F$ has a left adjoint, then there exists $m_1$ and $m_2$ so that $F(E)$ is
concentrated in $[m_1,m_2]$ for any finite rank locally-free sheaf, $E$."  There `F` is a full and
faithful exact functor from `D_perf(X)` to `D_perf(Y)`, whose left adjoint preserves perfect
complexes by definition, and `Y` is quasi-projective; here `Y` is projective, and `F` need not be
full and faithful. -/
@[paper Bal09 "7.2" "projective target"]
theorem exists_isZero_homology_functor_obj_of_isAmple
    (L : Y.Modules) [IsInvertibleModule Y L] (hL : IsAmple Y L) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ C : 𝒜.FullSubcategory,
      (∀ j, ((DerivedCategory.homologyFunctor X.Modules j).obj C.obj).IsQuasicoherent) →
      C.obj.IsGE 0 → C.obj.IsLE 0 → ∀ i : ℤ, i ∉ Set.Icc a b →
        IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj (F.obj C).obj) := by
  obtain ⟨d, -, hd⟩ := exists_isClosedImmersion_projectiveSpaceOver_of_isAmple g L hL
  obtain ⟨n, q, _, -, -⟩ := hd d le_rfl
  exact exists_isZero_homology_functor_obj_of_isClosedImmersion adj g hℬ hℬ' hF q

end Functor

/-- **Functors of bounded coherent derived categories with a left adjoint have bounded amplitude**
[Bal09, Lemma 7.2]. Let `X` be a Noetherian scheme, `Y` a proper scheme over a field `k` with an
ample invertible module `L`, and `F` a functor from `D^b_coh(X)` to `D^b_coh(Y)`, compatible with
the shifts, with a left adjoint `F'` which preserves perfect complexes. There are `a ≤ b` such that
`F(C)` has cohomology only in degrees `a, …, b` for every coherent sheaf `C` in degree zero. For an
equivalence, `F'` is its inverse. -/
theorem exists_isZero_homology_functor_obj_of_isAmple_of_boundedCoherent [IsNoetherian X]
    (g : Y ⟶ Spec (.of k)) [IsProper g] (L : Y.Modules) [IsInvertibleModule Y L] (hL : IsAmple Y L)
    {F : BoundedCoherentDerived X ⥤ BoundedCoherentDerived Y} [F.CommShift ℤ]
    {F' : BoundedCoherentDerived Y ⥤ BoundedCoherentDerived X} (adj : F' ⊣ F)
    (hF : ∀ P : BoundedCoherentDerived Y, IsPerfect (X := Y.toRingedSpace) P.obj →
      IsPerfect (X := X.toRingedSpace) (F'.obj P).obj) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ C : BoundedCoherentDerived X, C.obj.IsGE 0 → C.obj.IsLE 0 →
      ∀ i : ℤ, i ∉ Set.Icc a b →
        IsZero ((DerivedCategory.homologyFunctor Y.Modules i).obj (F.obj C).obj) := by
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k g
  obtain ⟨a, b, hab, h⟩ := exists_isZero_homology_functor_obj_of_isAmple adj g
    (fun P hP ↦ DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect Y P hP)
    le_rfl hF L hL
  refine ⟨a, b, hab, fun C ↦ h C fun j ↦ ?_⟩
  have : ((DerivedCategory.homologyFunctor X.Modules j).obj C.obj).IsCoherent := C.property.2 j
  exact SheafOfModules.isQuasicoherent_of_isCoherent _

end AlgebraicGeometry
