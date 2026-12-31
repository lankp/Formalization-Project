/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFiniteProduct
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IntegralNoetherian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ClosedImmersionPushforward
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.IntegralDevissage
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Basic
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.ClosedPoint
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Finiteness
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.GenericPushforward
import Preliminaries.Categories.Abelian.SerreClass.WeakSerreClassInf
import Preliminaries.DerivedCategories.DerivedCategory.KGroup
import Preliminaries.DerivedCategories.FinitelyBuilt
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibrePoints
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.GenericDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift
import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedCoherent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
import TriangulatedCategories.KGroup
import TriangulatedCategories.Subcategory
import TriangulatedCategories.TStructure.CohomologyDevissage
import TriangulatedCategories.VerdierLocalization.DenseSubcategory
import TriangulatedCategories.VerdierLocalization.RetractClosure

/-!
# Triangulated subcategories which contain a derived direct image

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `Z` a closed subset of `|X|`
in the image of `|Y|`.  A triangulated subcategory of `D^b_{coh,Z}(X)` which contains `Rf_* A` for
every `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)` is dense, and it is everything if the fibres of `f` over the
points of `Z` have index `1`.  If the functor `Φ^Z_f` on the quotient by the kernel of `Rf_*` is
full, this describes its essential image.

## Main results

* `DCAG.DirectImageLocalization.isRetractDense_of_forall_supportedPush`: density.
* `DCAG.DirectImageLocalization.eq_top_of_forall_hasFibreIndexOne`: equality for fibres of
  index `1`.
* `isTriangulated_essImage_quotientPush_and_hasRetractDenseImage`,
  `isEquivalence_quotientPush_of_forall_hasFibreIndexOne` and
  `isEquivalence_quotientPush_of_section`, in the same namespace: the image of `Φ^Z_f`.

## References

* [Lan26m] P. Lank, Theorem 3.11 and Corollary 3.12.
* [Tho97] R. W. Thomason, Theorem 2.1.
* [Stacks] The Stacks Project, Tags 07UR, 0FCS.

## Tags

dense triangulated subcategory, derived direct image, dévissage, Euler characteristic
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

namespace DCAG.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W X Y : AlgebraicSpaces B S hS}

/-! ### The reduction to an integral closed subspace -/

/-- A complex bounded in the sense of `D^b_{coh,Z}(X)` is bounded for the canonical t-structure. -/
private theorem bounded_of_dbCohSupported {Z : Set (Pts X)} {E : D B S hS X}
    (hE : DbCohSupported X Z E) : DerivedCategory.TStructure.t.bounded E := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hE.1.1.1
  exact ⟨⟨a, (DerivedCategory.isGE_iff E a).2 ha⟩, b, (DerivedCategory.isLE_iff E b).2 hb⟩

/-- **Direct images generate structure sheaves up to cones** ([Lan26m, Theorem 3.11], the step of
the proof which both parts share).  Let `f : Y ⟶ X` be a proper
morphism to a Noetherian algebraic space, `Z` a closed subset of `|X|` in the image of `|Y|`, and
`P` a triangulated subcategory of `D(X)` which does not contain `D^b_{coh,Z}(X)`.  Then there are an
integral closed subspace `i : W ⟶ X` with `|W| ⊆ Z` and `i_*𝒪_W` not in `P`, and a point `x` of `Z`,
the image of its generic point, such that for every monomorphism `r : Spec κ ⟶ X` representing `x`
the fibre `Y ×_X Spec κ` is proper and nonempty and every coherent module `F` on it gives a coherent
module `G` on `Y`, supported over `W`, whose cohomology sheaves `H^q(Rf_* G)` differ from
`i_*(𝒪_W^{n_q})` by cones in `P`, for `n_q = dim H^q(F)`. -/
private theorem exists_integral_forall_trW (hX : IsNoetherianSpace X) {f : Y ⟶ X}
    (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z) (hZf : Z ⊆ Set.range (ptsMap f))
    (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (h : ¬ DbCohSupported X Z ≤ P) :
    ∃ (W : AlgebraicSpaces B S hS) (i : W ⟶ X), ¬ P (freePush i 1) ∧
      (∀ n, DbCohSupported X Z (freePush i n)) ∧ ∃ x ∈ Z, ∀ r : Representative X, r.Represents x →
      Mono r.hom.hom →
      IsProperHom (pullback.snd f r.hom) ∧ Nonempty (Pts (pullback f r.hom)) ∧
      ∀ F, IsCoherent B S hS (pullback f r.hom).1 (pullback f r.hom).2 F →
        ∃ G : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory,
          (∀ q : ℕ, ∃ (K : D B S hS X) (a : K ⟶ (DerivedCategory.singleFunctor _ 0).obj
              ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj ((push f).obj G.obj)))
            (b : K ⟶ freePush i (Module.finrank r.carrier
              (fieldCohomology (pullback.snd f r.hom) F q))),
            DbCohSupported X Z K ∧ P.trW a ∧ P.trW b) ∧
          ∀ q : ℤ, q < 0 →
            IsZero ((DerivedCategory.homologyFunctor _ q).obj ((push f).obj G.obj)) := by
  obtain ⟨W, i, hi, hW, hWZ, hO, hT⟩ :=
    exists_isIntegralSpace_not_structureSheafPushforward P hX hZ h
  have hW' : IsNoetherianSpace W := BaseChange.isNoetherianSpace_of_isProperHom i hX
    (isProper_of_isClosedImmersion B S hS W.2 X.2 i.hom hi)
  obtain ⟨η, hη, -⟩ := existsUnique_isGenericPoint hW' hW
  have hηZ : ptsMap i η ∈ Z := hWZ ⟨η, rfl⟩
  have : Fact _ := ⟨hW'.2.2⟩
  refine ⟨W, i, fun h₁ ↦ hO (P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso
      ((modulePushforward B S hS i).mapIso (biproductUniqueIso _))) h₁),
    fun n ↦ dbCohSupported_singleAt hX 0 ((Duality.coh_iff_isCoherent X _).2
      (isCoherent_modulePushforward_of_isClosedImmersion B S hS hX.2.2 i hi _
        (isCoherent_biproductConst B S hS W.1 W.2 _
          (isCoherent_structureSheaf B S hS W.1 W.2) n)))
      (supportOfSheaf_modulePushforward_subset_of_isClosed B S hS i _ Z hZ
        fun x _ ↦ hWZ (Set.mem_range_self x)), ptsMap i η, hηZ,
    fun r hr hm ↦ ⟨?_, (nonempty_pts_pullback_iff_mem_range f hr).2 (hZf hηZ), fun F hF ↦ ?_⟩⟩
  · exact (isProper_isStableUnderBaseChange B S hS).of_isPullback
      (IsPullback.of_hasPullback f r.hom) hf
  · obtain ⟨G, hG, hGs, h, hneg⟩ := exists_isCoherent_forall_trW hX hf hi hW P hT hη hr hF
    refine ⟨⟨(DerivedCategory.singleFunctor _ 0).obj G, dbCohSupported_singleAt
      (BaseChange.isNoetherianSpace_of_isProperHom f hX hf) 0
      ((Duality.coh_iff_isCoherent Y _).2 hG) (hGs.trans (Set.preimage_mono hWZ))⟩,
      fun q ↦ ?_, hneg⟩
    obtain ⟨K, a, b, hK, ha, hb⟩ := h q
    exact ⟨K, a, b, ⟨hK.1, hK.2.trans hWZ⟩, ha, hb⟩

/-! ### Density -/

/-- Let `f : Y ⟶ X` be a proper morphism to a Noetherian algebraic space and `Z` a closed subset of
`|X|` in the image of `|Y|`.  A thick subcategory of `D(X)` which contains `Rf_* A` for every `A` in
`D^b_{coh,|f|⁻¹(Z)}(Y)` contains `D^b_{coh,Z}(X)`. -/
theorem dbCohSupported_le_of_forall_push (hX : IsNoetherianSpace X) {f : Y ⟶ X}
    (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z) (hZf : Z ⊆ Set.range (ptsMap f))
    (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hP : DbCohSupported Y (ptsMap f ⁻¹' Z) ≤ P.inverseImage (push f)) :
    DbCohSupported X Z ≤ P := by
  by_contra h
  obtain ⟨W, i, hO, -, x, -, hx⟩ := exists_integral_forall_trW hX hf hZ hZf P h
  obtain ⟨r, hr, hm, -⟩ := (isDecentSpace_of_isNoetherianSpace hX) x
  obtain ⟨hp, hne, hG⟩ := hx r hr hm
  obtain ⟨F, hF, h₀, hq⟩ := exists_isCoherent_finrank_fieldCohomology hp
  obtain ⟨G, hG, hneg⟩ := hG F hF
  have h₁ (q : ℤ) (hq0 : q ≠ 0) : P ((DerivedCategory.singleFunctor _ 0).obj
      ((DerivedCategory.homologyFunctor _ q).obj ((push f).obj G.obj))) := by
    obtain hq' | hq' := lt_or_ge q 0
    · exact P.prop_of_isZero ((DerivedCategory.singleFunctor _ 0).map_isZero (hneg q hq'))
    · lift q to ℕ using hq'
      obtain ⟨K, a, b, -, ha, hb⟩ := hG q
      refine (P.prop_iff_of_trW ha).1 ((P.prop_iff_of_trW hb).2 ?_)
      rw [hq q (by simpa using hq0)]
      exact P.prop_of_isZero (isZero_freePush_zero i)
  have h₂ := DerivedCategory.TStructure.t.prop_cohomology_of_bounded_of_forall_ne P
    (bounded_of_dbCohSupported (dbCohSupported_push f hX hf hZ _ G.property)) (hP _ G.property)
    (n := 0) fun q hq0 ↦ P.prop_of_iso
      ((DerivedCategory.cohomologyIsoSingleHomology _ q).app _).symm (h₁ q hq0)
  obtain ⟨K, a, b, -, ha, hb⟩ := hG 0
  have h₃ := (P.prop_iff_of_trW hb).1 ((P.prop_iff_of_trW ha).2
    (P.prop_of_iso ((DerivedCategory.cohomologyIsoSingleHomology _ 0).app _) h₂))
  exact hO (P.prop_of_retract (nonempty_retract_freePush i h₀).some h₃)

/-! ### The index -/

/-- The coherent modules on `X` supported in `Z`. -/
private def coherentSupported (X : AlgebraicSpaces B S hS) (Z : Set (Pts X)) :
    ObjectProperty (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  isCoherent.{u, u} B S hS X.1 X.2 ⊓ supportedModules B S hS X Z

/-- The coherent modules on `X` supported in `Z` form a weak Serre subcategory. -/
private theorem isWeakSerreClass_coherentSupported (X : AlgebraicSpaces B S hS)
    (Z : Set (Pts X)) : (coherentSupported X Z).IsWeakSerreClass := by
  have := isCoherent_isWeakSerreClass B S hS X.1 X.2
  have := supportedModules_isSerreClass B S hS X Z
  exact ObjectProperty.isWeakSerreClass_inf (isCoherent.{u, u} B S hS X.1 X.2)
    (supportedModules B S hS X Z)

/-- On a Noetherian algebraic space `D^b_{coh,Z}(X)` consists of the bounded complexes whose
cohomology sheaves are coherent and supported in `Z`. -/
private theorem dbCohSupported_eq (hX : IsNoetherianSpace X) (Z : Set (Pts X)) :
    DbCohSupported X Z = (DerivedCategory.TStructure.t).bounded ⊓ fun E ↦ ∀ n : ℤ,
      coherentSupported X Z
        ((DerivedCategory.homologyFunctor _ n).obj E) := by
  ext E
  refine ⟨fun h ↦ ⟨bounded_of_dbCohSupported h, fun n ↦
    ⟨((BaseChange.dbCoh_iff_of_isNoetherian hX E).1 h.1).2 n, Set.iUnion_subset_iff.1 h.2 n⟩⟩,
    fun ⟨⟨⟨a, ha⟩, b, hb⟩, h⟩ ↦ ⟨(BaseChange.dbCoh_iff_of_isNoetherian hX E).2
      ⟨⟨⟨a, (DerivedCategory.isGE_iff E a).1 ha⟩, b, (DerivedCategory.isLE_iff E b).1 hb⟩,
        fun n ↦ (h n).1⟩, Set.iUnion_subset_iff.2 fun n ↦ (h n).2⟩⟩

/-- The class of an object `E` of `D^b_{coh,Z}(X)` with cohomology in the degrees `0 ≤ q < N` is the
alternating sum of the classes of its cohomology sheaves ([Stacks, Tag 0FCS], AxiomMath's
`DerivedCategory.exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass`). -/
private theorem cls_eq_sum_range (hX : IsNoetherianSpace X) {Z : Set (Pts X)}
    (E : (DbCohSupported X Z).FullSubcategory) {N : ℕ}
    (h : ∀ q : ℤ, (∀ m < N, q ≠ (m : ℕ)) → IsZero ((DerivedCategory.homologyFunctor _ q).obj E.obj))
    (C : ℕ → (DbCohSupported X Z).FullSubcategory)
    (hC : ∀ q : ℕ, Nonempty ((C q).obj ≅ (DerivedCategory.singleFunctor _ 0).obj
      ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj E.obj))) :
    K0.cls E = ∑ q ∈ Finset.range N, (-1 : ℤ) ^ q • K0.cls (C q) := by
  have := isWeakSerreClass_coherentSupported X Z
  obtain ⟨e, -, he, hs⟩ :=
    DerivedCategory.exists_addEquiv_K0_symm_eq_finsum_of_isWeakSerreClass _ (dbCohSupported_eq hX Z)
  refine (e.symm_apply_eq.1 (hs E)).trans ?_
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range N).map Nat.castEmbedding) _ ?_, map_sum,
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact (map_zsmul e _ _).trans (congrArg₂ (· • ·) (Int.coe_negOnePow_natCast q)
      (he ⟨_, ((dbCohSupported_eq hX Z).le _ E.property).2 q⟩ (C q) (hC q).some))
  · intro q hq
    by_contra hqN
    refine hq ((congrArg _ (KZero.mk_eq_zero_of_isZero ?_)).trans (smul_zero _))
    exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (h q fun m hm hqm ↦ hqN (by simpa using ⟨m, hm, hqm.symm⟩))

/-- An object of `D^b_{coh,Z}(X)` has only finitely many nonzero cohomology sheaves. -/
private theorem exists_forall_isZero_homology {Z : Set (Pts X)} {E : D B S hS X}
    (hE : DbCohSupported X Z E) : ∃ N : ℕ, ∀ q : ℤ, N ≤ q →
      IsZero ((DerivedCategory.homologyFunctor _ q).obj E) := by
  obtain ⟨-, b, hb⟩ := bounded_of_dbCohSupported hE
  have := hb
  exact ⟨(b + 1).toNat, fun q hq ↦ DerivedCategory.isZero_of_isLE E b q (by lia)⟩

/-- **Classes modulo a subcategory, in one degree** ([Lan26m, Theorem 3.11 (2)], in the proof).  Let
`H` be a subgroup of
`K₀(D^b_{coh,Z}(X))` which contains the classes of the objects of a subcategory `P`.  If `C` and
`i_*(𝒪_W^n)` differ by cones in `P`, then `[C] - n [i_*𝒪_W]` lies in `H`. -/
private theorem cls_sub_nsmul_cls_mem {Z : Set (Pts X)}
    {P : ObjectProperty (DbCohSupported X Z).FullSubcategory}
    {H : AddSubgroup (K0 (DbCohSupported X Z).FullSubcategory)} (hH : ∀ E, P E → K0.cls E ∈ H)
    {i : W ⟶ X} (hi : ∀ n, DbCohSupported X Z (freePush i n))
    {C : (DbCohSupported X Z).FullSubcategory} {n : ℕ} {K : D B S hS X} {a : K ⟶ C.obj}
    {b : K ⟶ freePush i n} (hK : DbCohSupported X Z K)
    (ha : (P.map (ObjectProperty.ι _)).trW a) (hb : (P.map (ObjectProperty.ι _)).trW b) :
    K0.cls C - n • K0.cls (⟨freePush i 1, hi 1⟩ : (DbCohSupported X Z).FullSubcategory) ∈ H := by
  have h₃ := K0.cls_sub_cls_mem_of_trW _ hH (X := ⟨K, hK⟩) (Y := C) ha
  have h₄ := K0.cls_sub_cls_mem_of_trW _ hH (X := ⟨K, hK⟩) (Y := ⟨freePush i n, hi n⟩) hb
  have h₅ := K0.cls_eq_nsmul_of_iso_biproduct (DbCohSupported X Z) (X := ⟨freePush i 1, hi 1⟩)
    (Y := ⟨freePush i n, hi n⟩) (nonempty_freePush_iso_biproduct i n).some
  rw [← h₅]
  simpa using H.sub_mem h₃ h₄

/-- The Euler characteristic of a quasi-coherent module on a proper algebraic space over a field is
the sum of the terms in the degrees `q < N`, for every large `N`. -/
private theorem exists_forall_eulerChar_eq_sum {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {V : AlgebraicSpaces B S hS}
    {g : V ⟶ fieldSpace hS hk σ} (hg : IsProperHom g) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : F.IsQuasicoherentOnSite) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → eulerChar g F =
      ∑ q ∈ Finset.range N, (-1 : ℤ) ^ q * (Module.finrank k (fieldCohomology g F q) : ℤ) := by
  obtain ⟨N₀, h⟩ := exists_forall_isZero_fieldCohomology hg
  refine ⟨N₀, fun N hN ↦ (eulerChar_eq_finsum g F).trans
    (finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_)⟩
  by_contra hqN
  have := ModuleCat.subsingleton_of_isZero (h F hF q (hN.trans (by simpa using hqN)))
  exact hq (by simp [Module.finrank_zero_of_subsingleton])

/-- The cohomology sheaves of an object of `D^b_{coh,Z}(X)`, placed in degree `0`, lie in
`D^b_{coh,Z}(X)`. -/
private theorem dbCohSupported_single_homology (hX : IsNoetherianSpace X) {Z : Set (Pts X)}
    {E : D B S hS X} (hE : DbCohSupported X Z E) (q : ℤ) : DbCohSupported X Z
      ((DerivedCategory.singleFunctor _ 0).obj ((DerivedCategory.homologyFunctor _ q).obj E)) :=
  have h := ((dbCohSupported_eq hX Z).le _ hE).2 q
  dbCohSupported_singleAt hX 0 ((Duality.coh_iff_isCoherent X _).2 h.1) h.2

/-- Let `H` be a subgroup of an abelian group and `x ∈ H` the alternating sum of the elements `y q`
with `y q - n q • c ∈ H`.  Then `(∑ (-1)^q n q) • c` lies in `H`. -/
private theorem sum_smul_mem_of_sub_smul_mem {A : Type*} [AddCommGroup A] {H : AddSubgroup A}
    {x c : A} {y : ℕ → A} {n : ℕ → ℕ} {N : ℕ} (hx : x ∈ H)
    (hy : x = ∑ q ∈ Finset.range N, (-1 : ℤ) ^ q • y q) (h : ∀ q, y q - n q • c ∈ H) :
    (∑ q ∈ Finset.range N, (-1 : ℤ) ^ q * (n q : ℤ)) • c ∈ H := by
  suffices h' : x - (∑ q ∈ Finset.range N, (-1 : ℤ) ^ q * (n q : ℤ)) • c ∈ H by
    simpa using H.sub_mem hx h'
  rw [hy, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine sum_mem fun q _ ↦ ?_
  rw [mul_smul, ← smul_sub, natCast_zsmul]
  exact H.zsmul_mem (h q) _

/-- **The Euler characteristic of a fibre module kills a class modulo `H`** ([Lan26m, Theorem
3.11 (2)], in the proof).  Let `H` be a subgroup of
`K₀(D^b_{coh,Z}(X))` and `c` a class.  Let `F` be a quasi-coherent module on a proper algebraic
space over a field and `E` an object of `D^b_{coh,Z}(X)` with class in `H`, whose cohomology sheaves
satisfy `[H^q(E)] - n_q c ∈ H` for `n_q = dim H^q(F)`.  Then `χ(F) c` lies in `H`. -/
private theorem eulerChar_smul_mem (hX : IsNoetherianSpace X) {Z : Set (Pts X)}
    {H : AddSubgroup (K0 (DbCohSupported X Z).FullSubcategory)}
    (c : K0 (DbCohSupported X Z).FullSubcategory) {k : Type u} [Field k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {V : AlgebraicSpaces B S hS}
    {g : V ⟶ fieldSpace hS hk σ} (hg : IsProperHom g) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : F.IsQuasicoherentOnSite) {E : (DbCohSupported X Z).FullSubcategory} (hE : K0.cls E ∈ H)
    (h : ∀ (q : ℕ) (C : (DbCohSupported X Z).FullSubcategory),
      C.obj = (DerivedCategory.singleFunctor _ 0).obj
        ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj E.obj) →
      K0.cls C - Module.finrank k (fieldCohomology g F q) • c ∈ H)
    (hneg : ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj E.obj)) :
    eulerChar g F • c ∈ H := by
  obtain ⟨N₁, h₁⟩ := exists_forall_eulerChar_eq_sum hg hF
  obtain ⟨N₂, h₂⟩ := exists_forall_isZero_homology E.property
  have hz (q : ℤ) (hq : ∀ m < max N₁ N₂, q ≠ (m : ℕ)) :
      IsZero ((DerivedCategory.homologyFunctor _ q).obj E.obj) := by
    obtain hq' | hq' := lt_or_ge q 0
    · exact hneg q hq'
    · lift q to ℕ using hq'
      exact h₂ q (Int.ofNat_le.2 ((le_max_right _ _).trans (not_lt.1 fun hlt ↦ hq q hlt rfl)))
  rw [h₁ _ (le_max_left N₁ N₂)]
  exact sum_smul_mem_of_sub_smul_mem hE (cls_eq_sum_range hX E hz
    (fun q ↦ ⟨_, dbCohSupported_single_homology hX E.property q⟩) fun q ↦ ⟨Iso.refl _⟩)
    fun q ↦ h q _ rfl

/-! ### Subcategories which contain the direct images -/

section Index

variable {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)}
  (hZ : IsClosed Z) (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
  (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))

include hP in
/-- **Theorem 3.11** (`thm:index-dense`), (1): let `f : Y ⟶ X` be a proper morphism to a Noetherian
algebraic space and `Z` a closed subset of `|X|` in the image of `|Y|`.  Every triangulated
subcategory `P` of `D^b_{coh,Z}(X)` which contains `Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)`
is dense.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces.
Suppose $Z \subseteq |X|$ is a closed subset such that the fiber $Y \times_X
\operatorname{Spec}(\kappa(x))$ is nonempty for every $x \in Z$ (e.g. if $f$ is surjective). Denote
by $\mathcal{E}$ the smallest triangulated subcategory of $D^b_{\operatorname{coh},Z}(X)$ containing
$\mathbf{R}f_\ast B$ for every $B \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$. [...] The
subcategory $\mathcal{E}$ is dense in $D^b_{\operatorname{coh},Z}(X)$."

The smallest such subcategory is one of the `P`.  The fibre over `x` is nonempty if and only if `x`
lies in the image of `|Y|` (`nonempty_pts_pullback_iff_mem_range`).  The equivalent formulation with
thick subcategories is `eq_top_of_forall_supportedPush_of_isStableUnderRetracts`. -/
@[paper Lan26m "thm:index-dense"]
theorem isRetractDense_of_forall_supportedPush (hZf : Z ⊆ Set.range (ptsMap f)) :
    P.IsRetractDense := by
  let Q := P.map (DbCohSupported X Z).ι
  have := Q.isLeast_retractClosure.1.1
  have h := dbCohSupported_le_of_forall_push hX hf hZ hZf Q.retractClosure fun A hA ↦
    Q.le_retractClosure _ (P.prop_map_obj (DbCohSupported X Z).ι (hP ⟨A, hA⟩))
  refine eq_top_iff.2 fun E _ ↦ ?_
  obtain ⟨E', hE', ⟨ρ⟩⟩ := h _ E.property
  obtain ⟨E'', hE'', ⟨e⟩⟩ := (P.prop_map_iff _ _).1 hE'
  let ρ' := ρ.trans (Retract.ofIso e.symm)
  exact ⟨E'', hE'', ⟨{ i := ObjectProperty.homMk ρ'.i, r := ObjectProperty.homMk ρ'.r
                       retract := ObjectProperty.hom_ext _ ρ'.retract }⟩⟩

include hP in
/-- **Theorem 3.11** (`thm:index-dense`), (1), the equivalent formulation: in the situation of
`isRetractDense_of_forall_supportedPush`, a thick subcategory `P` of `D^b_{coh,Z}(X)` which contains
`Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)` is everything.  The two formulations are equivalent
by Lemma 3.3 (1) (`CategoryTheory.ObjectProperty.isRetractDense_iff_eq_top_of_isLeast`).

Source statement: "Equivalently, the smallest thick subcategory of $D^b_{\operatorname{coh},Z}(X)$
containing $\mathbf{R}f_\ast D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ is
$D^b_{\operatorname{coh},Z}(X)$." -/
@[paper Lan26m "thm:index-dense" "(thick subcategories)"]
theorem eq_top_of_forall_supportedPush_of_isStableUnderRetracts [P.IsStableUnderRetracts]
    (hZf : Z ⊆ Set.range (ptsMap f)) : P = ⊤ :=
  P.retractClosure_eq_self.symm.trans (isRetractDense_of_forall_supportedPush hX hf hZ P hP hZf)

/-- An object of a full subcategory has a property which is closed under isomorphisms if the
underlying object is isomorphic to one with it. -/
private lemma prop_of_prop_map_ι {C : Type*} [Category* C] {Q : ObjectProperty C}
    {P : ObjectProperty Q.FullSubcategory} [P.IsClosedUnderIsomorphisms] {E : Q.FullSubcategory}
    (hE : P.map Q.ι E.obj) : P E := by
  obtain ⟨E', hE', ⟨e⟩⟩ := (P.prop_map_iff _ _).1 hE
  exact P.prop_of_iso (ObjectProperty.isoMk _ e) hE'

include hP in
/-- **Theorem 3.11** (`thm:index`), (2): let `f : Y ⟶ X` be a proper morphism to a Noetherian
algebraic space and `Z` a closed subset of `|X|` such that the fibre of `f` over every point of `Z`
has index `1`.  Every triangulated subcategory `P` of `D^b_{coh,Z}(X)`, closed under isomorphisms,
which contains `Rf_* A` for all `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)` is everything.

Source statement: "If $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then
$\mathcal{E} = D^b_{\operatorname{coh},Z}(X)$."

The smallest such subcategory is one of the `P`.  The assumption that the fibres are nonempty
follows from the one on the index, as the empty space has index `0`.  The subgroup of the
Grothendieck group attached to a dense subcategory, by Thomason's correspondence, is that of
`CategoryTheory.ObjectProperty.IsRetractDense.exists_addSubgroup`; the class of a complex is the
alternating sum of the classes of its cohomology sheaves ([Stacks, Tag 0FCS]). -/
@[paper Lan26m "thm:index" "(2)"]
theorem eq_top_of_forall_hasFibreIndexOne [P.IsClosedUnderIsomorphisms]
    (h : ∀ x ∈ Z, HasFibreIndexOne f x) : P = ⊤ := by
  have hZf : Z ⊆ Set.range (ptsMap f) := fun x hx ↦ by
    obtain ⟨r, hr, -, hd⟩ := h x hx
    refine (nonempty_pts_pullback_iff_mem_range f hr).1 (not_isEmpty_iff.1 fun _ ↦ ?_)
    exact one_ne_zero (hd.symm.trans eulerIndex_eq_zero_of_isEmpty)
  obtain ⟨H, hH⟩ := (isRetractDense_of_forall_supportedPush hX hf hZ P hP hZf).exists_addSubgroup
  by_contra hne
  obtain ⟨W, i, hO, hi, x, hx, hr⟩ := exists_integral_forall_trW hX hf hZ hZf
    (P.map (DbCohSupported X Z).ι) fun hle ↦
      hne (eq_top_iff.2 fun E _ ↦ prop_of_prop_map_ι (hle _ E.property))
  obtain ⟨r, hrx, hm, hd⟩ := h x hx
  obtain ⟨hp, -, hG⟩ := hr r hrx hm
  let c := K0.cls (⟨freePush i 1, hi 1⟩ : (DbCohSupported X Z).FullSubcategory)
  have hle : eulerSubgroup (pullback.snd f r.hom) ≤ H.comap (zmultiplesHom _ c) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨F, hF, rfl⟩
    obtain ⟨G, hG, hneg⟩ := hG F hF
    refine eulerChar_smul_mem hX c hp hF.toIsQuasicoherentOnSite
      (E := (supportedPush f hX hf hZ).obj G) ((hH _).1 (hP G)) (fun q C hC ↦ ?_) hneg
    obtain ⟨C, hC'⟩ := C
    obtain rfl := hC
    obtain ⟨K, a, b, hK, ha, hb⟩ := hG q
    exact cls_sub_nsmul_cls_mem (fun E ↦ (hH E).1) hi hK ha hb
  have h₁ : (1 : ℤ) ∈ eulerSubgroup (pullback.snd f r.hom) := by
    rw [eulerSubgroup_eq_zmultiples, hd]
    exact AddSubgroup.mem_zmultiples _
  refine hO (P.prop_map_obj (DbCohSupported X Z).ι ((hH ⟨freePush i 1, hi 1⟩).2 ?_))
  simpa using hle h₁

end Index

/-! ### The image of the functor `Φ^Z_f` -/

section Image

variable {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
  {Z : Set (Pts X)} (hZ : IsClosed Z)

/-- The essential image of `Φ^Z_f` contains `Rf_* A` for every `A` in `D^b_{coh,|f|⁻¹(Z)}(Y)`. -/
private theorem essImage_quotientPush_supportedPush
    (A : (DbCohSupported Y (ptsMap f ⁻¹' Z)).FullSubcategory) :
    (quotientPush f hX hf hZ).essImage ((supportedPush f hX hf hZ).obj A) :=
  ⟨_, ⟨(quotientPushIso f hX hf hZ).app A⟩⟩

variable [(quotientPush f hX hf hZ).Full]

include h in
/-- **Corollary 3.12** (`cor:image`), the essential image: let `f : Y ⟶ X` be a proper morphism of
Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y` and `Z` a closed subset of `|X|` such that `Φ^Z_f`
is full.  Then its essential image is a dense triangulated subcategory of `D^b_{coh,Z}(X)`.

Source statement: "Let $f\colon Y \to X$ be a proper morphism of Noetherian algebraic spaces
satisfying $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$. Suppose that $Z \subseteq |X|$ is a
closed subset such that $\Phi^Z_f$ is fully faithful. Then its essential image is a dense
triangulated subcategory of $D^b_{\operatorname{coh},Z}(X)$."

If `Φ^Z_f` is full, it is faithful by Lemma 2.13 (`faithful_quotientPush_of_full`). -/
@[paper Lan26m "cor:image" "(essential image)"]
theorem isTriangulated_essImage_quotientPush_and_hasRetractDenseImage :
    (quotientPush f hX hf hZ).essImage.IsTriangulated ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage :=
  have ht : (quotientPush f hX hf hZ).essImage.IsTriangulated := inferInstance
  ⟨ht, isRetractDense_of_forall_supportedPush hX hf hZ _
    (essImage_quotientPush_supportedPush hX hf hZ) fun x _ ↦ h.surjective_ptsMap hf x⟩

/-- **Corollary 3.12** (`cor:image`), the equivalence: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space and `Z` a closed subset of `|X|` such that `Φ^Z_f` is full.  If the fibre
of `f` over every point of `Z` has index `1`, then `Φ^Z_f` is an equivalence.

Source statement: "If $d(Y \times_X \operatorname{Spec}(\kappa(x))) = 1$ for every $x \in Z$, then
$\Phi^Z_f$ is an equivalence."

The assumption `𝒪_X ≅ Rf_* 𝒪_Y` of the source is not needed, and a full `Φ^Z_f` is faithful by
Lemma 2.13. -/
@[paper Lan26m "cor:image"]
theorem isEquivalence_quotientPush_of_forall_hasFibreIndexOne
    (hd : ∀ x ∈ Z, HasFibreIndexOne f x) : (quotientPush f hX hf hZ).IsEquivalence :=
  have := faithful_quotientPush_of_full f hX hf hZ
  have : (quotientPush f hX hf hZ).EssSurj :=
    ⟨fun E ↦ (eq_top_of_forall_hasFibreIndexOne hX hf hZ (quotientPush f hX hf hZ).essImage
      (essImage_quotientPush_supportedPush hX hf hZ) hd).ge E trivial⟩
  { }

end Image

/-- **Corollary 3.12** (`cor:image`), the rational point: let `f : Y ⟶ X` be a proper morphism to a
Noetherian algebraic space and `x` a closed point of `X`, represented by a monomorphism
`r : Spec κ ⟶ X`, such that `Φ^{x}_f` is full.  If the fibre `Y ×_X Spec κ` has a `κ`-rational point
`s`, then `Φ^{x}_f` is an equivalence.

Source statement: "In particular, if $X = \operatorname{Spec}(S)$ for a Noetherian local ring $S$,
$Z = \{x\}$ for the closed point $x$ of $X$, and $Y \times_X \operatorname{Spec}(\kappa(x))$ has a
$\kappa(x)$-rational point, then $\Phi^Z_f$ is an equivalence."

Two printed hypotheses are not needed: that `X` is the spectrum of a local ring, and that
`𝒪_X ≅ Rf_* 𝒪_Y`. -/
@[paper Lan26m "cor:image" "(rational point)"]
theorem isEquivalence_quotientPush_of_section {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : IsClosedPt x) [(quotientPush f hX hf hx).Full]
    {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] {s : r.space ⟶ pullback f r.hom}
    (hs : s ≫ pullback.snd f r.hom = 𝟙 _) : (quotientPush f hX hf hx).IsEquivalence := by
  refine isEquivalence_quotientPush_of_forall_hasFibreIndexOne hX hf hx fun y hy ↦ ?_
  obtain rfl := Set.mem_singleton_iff.1 hy
  exact ⟨r, hr, inferInstance, eulerIndex_eq_one_of_section
    ((isProper_isStableUnderBaseChange B S hS).of_isPullback
      (IsPullback.of_hasPullback f r.hom) hf) s hs⟩

end DCAG.DirectImageLocalization
