/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.DirectImageLocalization.AcyclicCover
import FourierMukai.AlgebraicSpace.Coherent.ClosedSupport
import FourierMukai.AlgebraicSpace.Coherent.OpenRestriction
import FourierMukai.AlgebraicSpace.Coherent.Permanence
import FourierMukai.BaseChange.BoundedCoherent.Coherent
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.DirectImageLocalization.ProperDirectImage
import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.TruncationCorrection
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.FinitelyBuilt
import FourierMukai.Perfectness.Affine
import FourierMukai.WeakApproximability.AlgebraicSpace.StandardTStructure
import StacksFrontier.Algebra.Homology.DerivedCategory.SerreSubcategoryCone
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGESuccTriangle
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncationLevelHomology

/-!
# Lifting bounded coherent complexes along the direct image

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces with `𝒪_X ≅ Rf_* 𝒪_Y` whose
fibres have dimension at most `2`.  For `M` in $D^b_{coh,Z}(X)$ the complex `Lf^* M` is in general
unbounded.  It is truncated from below, and the lowest cohomology module is replaced by one without
higher direct images; the result is bounded and has the direct image `M`.

## Main results

* `FourierMukai.DirectImageLocalization.exists_hom_isIso_push_map`: the morphism `Lf^* M ⟶ Q`.
* `FourierMukai.DirectImageLocalization.exists_nonempty_iso_push`: `Rf_*` is essentially surjective
  on bounded coherent complexes with supports.

## References

* [Lan26m], Lemma A.4 (`lem:cd2-surjective`)

## Tags

derived direct image, truncation, coherent complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.DirectImageLocalization

open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X}

/-- A functor maps a composite to an isomorphism if it does so for both morphisms. -/
lemma isIso_map_comp {C D : Type*} [Category* C] [Category* D] (H : C ⥤ D) {a b c : C}
    (s : a ⟶ b) (t : b ⟶ c) (hs : IsIso (H.map s)) (ht : IsIso (H.map t)) :
    IsIso (H.map (s ≫ t)) := by
  rw [H.map_comp]; infer_instance

/-- `Hᵐ(Rf_*(G[-m])) ≅ H⁰(Rf_* G)`, naturally in the module `G`. -/
def singleAtPushHomologyIso (f : Y ⟶ X) (m : ℤ) :
    singleAt Y m ⋙ push f ⋙
        DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m ≅
      singleAt Y 0 ⋙ push f ⋙
        DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0 :=
  Functor.isoWhiskerLeft (singleAt Y m) (Functor.isoWhiskerLeft (push f)
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).shiftIso m 0 m
        (by lia)).symm) ≪≫
    Functor.isoWhiskerLeft (singleAt Y m) (Functor.isoWhiskerRight ((push f).commShiftIso m).symm
      (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0)) ≪≫
    Functor.isoWhiskerRight ((DerivedCategory.singleFunctors
      (Space.Modules.{u, u} B S hS Y.1 Y.2)).shiftIso m 0 m (by lia))
      (push f ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0)

/-- If `f_*(c)` is an isomorphism, so is `Hᵐ(Rf_*(c[-m]))`. -/
lemma isIso_homologyMap_push_singleAt (f : Y ⟶ X) (m : ℤ)
    {G F : Space.Modules.{u, u} B S hS Y.1 Y.2} (c : G ⟶ F)
    (hc : IsIso ((modulePushforward B S hS f).map c)) :
    IsIso ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m).map
      ((push f).map ((singleAt Y m).map c))) :=
  (NatIso.isIso_map_iff (singleAtPushHomologyIso f m ≪≫ singlePushHomologyZeroIso f) c).2 hc

/-- A coherent module supported on `T`, placed in one degree, lies in $D^b_{coh,T}(X)$. -/
lemma dbCohSupported_singleAt (hX : IsNoetherianSpace X)
    {M : Space.Modules.{u, u} B S hS X.1 X.2} {T : Set (Pts X)} (a : ℤ) (hM : coh X M)
    (h : supportedModules B S hS X T M) : DbCohSupported X T ((singleAt X a).obj M) := by
  refine ⟨(BaseChange.dbCoh_iff_of_isNoetherian hX _).2
    ⟨DerivedCategoryB.isBounded_singleFunctor_obj a M, ?_⟩,
    (supp_singleAt_subset_iff a).2 h⟩
  rw [coh_eq_isCoherent] at hM
  exact DerivedCategoryB.derivedCategoryB_singleFunctor_obj _
    (isWeakSerre_isCoherent B S hS X.1 X.2) a hM

open DerivedCategory in
/-- If a module `G` has no higher direct images, then `Rf_*(G[-m])` has cohomology in degree `m`
only. -/
lemma isZero_homology_push_singleAt (f : Y ⟶ X) {G : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hG : ∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j)) (m i : ℤ) (hi : i ≠ m) :
    IsZero ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
      ((push f).obj ((singleAt Y m).obj G))) := by
  obtain hi | hi := hi.lt_or_gt
  · have : ((push f).obj ((singleAt Y m).obj G)).IsGE m :=
      Perfectness.isGE_push f ((singleAt Y m).obj G) m inferInstance
    exact isZero_of_isGE ((push f).obj ((singleAt Y m).obj G)) m i hi
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i - m by lia)
    exact (hG j (by lia)).of_iso ((homologyFunctor _ i).mapIso
      ((smallEtaleDerivedModulePushforwardIso B S hS f).app _) ≪≫
        homologyDerivedModulePushforwardSingleIso B S hS f G m i j hj)

open DerivedCategory in
/-- Let `c : G ⟶ Hᵐ(P)` be a morphism of modules with `f_*(c)` an isomorphism.  The composite `γ` of
`c[-m]` with `Hᵐ(P)[-m] ⟶ τ^{≥ m} P` is an isomorphism on the `m`-th cohomology after `Rf_*`. -/
lemma exists_hom_truncGE_isIso (f : Y ⟶ X) (P : D B S hS Y) (m : ℤ)
    {G : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (c : G ⟶ (homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) m).obj P)
    (hc : IsIso ((modulePushforward B S hS f).map c)) :
    ∃ γ : (singleAt Y m).obj G ⟶ (TStructure.t.truncGE m).obj P,
      IsIso ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m).map ((push f).map γ)) := by
  obtain ⟨ι, δ, hι⟩ := exists_truncGESucc_triangle P m
  have hK : ((push f).obj ((TStructure.t.truncGE (m + 1)).obj P)).IsGE (m + 1) :=
    Perfectness.isGE_push f _ (m + 1) (inferInstanceAs (TStructure.t.IsGE _ (m + 1)))
  have h1 := isIso_homologyMap_push_singleAt f m c hc
  have h2 : IsIso ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m).map
      ((push f).map ι)) :=
    Stacks.TruncationLevel.isIso_homologyMap_mor₁ _ ((push f).map_distinguished _ hι) m
      (isZero_of_isGE ((push f).obj ((TStructure.t.truncGE (m + 1)).obj P)) (m + 1) m (by lia))
      (isZero_of_isGE ((push f).obj ((TStructure.t.truncGE (m + 1)).obj P)) (m + 1) (m - 1)
        (by lia))
  let H := push f ⋙ homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m
  let c' : (singleAt Y m).obj G ⟶ (singleAt Y m).obj _ := (singleAt Y m).map c
  let ι' : (singleAt Y m).obj _ ⟶ (TStructure.t.truncGE m).obj P := ι
  have h1' : IsIso (H.map c') := h1
  have h2' : IsIso (H.map ι') := h2
  exact ⟨c' ≫ ι', isIso_map_comp H c' ι' h1' h2'⟩

open DerivedCategory in
/-- Let `P` lie in $D^-_{coh}(Y)$ with `Rf_* P` without cohomology in degrees up to `m + 1`, and let
`G[-m] ⟶ τ^{≥ m} P ⟶ Q` be distinguished, `G` without higher direct images and `Rf_*` of the first
morphism an isomorphism on the `m`-th cohomology.  Then `Rf_*(P ⟶ τ^{≥ m} P ⟶ Q)` is an
isomorphism. -/
lemma isIso_push_map_truncGEπ_comp (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h2 : FibreDimensionLE f hX.2.1 2) {P Q : D B S hS Y} (hP : DminusCoh Y P) {m : ℤ}
    (hm : ∀ i ≤ m + 1, IsZero
      ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj ((push f).obj P)))
    {G : Space.Modules.{u, u} B S hS Y.1 Y.2}
    (hG : ∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j))
    {γ : (singleAt Y m).obj G ⟶ (TStructure.t.truncGE m).obj P}
    (hγ : IsIso ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) m).map ((push f).map γ)))
    {b : (TStructure.t.truncGE m).obj P ⟶ Q} {e : Q ⟶ ((singleAt Y m).obj G)⟦(1 : ℤ)⟧}
    (hb : Triangle.mk γ b e ∈ distTriang _) :
    IsIso ((push f).map ((TStructure.t.truncGEπ m).app P ≫ b)) := by
  have hL : ((push f).obj ((TStructure.t.truncLT m).obj P)).IsLE (m - 1 + (2 : ℕ)) :=
    isLE_push_of_fibreDimensionLE hX hf h2 (dminusCoh_truncLT m hP)
      (TStructure.t.isLE_truncLT_obj P m (m - 1) (sub_add_cancel m 1).ge)
  have hlt (i : ℤ) (hi : m + 1 < i) : m - 1 + (2 : ℕ) < i := by
    linear_combination hi
  rw [Functor.map_comp]
  exact isIso_comp_of_isIso_homologyMap
    ((push f).map_distinguished _ (TStructure.t.triangleLTGE_distinguished m P))
    ((push f).map_distinguished _ hb) m
    (fun i hi ↦ isZero_of_isLE ((push f).obj ((TStructure.t.truncLT m).obj P)) _ i (hlt i hi)) hm
    (Perfectness.isGE_push f _ m (inferInstanceAs (TStructure.t.IsGE _ m)))
    (isZero_homology_push_singleAt f hG m) hγ

open DerivedCategory in
/-- **Lemma A.4** (`lem:cd2-surjective`), the first assertion: `Lf^* M` is modified, in arbitrarily
low degrees and without changing the direct image, to a bounded complex.

Source statement: Assume \Cref{setup:appendix}. Suppose that
$\dim (Y \times_X \operatorname{Spec}(\kappa(x))) \leq 2$ for every $x \in |X|$. Let
$Z \subseteq |X|$ be a closed subset. Pick $M \in D^b_{\operatorname{coh},Z}(X)$ and an integer
$n$. Then there exist an object $Q \in D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y)$ and a
morphism $q\colon \mathbf{L}f^\ast M \to Q$ such that $\mathbf{R}f_\ast(q)$ is an isomorphism and
$\operatorname{cone}(q) \in D^{\leq n}(Y)$. In particular, $M \cong \mathbf{R}f_\ast Q$.

The last assertion is `exists_nonempty_iso_push`. -/
@[paper Lan26m "lem:cd2-surjective" "(the morphism)"]
theorem exists_hom_isIso_push_map (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    {Z : Set (Pts X)} (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) (n : ℤ) :
    ∃ (Q C : D B S hS Y) (q : (pull f).obj M ⟶ Q) (p : Q ⟶ C) (d : C ⟶ ((pull f).obj M)⟦(1 : ℤ)⟧),
      DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧ IsIso ((push f).map q) ∧
        Triangle.mk q p d ∈ distTriang _ ∧ C.IsLE n := by
  have hY : IsNoetherianSpace Y := BaseChange.isNoetherianSpace_of_isProperHom f hX hf
  have hM' : DminusCoh X M := dminusCoh_of_dbCoh hX hM.1
  have hP : DminusCoh Y ((pull f).obj M) := dminusCoh_pull f hY hX _ hM'
  have hPs : supp Y ((pull f).obj M) ⊆ ptsMap f ⁻¹' Z := supp_pull_subset f hM.2
  have hη : IsIso ((pullPushAdj f).unit.app M) := h.isIso_unit_app hf (fun n ↦ (hM'.2 n).1)
  obtain ⟨m, hmn, hMm⟩ : ∃ m : ℤ, m ≤ n ∧ ∀ i ≤ m + 1,
      IsZero ((homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj M) := by
    obtain ⟨b, hb⟩ := ((BaseChange.dbCoh_iff_of_isNoetherian hX _).1 hM.1).1.1
    exact ⟨min n (b - 2), min_le_left _ _, fun i hi ↦ hb i (by lia)⟩
  obtain ⟨G, c, hG, hGz, hc, hGs⟩ := exists_acyclic_hom hX hf h h2 _ (hP.2 m)
  have hG' := dbCohSupported_singleAt hY m hG ((supp_singleAt_subset_iff 0).1 (hGs Z hZ
    ((supp_singleAt_subset_iff 0).2 ((Set.subset_iUnion _ m).trans hPs))))
  obtain ⟨γ, hγ⟩ := exists_hom_truncGE_isIso f _ m c hc
  obtain ⟨Q, b, e, hb⟩ := distinguished_cocone_triangle γ
  obtain ⟨C, p, d, hC⟩ :=
    distinguished_cocone_triangle ((TStructure.t.truncGEπ m).app ((pull f).obj M) ≫ b)
  have := isTriangulated_dbCohSupported Y (ptsMap f ⁻¹' Z)
  have := isClosedUnderIsomorphisms_dbCohSupported Y (ptsMap f ⁻¹' Z)
  refine ⟨Q, C, _, p, d, (DbCohSupported Y (ptsMap f ⁻¹' Z)).ext_of_isTriangulatedClosed₃ _ hb hG'
    ⟨dbCoh_truncGE_of_dminusCoh m hY hP, (supp_truncGE_subset m _).trans hPs⟩, ?_, hC, ?_⟩
  · exact isIso_push_map_truncGEπ_comp hX hf h2 hP (fun i hi ↦ (hMm i hi).of_iso
      ((homologyFunctor _ i).mapIso (asIso ((pullPushAdj f).unit.app M))).symm) hGz hγ hb
  · exact isLE_cone_truncGEπ_comp m n ((sub_one_lt m).le.trans hmn) hb hC

/-- **Lemma A.4** (`lem:cd2-surjective`), the last assertion: every object of $D^b_{coh,Z}(X)$ is
the direct image of an object of $D^b_{coh,|f|^{-1}(Z)}(Y)$. -/
@[paper Lan26m "lem:cd2-surjective" "(in particular)"]
theorem exists_nonempty_iso_push (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    {Z : Set (Pts X)} (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) :
    ∃ Q : D B S hS Y, DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧ Nonempty (M ≅ (push f).obj Q) := by
  obtain ⟨Q, -, q, -, -, hQ, hq, -⟩ := exists_hom_isIso_push_map hX hf h h2 hZ hM 0
  have hη : IsIso ((pullPushAdj f).unit.app M) :=
    h.isIso_unit_app hf (fun n ↦ ((dminusCoh_of_dbCoh hX hM.1).2 n).1)
  exact ⟨Q, hQ, ⟨asIso ((pullPushAdj f).unit.app M) ≪≫ asIso ((push f).map q)⟩⟩

end FourierMukai.DirectImageLocalization
