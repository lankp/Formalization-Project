/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Defs
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardShift
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.StandardWA
import Preliminaries.MoreOnAlgebra.Perfect.Field
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.EquivalenceCriterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PullbackTopDegree
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization

/-!
# A criterion for localization over an affine base

Let `S` be a Noetherian ring and let `p : Z ⟶ Spec S` be a proper morphism of algebraic spaces with
`𝒪_{Spec S} ≅ Rp_* 𝒪_Z`.  The functor `Φ_p : D^b_coh(Z)/ker(Rp_*) ⥤ D^b_coh(Spec S)` is an
equivalence if each `N ∈ D^b_coh(S)` sits in a triangle `M[n] ⟶ A ⟶ N ⟶ M[n+1]`, with `A` a bounded
complex of finite free modules and `n` as large as desired, whose first morphism factors on `Z`
through a bounded coherent complex `G` in a suitable way.

The affine scheme `Spec S` is an affine object `U` of the big fppf site with `S = Γ(U, 𝒪_U)`.

## Main results

* `DCAG.DirectImageLocalization.isEquivalence_quotientPushTop_of_exists_triangle`: the
  criterion.
* `DCAG.DirectImageLocalization.isEquivalence_quotientPushTop_of_isField`: over a field,
  `Φ_p` is an equivalence.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 6.5.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 014A, 06XS.

## Tags

derived direct image, Verdier quotient, localization, affine base
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

/-! ### Cones of a factorization -/

section Triangulated

variable {C D : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Let `M ⟶ A ⟶ N ⟶ M[1]` be distinguished and let `c : M ⟶ A` factor as `t : M ⟶ G` followed by
`c' : G ⟶ A`, with `F(t)` an isomorphism for an exact functor `F`.  Then the cone `Q` of `c'` has a
morphism `s : N ⟶ Q` with `F(s)` an isomorphism.  If moreover `G ⟶ A ⟶ N ⟶ N'` is zero, then each
morphism `N ⟶ N' ⟶ E` factors through `s`, provided that every morphism `M[1] ⟶ E` is zero. -/
private theorem exists_hom_cone_and_exists_comp_eq (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {M A N G N' : C} {c : M ⟶ A} {a : A ⟶ N} {b : N ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk c a b ∈ distTriang C) {t : M ⟶ G} {c' : G ⟶ A} (hc : t ≫ c' = c)
    (ht : IsIso (F.map t)) (τ : N ⟶ N') (hτ : c' ≫ a ≫ τ = 0) :
    ∃ (Q : C) (a' : A ⟶ Q) (d : Q ⟶ G⟦(1 : ℤ)⟧) (s : N ⟶ Q),
      Triangle.mk c' a' d ∈ distTriang C ∧ IsIso (F.map s) ∧
        ∀ E : C, (∀ m : M⟦(1 : ℤ)⟧ ⟶ E, m = 0) → ∀ g' : N' ⟶ E, ∃ α : Q ⟶ E, s ≫ α = τ ≫ g' := by
  obtain ⟨Q, a', d, hQ⟩ := distinguished_cocone_triangle c'
  obtain ⟨s, hs, hs'⟩ : ∃ s : N ⟶ Q, a ≫ s = 𝟙 A ≫ a' ∧ b ≫ t⟦(1 : ℤ)⟧' = s ≫ d :=
    complete_distinguished_triangle_morphism _ _ hT hQ t (𝟙 A) (hc.symm ▸ (Category.comp_id _))
  have hs₂ : a ≫ s = a' := hs.trans (Category.id_comp _)
  let φ : Triangle.mk c a b ⟶ Triangle.mk c' a' d :=
    { hom₁ := t, hom₂ := 𝟙 A, hom₃ := s, comm₁ := by simp [hc], comm₂ := hs, comm₃ := hs' }
  refine ⟨Q, a', d, s, hQ, isIso₃_of_isIso₁₂ (F.mapTriangle.map φ) (F.map_distinguished _ hT)
    (F.map_distinguished _ hQ) ht (inferInstanceAs (IsIso (F.map (𝟙 A)))), fun E hE g' ↦ ?_⟩
  -- `a ≫ τ ≫ g'` vanishes on `G`, so it extends to `Q`
  obtain ⟨α, hα⟩ : ∃ α : Q ⟶ E, a ≫ τ ≫ g' = a' ≫ α := Triangle.yoneda_exact₂ _ hQ (a ≫ τ ≫ g')
    (by simpa using congrArg (· ≫ g') hτ)
  -- the difference of `s ≫ α` and `τ ≫ g'` factors through `M[1]`
  obtain ⟨m, hm⟩ : ∃ m : M⟦(1 : ℤ)⟧ ⟶ E, s ≫ α - τ ≫ g' = b ≫ m := Triangle.yoneda_exact₃ _ hT
    (s ≫ α - τ ≫ g') (by
      change a ≫ _ = 0
      rw [Preadditive.comp_sub, reassoc_of% hs₂, sub_eq_zero]
      exact hα.symm)
  exact ⟨α, sub_eq_zero.1 (hm.trans (by rw [hE m, comp_zero]))⟩

end Triangulated

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Z : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-! ### The pullback of complexes of modules over the base ring -/

/-- The derived pullback `D(S) ⥤ D(Z)` maps `D^{≤ n}(S)` to `D^{≤ n}(Z)`. -/
theorem isLE_pullAffine (p : Z ⟶ Affine.space U)
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {n : ℤ} (hM : M.IsLE n) :
    ((pullAffine p).obj M).IsLE n :=
  isLE_pull p ((WeakApproximability.isLE_derivedAssociated_iff U M n).2 hM)

/-- On a Noetherian algebraic space `Z` the derived pullback of a perfect complex of `S`-modules is
bounded and coherent. -/
theorem dbCoh_pullAffine_of_isPerfect (hZ : IsNoetherianSpace Z) (p : Z ⟶ Affine.space U)
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))}
    (hM : DCAG.Perfect.IsPerfect M) : DbCoh Z ((pullAffine p).obj M) :=
  Perfectness.perf_le_dbCoh hZ.1 _ (isPerfect_smallEtaleDerivedModulePullback p _
    (isPerfect_representedAffineDerivedAssociated_obj B S hS U M hM))

/-- The derived pullback `D(S) ⥤ D(Z)` maps distinguished triangles to distinguished triangles. -/
private theorem exists_distinguished_pullAffine (p : Z ⟶ Affine.space U)
    {M A N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {c : M ⟶ A} {a : A ⟶ N}
    {b : N ⟶ M⟦(1 : ℤ)⟧} (hT : Triangle.mk c a b ∈ distTriang _) :
    ∃ b', Triangle.mk ((pullAffine p).map c) ((pullAffine p).map a) b' ∈ distTriang _ := by
  let i := commShift_smallEtaleDerivedModulePullback B S hS p
  have := isTriangulated_smallEtaleDerivedModulePullback B S hS p
  exact ⟨_, (pull p).map_distinguished _ ((Affine.derivedAssociated U).map_distinguished _ hT)⟩

/-- An object of `D^b_coh(Spec S)`, for `S` Noetherian, is associated with a bounded complex of
`S`-modules with finite cohomology. -/
private theorem exists_iso_derivedAssociated (hU : IsNoetherianSpace (Affine.space U))
    {N : D B S hS (Affine.space U)} (hN : DbCoh (Affine.space U) N) :
    ∃ N' : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} _ ↦ Module.Finite Γ((toScheme B S hS).obj U, ⊤) M) N' ∧
      Nonempty ((Affine.derivedAssociated U).obj N' ≅ N) := by
  have hR : IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤) :=
    isNoetherianRing_of_isEtale hU.2.2 (𝟙 _) (isEtale_id B S hS _)
  obtain ⟨_, hE⟩ := (Affine.isEquivalenceOn_boundedCoh_and_dminusCoh U).1
  obtain ⟨N', ⟨e⟩⟩ := hE.essSurj.mem_essImage ⟨N, by
    rw [coh_eq_isCoherent]
    exact (BaseChange.dbCoh_iff_of_isNoetherian hU _).1 hN⟩
  exact ⟨N'.obj, N'.property, ⟨(ObjectProperty.ι _).mapIso e⟩⟩

/-! ### The criterion -/

/-- Let `M[n] ⟶ A ⟶ N ⟶ M[n+1]` be a distinguished triangle in `D(S)` with `M` a module and `A`
perfect, and let `Lp^*(c)` factor as `t : Lp^*M[n] ⟶ G` followed by `c_Z : G ⟶ Lp^*A` with `G`
bounded and coherent, `Rp_*(t)` an isomorphism and `G ⟶ Lp^*A ⟶ Lp^*N ⟶ τ_{≥ -n} Lp^*N` zero.  Then
there are `Q ∈ D^b_coh(Z)` and `s : Lp^*N ⟶ Q` with `Rp_*(s)` an isomorphism through which every
morphism from `Lp^*N` to an object of `D^{≥ -n}(Z)` factors. -/
private theorem exists_hom_dbCoh_and_exists_comp_eq (hZ : IsNoetherianSpace Z)
    (p : Z ⟶ Affine.space U) {n : ℤ} {M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)}
    {A N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))}
    (hA : DCAG.Perfect.IsPerfect A)
    {c : ((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧ ⟶ A} {a : A ⟶ N}
    {b : N ⟶ (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk c a b ∈ distTriang _) {G : D B S hS Z} (hG : DbCoh Z G)
    {t : (pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧) ⟶ G}
    {cZ : G ⟶ (pullAffine p).obj A} (hc : t ≫ cZ = (pullAffine p).map c)
    (ht : IsIso ((push p).map t))
    (hτ : cZ ≫ (pullAffine p).map a ≫
      (DerivedCategory.TStructure.t.truncGEπ (-n)).app ((pullAffine p).obj N) = 0) :
    ∃ (Q : D B S hS Z) (_ : DbCoh Z Q) (s : (pullAffine p).obj N ⟶ Q),
      IsIso ((push p).map s) ∧ ∀ E : D B S hS Z, E.IsGE (-n) →
        ∀ g : (pullAffine p).obj N ⟶ E, ∃ α : Q ⟶ E, s ≫ α = g := by
  obtain ⟨b', hT'⟩ := exists_distinguished_pullAffine p hT
  have := push_isTriangulated p
  obtain ⟨Q, a', d, s, hQ, hs, hfac⟩ :=
    exists_hom_cone_and_exists_comp_eq (push p) hT' hc ht _ hτ
  refine ⟨Q, (DbCoh Z).ext_of_isTriangulatedClosed₃ _ hQ hG (dbCoh_pullAffine_of_isPerfect hZ p hA),
    s, hs, fun E hE g ↦ ?_⟩
  -- `Lp^*M[n+1]` lies in `D^{≤ -n-1}(Z)`
  have h₁ : (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧).IsLE (-n) :=
    DerivedCategory.TStructure.t.isLE_shift _ 0 n (-n) (by lia)
  have h₂ := isLE_pullAffine p h₁
  have h₃ : (((pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧))⟦(1 : ℤ)⟧).IsLE
    (-n - 1) := DerivedCategory.TStructure.t.isLE_shift _ (-n) 1 (-n - 1) (by lia)
  obtain ⟨α, hα⟩ := hfac E (fun m ↦ DerivedCategory.TStructure.t.zero_of_isLE_of_isGE m (-n - 1)
    (-n) (by lia) h₃ hE) (DerivedCategory.TStructure.t.descTruncGE g (-n))
  exact ⟨α, hα.trans (DerivedCategory.TStructure.t.π_descTruncGE g (-n))⟩

/-- **Lemma 6.5** (`lem:ascent-criterion`), with its conditions (1)–(3)
(`lem:ascent-criterion-factor`, `lem:ascent-criterion-iso`, `lem:ascent-criterion-zero`).

Source statement: Let $S$ be a Noetherian ring and $p\colon Z \to \operatorname{Spec}(S)$ be a
proper morphism of algebraic spaces satisfying
$\mathcal{O}_{\operatorname{Spec}(S)} \cong \mathbf{R}p_\ast\mathcal{O}_Z$.  Suppose that, for every
$N \in D^b_{\operatorname{coh}}(S)$ and every integer $m$, there exist an integer $n \geq m$, an
$S$-module $M$, a bounded complex $A$ of finitely generated free $S$-modules, a distinguished
triangle $M[n] \xrightarrow{c} A \xrightarrow{a} N \xrightarrow{b} M[n+1]$ in $D(S)$, an object
$G \in D^b_{\operatorname{coh}}(Z)$, and morphisms $t\colon \mathbf{L}p^\ast M[n] \to G$ and
$c_Z\colon G \to \mathbf{L}p^\ast A$ in $D(Z)$ with the following properties: (1) the composite
$c_Z \circ t$ equals $\mathbf{L}p^\ast(c)$; (2) the morphism $\mathbf{R}p_\ast(t)$ is an
isomorphism; (3) the composite $\tau \circ \mathbf{L}p^\ast(a) \circ c_Z$ is zero, where
$\tau\colon \mathbf{L}p^\ast N \to \tau_{\geq -n}\mathbf{L}p^\ast N$ is the truncation.  Then
$\Phi_p$ is an equivalence.

The last sentence of the lemma, on fields, is `isEquivalence_quotientPushTop_of_isField`. -/
@[paper Lan26m "lem:ascent-criterion", paper Lan26m "lem:ascent-criterion-factor",
  paper Lan26m "lem:ascent-criterion-iso", paper Lan26m "lem:ascent-criterion-zero"]
theorem isEquivalence_quotientPushTop_of_exists_triangle
    (hU : IsNoetherianSpace (Affine.space U)) (p : Z ⟶ Affine.space U) (hp : IsProperHom p)
    (h : IsStructureUnitIso p)
    (H : ∀ N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} _ ↦ Module.Finite Γ((toScheme B S hS).obj U, ⊤) M) N →
      ∀ m : ℤ, ∃ n : ℤ, m ≤ n ∧
        ∃ (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
          (A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ),
          (∃ a b : ℤ, A.IsStrictlyGE a ∧ A.IsStrictlyLE b) ∧
          (∀ i, Module.Finite Γ((toScheme B S hS).obj U, ⊤) (A.X i) ∧
            Module.Free Γ((toScheme B S hS).obj U, ⊤) (A.X i)) ∧
          ∃ (c : ((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧ ⟶ DerivedCategory.Q.obj A)
            (a : DerivedCategory.Q.obj A ⟶ N)
            (b : N ⟶ (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧)⟦(1 : ℤ)⟧),
            Triangle.mk c a b ∈ distTriang _ ∧
            ∃ (G : D B S hS Z) (_ : DbCoh Z G)
              (t : (pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧) ⟶ G)
              (cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A)),
              t ≫ cZ = (pullAffine p).map c ∧
              IsIso ((push p).map t) ∧
              cZ ≫ (pullAffine p).map a ≫
                (DerivedCategory.TStructure.t.truncGEπ (-n)).app ((pullAffine p).obj N) = 0) :
    (quotientPushTop p hU hp).IsEquivalence := by
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom p hU hp
  refine isEquivalence_quotientPush_of_exists_hom hU hp h
    (@isClosed_univ _ (pointTopology B S hS _)) fun N hN a₀ ↦ ?_
  obtain ⟨N', hN', ⟨e⟩⟩ := exists_iso_derivedAssociated hU hN.1
  obtain ⟨n, hn, M, A, ⟨a₁, b₁, hA₁, hA₂⟩, hA, c, a, b, hT, G, hG, t, cZ, hc, ht, hτ⟩ :=
    H N' hN' (-a₀)
  obtain ⟨Q, hQ, s, hs, hfac⟩ := exists_hom_dbCoh_and_exists_comp_eq hZ p
    ⟨A, a₁, b₁, hA₁, hA₂, fun i ↦ (hA i).1, fun i ↦ have := (hA i).2; inferInstance,
      ⟨Iso.refl _⟩⟩ hT hG hc ht hτ
  -- the comparison `Lp^*N ≅ Lp^*N'`
  let σ : (pull p).obj N ≅ (pullAffine p).obj N' := (pull p).mapIso e.symm
  refine ⟨Q, ⟨hQ, Set.subset_univ _⟩, σ.hom ≫ s,
    Functor.isIso_map_comp (push p) σ.hom s inferInstance hs, fun E hE g ↦ ?_⟩
  obtain ⟨α, hα⟩ := hfac E (DerivedCategory.TStructure.t.isGE_of_ge E (-n) a₀ (by lia))
    (σ.inv ≫ g)
  exact ⟨α, by rw [Category.assoc, hα, σ.hom_inv_id_assoc]⟩

/-- **Lemma 6.5** (`lem:ascent-criterion`), the case of a field.

Source statement: In particular, if $S$ is a field, then $\Phi_p$ is an equivalence. -/
@[paper Lan26m "lem:ascent-criterion" "(field)"]
theorem isEquivalence_quotientPushTop_of_isField (hU : IsNoetherianSpace (Affine.space U))
    (p : Z ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (hk : IsField Γ((toScheme B S hS).obj U, ⊤)) :
    (quotientPushTop p hU hp).IsEquivalence := by
  have hZ := BaseChange.isNoetherianSpace_of_isProperHom p hU hp
  refine isEquivalence_quotientPushTop_of_exists_triangle hU p hp h fun N hN m ↦ ?_
  obtain ⟨A, a, b, ha, hb, hA, ⟨e⟩⟩ := DCAG.Perfect.exists_iso_Q_obj_of_isField hk hN
  -- the triangle `0 ⟶ A ≅ N ⟶ 0`
  let M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) := ModuleCat.of _ PUnit
  have hM : IsZero (((DerivedCategory.singleFunctor _ 0).obj M)⟦m⟧) :=
    (shiftFunctor _ m).map_isZero ((DerivedCategory.singleFunctor _ 0).map_isZero
      (ModuleCat.isZero_of_subsingleton M))
  have hM' := isZero_pull_obj p ((Affine.derivedAssociated U).map_isZero hM)
  refine ⟨m, le_rfl, M, A, ⟨a, b, ha, hb⟩, hA, 0, e.inv, 0,
    isomorphic_distinguished _ (contractible_distinguished₁ N) _
      (Triangle.isoMk _ _ hM.isoZero e.symm (Iso.refl N)
        (hM.eq_of_src _ _) (by simp) (by simp)),
    _, (DbCoh Z).prop_of_isZero hM', 𝟙 _, (pullAffine p).map 0, Category.id_comp _,
    ((push p).mapIso (Iso.refl _)).isIso_hom, hM'.eq_of_src _ _⟩

end DCAG.DirectImageLocalization
