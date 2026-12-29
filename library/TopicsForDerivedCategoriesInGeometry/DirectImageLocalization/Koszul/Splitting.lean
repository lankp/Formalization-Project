/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
public import Preliminaries.MoreOnAlgebra.Koszul.Tensor.Basic
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Annihilation
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineModules
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace

/-!
# Koszul objects and complexes supported in a closed subset

Let `R` be the ring of global functions of an affine scheme, let `f : Y ⟶ Spec R` be a morphism from
a Noetherian algebraic space, let `x₁, …, x_q ∈ R`, and let `T` be the preimage of `V(x₁, …, x_q)`.
For `K_n = K(x₁ⁿ) ⊗^L ⋯ ⊗^L K(x_qⁿ)` and `C ∈ D^b_coh(Y)`, the complex `Lf^*K_n ⊗^L C` is bounded
coherent and supported in `T`.  If `C` is supported in `T`, then for all large `n` the morphism
`ι_C` is a split monomorphism and `π_C` is a split epimorphism.

## Main results

* `DCAG.DirectImageLocalization.dbCohSupported_koszul`: coherence and supports.
* `DCAG.DirectImageLocalization.exists_forall_isSplitMono_koszulι_and_isSplitEpi_koszulπ`:
  the splittings.
* `DCAG.DirectImageLocalization.exists_forall_splittings_and_factorizations`: morphisms from
  `C` factor through `π`, and morphisms to `C` factor through `ι`.

## References

* [Lan26m] P. Lank, Lemma 2.16.

## Tags

Koszul complex, algebraic space, support, split monomorphism
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.BaseChange

universe u

namespace DCAG.DirectImageLocalization

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

/-- The functor `Lf^*(-) ⊗^L C : D(R) ⥤ D(Y)`. -/
def pullAffineTensor (C : D B S hS Y) :
    DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ⥤ D B S hS Y :=
  pullAffine f ⋙ (tensor Y).flip.obj C

/-- The functor `Lf^*(-) ⊗^L C` commutes with shifts. -/
instance instCommShiftPullAffineTensor (C : D B S hS Y) : (pullAffineTensor f C).CommShift ℤ :=
  letI := Mates.monoidalD Y
  letI := commShift_smallEtaleDerivedModulePullback B S hS f
  inferInstanceAs (((Affine.derivedAssociated U ⋙ pull f) ⋙ tensorRight C).CommShift ℤ)

/-- The functor `Lf^*(-) ⊗^L C` is exact. -/
instance isTriangulated_pullAffineTensor (C : D B S hS Y) : (pullAffineTensor f C).IsTriangulated :=
  letI := Mates.monoidalD Y
  letI := commShift_smallEtaleDerivedModulePullback B S hS f
  haveI := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  inferInstanceAs (((Affine.derivedAssociated U ⋙ pull f) ⋙ tensorRight C).IsTriangulated)

/-- If the image of `Y` in `Spec R` does not meet `V(y)`, then multiplication by `y` is invertible
on the objects of `D_qc(Y)`, for `Y` quasi-compact. -/
theorem isIso_mulNatTrans_app_of_forall_notMem (hY : IsQuasiCompactSpace B S hS Y.1)
    {y : Γ((toScheme B S hS).obj U, ⊤)}
    (hy : ∀ p, ptsMap f p ∉ Affine.zeroLocusPoints U (Ideal.span {y})) {C : D B S hS Y}
    (hC : Dqc Y C) : IsIso ((mulNatTrans f y).app C) := by
  obtain ⟨V, φ, hV, hφ, hφ'⟩ := exists_isAffine_isEtale_isSurjective hY
  refine isIso_of_forall_isIso_pull_map (φ := fun _ : Unit ↦ φ) (fun _ ↦ hφ) (fun x ↦ ⟨(), hφ' x⟩)
    _ fun _ ↦ ?_
  rw [pull_map_mulNatTrans_app]
  obtain ⟨g, hg⟩ : ∃ g : V ⟶ U, φ ≫ f = schemeSpaceMap g :=
    ⟨yoneda.preimage (φ ≫ f).hom, ObjectProperty.hom_ext _ (yoneda.map_preimage _).symm⟩
  obtain ⟨_, h⟩ := (Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit V).1
  obtain ⟨N, ⟨e⟩⟩ := h.essSurj.mem_essImage ⟨_, dqc_pull φ C hC⟩
  rw [hg]
  refine (NatTrans.isIso_app_iff_of_iso _ ((ObjectProperty.ι _).mapIso e)).1
    ((mulNatTrans_app_derivedAssociated g _ _).2 (Affine.isUnit_of_zeroLocusPoints_eq_empty ?_))
  have h₁ := Affine.preimage_zeroLocusPoints g (Ideal.span {y})
  rw [Ideal.map_span, Set.image_singleton] at h₁
  refine h₁.symm.trans ?_
  rw [← hg]
  refine Set.eq_empty_iff_forall_notMem.2 fun p hp ↦ hy (ptsMap φ p)
    ((congrArg (· ∈ Affine.zeroLocusPoints U _) (ptsMap_comp_apply φ f p)).mp hp)

/-- For `y` among the `x_i` the pullbacks of `Lf^*K ⊗^L C` and of `Lf^*K' ⊗^L C`, with
`K = K(x₁) ⊗^L ⋯` and `K' = K(x₁)[-1] ⊗^L ⋯`, to the open subset where `y ≠ 0` are zero.  So the
two objects are supported in the preimage of `V(y)`. -/
private theorem supp_koszul_subset (hY : IsNoetherianSpace Y) {C : D B S hS Y} (hC : Dqc Y C)
    {x : List Γ((toScheme B S hS).obj U, ⊤)} {y : Γ((toScheme B S hS).obj U, ⊤)} (hy : y ∈ x) :
    supp Y ((pullAffineTensor f C).obj (DerivedCategory.Koszul.obj x)) ⊆
        ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y}) ∧
      supp Y ((pullAffineTensor f C).obj (DerivedCategory.Koszul.dualObj x)) ⊆
        ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y}) := by
  have hT : IsClosed (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y})) :=
    (Affine.isClosed_zeroLocusPoints _).preimage (continuous_pointsMap B S hS f.hom)
  let j := openPointsSubspaceHom B S hS _ _ hT.isOpen_compl
  have hj := Openness.isOpenImmersion_openPointsSubspaceHom _ hT.isOpen_compl
  have hr := Openness.range_ptsMap_openPointsSubspaceHom _ hT.isOpen_compl
  have h (A) : IsIso ((pullAffineTensor (j ≫ f) ((pull j).obj C)).map (y • 𝟙 A)) := by
    refine (tensor_map_pullAffine_smul_id_eq_zero_and_isIso (j ≫ f) _ y A).2
      ((isIso_mulNatTrans_app_iff _ _ _).1 (isIso_mulNatTrans_app_of_forall_notMem (j ≫ f)
        (Openness.isQuasiCompactSpace_openPointsSubspace _ hT.isOpen_compl hY) (fun p hp ↦ ?_)
        (dqc_pull j C hC)))
    exact (hr.subset ⟨p, rfl⟩ : ptsMap j p ∉ ptsMap f ⁻¹' _)
      ((congrArg (· ∈ Affine.zeroLocusPoints U _) (ptsMap_comp_apply j f p)).mp hp)
  obtain ⟨h₁, h₂⟩ := DerivedCategory.Koszul.isZero_map_obj_and_isZero_map_dualObj _ hy h
  obtain ⟨e, -⟩ := exists_iso_pull_tensor_pullAffine f j C
  exact ⟨(cohomologySupportedOn_iff_supp_subset Y _ _).1
      ((cohomologySupportedOn_iff_isZero_pull j hj hr _).2 (h₁.of_iso (e _))),
    (cohomologySupportedOn_iff_supp_subset Y _ _).1
      ((cohomologySupportedOn_iff_isZero_pull j hj hr _).2 (h₂.of_iso (e _)))⟩

/-- **Lemma 2.16** (`lem:koszul`), (1), first assertion: for `C ∈ D^b_coh(Y)` and `n ≥ 1` the
complexes `Lf^*K_n ⊗^L C` and `Lf^*K_n^∨ ⊗^L C` are bounded coherent and supported in the preimage
of `V(x₁, …, x_q)`.

Source statement: "Let $R$ be a Noetherian ring and $x_1, \ldots, x_q \in R$. Set
$T := V(x_1, \ldots, x_q) \subseteq \operatorname{Spec}(R)$. Suppose
$f\colon Y \to \operatorname{Spec}(R)$ is a morphism from a Noetherian algebraic space. [...] Pick
$B \in D^b_{\operatorname{coh}}(Y)$. Then the objects
$\mathbf{L}f^\ast K_n \otimes^{\mathbf{L}} B$ and
$\mathbf{L}f^\ast K_n^\vee \otimes^{\mathbf{L}} B$ lie in
$D^b_{\operatorname{coh},|f|^{-1}(T)}(Y)$ for every $n \geq 1$."

Here `K_n = K(x₁ⁿ) ⊗^L ⋯ ⊗^L K(x_qⁿ)` and `K_n^∨ = K(x₁ⁿ)[-1] ⊗^L ⋯ ⊗^L K(x_qⁿ)[-1]` are formed with
the derived tensor product of `D(R)`; `K_n` is represented by the Koszul complex of `x₁ⁿ, …, x_qⁿ`
(`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The ring `R` need not be Noetherian. -/
@[paper Lan26m "lem:koszul-split" "(coherence and supports)"]
theorem dbCohSupported_koszul (hY : IsNoetherianSpace Y) {C : D B S hS Y} (hC : DbCoh Y C)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {n : ℕ} (hn : 1 ≤ n) :
    DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.obj (x.map (· ^ n))))).obj C) ∧
      DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.dualObj (x.map (· ^ n))))).obj C) := by
  have := isTriangulated_dbCoh Y
  have := isClosedUnderIsomorphisms_dbCoh Y
  have h := DerivedCategory.Koszul.prop_map_obj_and_prop_map_dualObj (pullAffineTensor f C)
    (DbCoh Y) ((DbCoh Y).prop_of_iso ((tensorPullAffineUnitIso f).app C).symm hC) (x.map (· ^ n))
  have hx {y} (hy : y ∈ x) : y ^ n ∈ x.map (· ^ n) := List.mem_map_of_mem hy
  refine ⟨⟨h.1, fun p hp ↦ ?_⟩, h.2, fun p hp ↦ ?_⟩
  · exact (Affine.mem_zeroLocusPoints_span_iff _ _).2 fun y hy ↦
      (Affine.zeroLocusPoints_span_pow y (by lia)).subset
        ((supp_koszul_subset f hY hC.1.2 (hx hy)).1 hp)
  · exact (Affine.mem_zeroLocusPoints_span_iff _ _).2 fun y hy ↦
      (Affine.zeroLocusPoints_span_pow y (by lia)).subset
        ((supp_koszul_subset f hY hC.1.2 (hx hy)).2 hp)

private theorem isSplitMono_iso_comp {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} (e : X ≅ Y) (a : Y ⟶ Z)
    (_ : IsSplitMono a) : IsSplitMono (e.hom ≫ a) := inferInstance

private theorem isSplitEpi_comp_iso {𝒞 : Type*} [Category 𝒞] {X Y Z : 𝒞} (a : X ⟶ Y) (e : Y ≅ Z)
    (_ : IsSplitEpi a) : IsSplitEpi (a ≫ e.hom) := inferInstance

/-- If multiplication by each `x_i` vanishes on `C`, then `ι_C` is a split monomorphism and `π_C` is
a split epimorphism. -/
theorem isSplitMono_koszulι_app_and_isSplitEpi_koszulπ_app
    {x : List Γ((toScheme B S hS).obj U, ⊤)} {C : D B S hS Y}
    (h : ∀ y ∈ x, (mulNatTrans f y).app C = 0) :
    IsSplitMono ((koszulι f x).app C) ∧ IsSplitEpi ((koszulπ f x).app C) := by
  obtain ⟨_, _⟩ := DerivedCategory.Koszul.isSplitMono_map_ι_and_isSplitEpi_map_π
    (F := pullAffineTensor f C) (x := x) fun y hy A ↦
      (tensor_map_pullAffine_smul_id_eq_zero_and_isIso f C y A).1
        ((mulNatTrans_app_eq_zero_iff f y C).1 (h y hy))
  exact ⟨isSplitMono_iso_comp ((tensorPullAffineUnitIso f).symm.app C) _ ‹_›,
    isSplitEpi_comp_iso _ ((tensorPullAffineUnitIso f).app C) ‹_›⟩

/-- **Lemma 2.16** (`lem:koszul`), (1), second assertion: if `C ∈ D^b_coh(Y)` is supported in the
preimage of `V(x₁, …, x_q)`, then for all large `n` the morphism `ι_C : C ⟶ Lf^*K_n ⊗^L C` is a
split monomorphism and `π_C : Lf^*K_n^∨ ⊗^L C ⟶ C` is a split epimorphism.

Source statement: "Moreover, if $B$ is supported in $|f|^{-1}(T)$, then there exists an integer
$n_0$ such that, for all $n \geq n_0$, the morphism $\iota_B\colon B \to \mathbf{L}f^\ast K_n
\otimes^{\mathbf{L}} B$ is a split monomorphism and $\pi_B\colon \mathbf{L}f^\ast K_n^\vee
\otimes^{\mathbf{L}} B \to B$ is a split epimorphism."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The ring `R`
need not be Noetherian. -/
@[paper Lan26m "lem:koszul-split" "(splittings)"]
theorem exists_forall_isSplitMono_koszulι_and_isSplitEpi_koszulπ (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
      IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C) := by
  classical
  have h (y : {y // y ∈ x}) := exists_forall_mulNatTrans_pow_app_eq_zero f hY
    (Ideal.span {y | y ∈ x}) (Ideal.subset_span y.2) hC
  choose m hm using h
  refine ⟨x.attach.toFinset.sup m, fun n hn ↦
    isSplitMono_koszulι_app_and_isSplitEpi_koszulπ_app f fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  exact hm ⟨y, hy⟩ n ((Finset.le_sup (by simp)).trans hn)

/-- Let `ι_C` be a split monomorphism and `π_C` a split epimorphism.  Then for every `E ∈ D(Y)` each
morphism `C ⟶ E` factors through `π_E` and each morphism `E ⟶ C` factors through `ι_E`. -/
theorem exists_eq_comp_koszulπ_and_exists_eq_koszulι_comp
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hι : IsSplitMono ((koszulι f x).app C)) (hπ : IsSplitEpi ((koszulπ f x).app C))
    (E : D B S hS Y) :
    (∀ u : C ⟶ E, ∃ v, u = v ≫ (koszulπ f x).app E) ∧
      ∀ u : E ⟶ C, ∃ v, u = (koszulι f x).app E ≫ v := by
  refine ⟨fun u ↦ ⟨section_ ((koszulπ f x).app C) ≫ ((tensor Y).obj _).map u, ?_⟩,
    fun u ↦ ⟨((tensor Y).obj _).map u ≫ retraction ((koszulι f x).app C), ?_⟩⟩
  · rw [Category.assoc]
    exact ((congrArg (section_ ((koszulπ f x).app C) ≫ ·) ((koszulπ f x).naturality u)).trans
      (IsSplitEpi.id_assoc _ _)).symm
  · rw [← Category.assoc]
    exact ((congrArg (· ≫ retraction ((koszulι f x).app C)) ((koszulι f x).naturality u)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (IsSplitMono.id _)).trans
        (Category.comp_id _)))).symm

/-- **Lemma 2.16** (`lem:koszul`), (2): let `C ∈ D^b_coh(Y)` be supported in the preimage of
`V(x₁, …, x_q)`.  There is `n₀` such that for all `n ≥ n₀` the splittings of (1) hold, and for every
`E ∈ D(Y)` each morphism `C ⟶ E` factors through `π_E` and each morphism `E ⟶ C` through `ι_E`.

Source statement: "Let $B \in D^b_{\operatorname{coh}}(Y)$ be supported in $|f|^{-1}(T)$ and $n_0$
as in \eqref{lem:koszul-split}. Pick $C \in D(Y)$ and $n \geq n_0$. Then every morphism $B \to C$
factors through $\pi_C$, and every morphism $C \to B$ factors through $\iota_C$."

Here `K_n` and `K_n^∨` are formed with the derived tensor product of `D(R)`; `K_n` is represented by
the Koszul complex (`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`).  The
factorizations hold for each `n` for which the splittings hold
(`DCAG.DirectImageLocalization.exists_eq_comp_koszulπ_and_exists_eq_koszulι_comp`).  The
ring `R` need not be Noetherian. -/
@[paper Lan26m "lem:koszul-factor"]
theorem exists_forall_splittings_and_factorizations (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
        IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C)) ∧
      ∀ E : D B S hS Y, (∀ u : C ⟶ E, ∃ v, u = v ≫ (koszulπ f (x.map (· ^ n))).app E) ∧
        ∀ u : E ⟶ C, ∃ v, u = (koszulι f (x.map (· ^ n))).app E ≫ v := by
  obtain ⟨n₀, h⟩ := exists_forall_isSplitMono_koszulι_and_isSplitEpi_koszulπ f hY x hC
  exact ⟨n₀, fun n hn ↦ ⟨h n hn, fun E ↦ exists_eq_comp_koszulπ_and_exists_eq_koszulι_comp f _
    (h n hn).1 (h n hn).2 E⟩⟩

end DCAG.DirectImageLocalization
