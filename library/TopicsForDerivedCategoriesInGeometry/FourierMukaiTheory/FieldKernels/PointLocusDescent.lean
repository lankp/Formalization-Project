/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.FieldDescent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphDescent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusIso
import Preliminaries.SheavesOfModules.PullbackInvertible.RingedSpace
import SchemeTheory.PropertiesOfSchemes.Noetherian
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeNoetherianBaseChange

/-!
# Descent of the isomorphism between the loci of finite fibres

Let $Y_1$ and $Y_2$ be proper schemes over a field $k$, let $E$ be the kernel of an equivalence and
let $K$ be an algebraically closed extension field of $k$. Suppose that the base change of the open
subscheme $U_1$ of $Y_1$ to $K$ is connected. Then the isomorphism between the base changes of $U_1$
and $U_2$ to $K$ comes from an isomorphism $\phi \colon U_1 \to U_2$ over $k$, and $E$ is on
$U_1 \times_k Y_2$ a shift of the direct image of an invertible sheaf along the graph of $\phi$.

## Main results

* `DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus_of_baseChange`

## Tags

Fourier–Mukai transform, faithfully flat descent
-/

public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.CompleteIntersection
open DCAG.IntegralTransform DCAG.Toric

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section Isomorphism

variable {A B C D : Scheme.{u}} {v : A ⟶ B} {c : C ⟶ D} [IsIso v] [IsIso c] {γ : B ⟶ D} {γ' : A ⟶ C}

/-- Base change of a derived direct image along an isomorphism. -/
theorem nonempty_derivedPullback_derivedPushforward_iso (w : γ' ≫ c = v ≫ γ)
    (M : DerivedCategory B.Modules) :
    Nonempty ((derivedPullback c).obj ((derivedPushforward γ).obj M) ≅
      (derivedPushforward γ').obj ((derivedPullback v).obj M)) :=
  ⟨(derivedPullback c).mapIso
    ((derivedPushforward γ).mapIso ((Scheme.Modules.derivedUnitIso v).app M) ≪≫
      (Scheme.Modules.derivedPushforwardFactorIso v γ _ rfl).app _ ≪≫
      ((Scheme.Modules.derivedPushforwardFactorIso γ' c _ w).app ((derivedPullback v).obj M)).symm)
        ≪≫
    (Scheme.Modules.derivedCounitIso c).app _⟩

/-- The derived pullback of a shifted module along an isomorphism. -/
theorem nonempty_derivedPullback_inDegreeZero_shift_iso (v : A ⟶ B) [IsIso v] (L : B.Modules)
    (m : ℤ) : Nonempty ((derivedPullback v).obj ((inDegreeZero L)⟦m⟧) ≅
      (inDegreeZero ((Scheme.Modules.pullback v).obj L))⟦m⟧) :=
  ⟨(Scheme.Modules.derivedPullbackIsoMapDerivedCategoryRestrict v).app _ ≪≫
    ((Scheme.Modules.restrictFunctor v).mapDerivedCategory.commShiftIso m).app _ ≪≫
    (shiftFunctor _ m).mapIso
      (((Scheme.Modules.restrictFunctor v).mapDerivedCategorySingleFunctor 0).app L ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback v).app L))⟩

end Isomorphism

namespace IsPartnerKernel

/-- The isomorphism between the loci $U_1$ and $U_2$ of `IsPartnerKernel.exists_iso_pointLocus` when
$U_1$ is connected, for open subschemes $V_1$ and $V_2$ equal to these loci. -/
theorem exists_iso_of_pointLocus_eq {K : Type u} [Field K] [IsAlgClosed K] {Y₁ Y₂ : Scheme.{u}}
    {f₁ : Y₁ ⟶ Spec (.of K)} {f₂ : Y₂ ⟶ Spec (.of K)} [IsProper f₁] [IsProper f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
    {V₁ : Y₁.Opens} {V₂ : Y₂.Opens} (h₁ : hE.pointLocusFst = V₁) (h₂ : hE.pointLocusSnd = V₂)
    [PreconnectedSpace V₁] [Nonempty V₁] :
    ∃ (φ : overOpen (Z := Over.mk f₁) V₁ ≅ overOpen (Z := Over.mk f₂) V₂)
      (w : (φ.hom.left ≫ V₂.ι) ≫ f₂ = V₁.ι ≫ f₁) (L : V₁.toScheme.Modules) (m : ℤ),
      DCAG.SheafOfModules.IsInvertible V₁.toScheme.presheaf V₁.toScheme.ringCatSheaf.2
        L ∧
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ V₁.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := V₁.ι ≫ f₁) (g := f₂) (𝟙 _) (φ.hom.left ≫ V₂.ι)
          (by simp [w]))).obj ((inDegreeZero L)⟦m⟧)) ∧
      ∀ y : V₁.toScheme, IsClosed ({y} : Set V₁.toScheme) →
        Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (V₁.ι y)) ≅
          (skyscraperObj Y₂ (V₂.ι (φ.hom.left y)))⟦m⟧) := by
  subst h₁ h₂
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K f₁
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K f₂
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact K (pullback.fst f₁ f₂ ≫ f₁)
  obtain ⟨φ, w, L, s, hL, ⟨e⟩, hs, -, -⟩ := hE.exists_iso_pointLocus
  let m := s (Classical.arbitrary _)
  have hm (y) : s y = m := s.isLocallyConstant.apply_eq_of_preconnectedSpace _ _
  obtain ⟨e'⟩ := Scheme.Modules.nonempty_locallyConstantShift_iso_of_forall_eq L s hm
  exact ⟨Over.isoMk φ ((Category.assoc _ _ _).symm.trans w), w, L, m, hL,
    ⟨e ≪≫ (derivedPushforward _).mapIso e'⟩, fun y hy ↦ hm y ▸ hs y hy⟩

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] {Y₁ Y₂ : Scheme.{u}}
  {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

omit [IsProper f₁] [IsProper f₂] in
/-- Let $U$ be an open subscheme of $Y_1$. If the restriction of the base change of $E$ to $U_K
\times_K (Y_2)_K$ is the direct image of $M$ along the graph of $h \colon U_K \to (Y_2)_K$, then the
base change of the restriction of $E$ to $U \times_k Y_2$ is the direct image of $M$ along the graph
of $h$, for the identification of the two base changes of $U$. -/
theorem nonempty_derivedPullback_restrict_iso (U : Y₁.Opens)
    {h : (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U).toScheme ⟶ pullback f₂ (fieldExtensionMap k K)}
    (w : h ≫ pullback.snd f₂ (fieldExtensionMap k K) =
      (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U).ι ≫ pullback.snd f₁ (fieldExtensionMap k K))
    {M : DerivedCategory (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U).toScheme.Modules}
    (e : (derivedPullback (baseChangeInclusion (pullback.snd f₁ (fieldExtensionMap k K))
        (pullback.snd f₂ (fieldExtensionMap k K)) (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U).ι)).obj
          ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E) ≅
      (derivedPushforward (pullback.lift (𝟙 _) h (by simp [w]))).obj M) :
    Nonempty ((derivedPullback (productBaseChangeProj K (U.ι ≫ f₁) f₂)).obj
        ((derivedPullback (baseChangeInclusion f₁ f₂ U.ι)).obj E) ≅
      (derivedPushforward (pullback.lift (𝟙 _)
        ((fieldExtensionOverOpenIso K (Z := Over.mk f₁) U).hom.left ≫ h) (by
          simpa using ((fieldExtensionOverOpenIso K (Z := Over.mk f₁) U).hom.left ≫= w).trans
            (Over.w (fieldExtensionOverOpenIso K (Z := Over.mk f₁) U).hom) |>.symm))).obj
        ((derivedPullback (fieldExtensionOverOpenIso K (Z := Over.mk f₁) U).hom.left).obj M)) := by
  let u := fieldExtensionOverOpenIso K (Z := Over.mk f₁) U
  have : IsIso u.hom.left := inferInstanceAs (IsIso ((Over.forget _).map u.hom))
  have hu : u.hom.left ≫ Scheme.Opens.ι _ ≫ pullback.snd f₁ _ = pullback.snd (U.ι ≫ f₁) _ :=
    Over.w u.hom
  have hu' : u.hom.left ≫ Scheme.Opens.ι _ ≫ pullback.fst f₁ _ = pullback.fst (U.ι ≫ f₁) _ ≫
      U.ι := by
    have := congrArg (·.left) (fieldExtensionOverOpenIso_hom_comp_overOpenι K (Z := Over.mk f₁) U)
    exact (reassoc_of% this) _ |>.trans (fieldExtension_map_left_comp_proj K _)
  let c : pullback (pullback.snd (U.ι ≫ f₁) (fieldExtensionMap k K))
        (pullback.snd f₂ (fieldExtensionMap k K)) ⟶
      pullback ((fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U).ι ≫
        pullback.snd f₁ (fieldExtensionMap k K)) (pullback.snd f₂ (fieldExtensionMap k K)) :=
    pullback.map _ _ _ _ u.hom.left (𝟙 _) (𝟙 _) (by simp [hu]) (by simp)
  have hc : productBaseChangeProj K (U.ι ≫ f₁) f₂ ≫ baseChangeInclusion f₁ f₂ U.ι =
      c ≫ baseChangeInclusion _ _ _ ≫ productBaseChangeProj K f₁ f₂ := by
    apply pullback.hom_ext <;> simp [c, hu']
  have hγ : pullback.lift (𝟙 _) (u.hom.left ≫ h) (by
        simpa [hu] using (u.hom.left ≫= w).symm) ≫ c =
      u.hom.left ≫ pullback.lift (𝟙 _) h (by simp [w]) := by
    apply pullback.hom_ext <;> simp [c]
  obtain ⟨e₁⟩ := nonempty_derivedPullback_derivedPushforward_iso hγ M
  exact ⟨(Scheme.Modules.derivedPullbackFactorIso _ _ _ hc).app E ≪≫
    ((Scheme.Modules.derivedPullbackFactorIso c _ _ rfl).app E).symm ≪≫
    (derivedPullback c).mapIso (((Scheme.Modules.derivedPullbackFactorIso _ _ _ rfl).app E).symm ≪≫
      e) ≪≫ e₁⟩

include hE in
/-- The restriction of a partner kernel to $U \times_k Y_2$, for $U$ open in $Y_1$, is bounded with
coherent cohomology. -/
theorem boundedCoherentDerived_restrict {U : Y₁.Opens} :
    boundedCoherentDerived _ ((derivedPullback (baseChangeInclusion f₁ f₂ U.ι)).obj E) := by
  have : Flat (baseChangeInclusion f₁ f₂ U.ι) :=
    MorphismProperty.of_isPullback (isPullback_baseChangeInclusion f₁ f₂ U.ι).flip inferInstance
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k f₁
  have := DCAG.Duality.isNoetherian_of_isOpenImmersion U.ι
  have := Scheme.isNoetherian_of_locallyOfFiniteType_of_quasiCompact k
    (pullback.fst (U.ι ≫ f₁) f₂ ≫ U.ι ≫ f₁)
  exact boundedCoherentDerived_derivedPullback_of_flat _ hE.mem_boundedCoherentDerived

/-- The composition $g$ of the isomorphism of the loci over $K$ with the inclusion into the base
change of $Y_2$ is defined over $k$, and $E$ is on $U_1 \times_k Y_2$ a shift of the direct image of
an invertible sheaf along the graph of $g$. -/
theorem exists_graph_of_baseChange [IsAlgClosed K]
    [PreconnectedSpace (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst)]
    [Nonempty (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst)] :
    ∃ (φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
        overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd))
      (g : hE.pointLocusFst.toScheme ⟶ Y₂) (w : g ≫ f₂ = hE.pointLocusFst.ι ≫ f₁)
      (L : hE.pointLocusFst.toScheme.Modules) (m : ℤ),
      (fieldExtensionOverOpenIso K (Z := Over.mk f₁) hE.pointLocusFst).hom ≫ φ'.hom ≫ overOpenι _ =
        (fieldExtension K).map (Over.homMk g w :
          overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶ Over.mk f₂) ∧
      DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L ∧
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _) g
          (by simp [w]))).obj ((inDegreeZero L)⟦m⟧)) ∧
      ∀ y : (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst).toScheme,
        IsClosed ({y} : Set _) → Nonempty ((fourierMukai (pullback.snd f₁ (fieldExtensionMap k K))
          (pullback.snd f₂ (fieldExtensionMap k K))
            ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E)).obj
              (skyscraperObj _ (Scheme.Opens.ι _ y)) ≅
          (skyscraperObj _ (Scheme.Opens.ι _ (φ'.hom.left y)))⟦m⟧) := by
  let U₁ := hE.pointLocusFst
  obtain ⟨φ', w', L', m, hL', ⟨e⟩, hs⟩ := (hE.baseChange K).exists_iso_of_pointLocus_eq
    (V₁ := fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ U₁)
    (hE.pointLocusFst_baseChange K) (hE.pointLocusSnd_baseChange K)
  let u := fieldExtensionOverOpenIso K (Z := Over.mk f₁) U₁
  have : IsIso u.hom.left := inferInstanceAs (IsIso ((Over.forget _).map u.hom))
  have hu : u.hom.left ≫ Scheme.Opens.ι _ ≫ pullback.snd f₁ _ = pullback.snd (U₁.ι ≫ f₁) _ :=
    Over.w u.hom
  obtain ⟨e₁⟩ := nonempty_derivedPullback_restrict_iso K U₁ w' e
  obtain ⟨e₂⟩ := nonempty_derivedPullback_inDegreeZero_shift_iso u.hom.left L' m
  obtain ⟨g, w, L, hg, hL, ⟨e₄⟩⟩ := exists_iso_pushforward_graph_of_baseChange (k' := K)
    (U₁.ι ≫ f₁) f₂ _ hE.boundedCoherentDerived_restrict
    (u.hom.left ≫ φ'.hom.left ≫ Scheme.Opens.ι _) (by simpa [hu] using u.hom.left ≫= w') _
    (DCAG.RingedSpace.algebraicGeometryIsInvertible_modulePullback u.hom.left.toLRSHom.toShHom L')
    m ⟨e₁ ≪≫ (derivedPushforward _).mapIso e₂⟩
  refine ⟨φ', g, w, L, m, ?_, hL, ⟨e₄⟩, hs⟩
  rw [fieldExtension_hom_ext_iff, fieldExtension_map_left_comp_proj]
  exact (congrArg (· ≫ pullback.fst f₂ _) hg.symm).trans (pullback.lift_fst _ _ _)

/-- If `g ∘ p` is a surjection onto the preimage of `s` under `q`, followed by `q`, and `p` and `q`
are surjective, then the range of `g` is `s`. -/
private lemma range_eq_of_comp_eq {A A' C C' : Type*} {g : A → C} {p : A' → A} {q : C' → C}
    {s : Set C} (hp : Function.Surjective p) (hq : Function.Surjective q) {e : A' → q ⁻¹' s}
    (he : Function.Surjective e) (h : ∀ x, g (p x) = q (e x).1) : Set.range g = s := by
  refine subset_antisymm ?_ fun z hz ↦ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := hp x
    exact (h x).symm ▸ (e x).2
  · obtain ⟨z, rfl⟩ := hq z
    obtain ⟨x, hx⟩ := he ⟨z, hz⟩
    exact ⟨_, (h x).trans (congrArg _ (congrArg Subtype.val hx))⟩

/-- **The isomorphism $U_1 \cong U_2$ over $k$.** Let $K$ be an algebraically closed extension field
of $k$ over which $U_1$ is nonempty and connected. There are an isomorphism
$\phi \colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$ and an integer $m$
such that the restriction of $E$ to $U_1 \times_k Y_2$ is the direct image of $\mathcal{L}[m]$ along
the graph of $\phi$. The base change of $\phi$ to $K$ is the isomorphism $\phi'$ between the loci of
the base change $E_K$ of $E$, with $\Phi_{E_K}(\mathcal{O}_y) \cong \mathcal{O}_{\phi'(y)}[m]$ for
every closed point $y$. -/
theorem exists_iso_pointLocus_of_baseChange [IsAlgClosed K]
    [PreconnectedSpace (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst)]
    [Nonempty (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst)] :
    ∃ (φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ≅
        overOpen (Z := Over.mk f₂) hE.pointLocusSnd)
      (φ' : overOpen (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst) ≅
        overOpen (fieldExtensionProj K (Over.mk f₂) ⁻¹ᵁ hE.pointLocusSnd))
      (L : hE.pointLocusFst.toScheme.Modules) (m : ℤ),
      IsBaseChangeOf K φ.hom φ'.hom ∧
      DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L ∧
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd).left
            ((Category.id_comp _).trans
              (Over.w (φ.hom ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd)).symm))).obj
          ((inDegreeZero L)⟦m⟧)) ∧
      ∀ y : (fieldExtensionProj K (Over.mk f₁) ⁻¹ᵁ hE.pointLocusFst).toScheme,
        IsClosed ({y} : Set _) → Nonempty ((fourierMukai (pullback.snd f₁ (fieldExtensionMap k K))
          (pullback.snd f₂ (fieldExtensionMap k K))
            ((derivedPullback (productBaseChangeProj K f₁ f₂)).obj E)).obj
              (skyscraperObj _ (Scheme.Opens.ι _ y)) ≅
          (skyscraperObj _ (Scheme.Opens.ι _ (φ'.hom.left y)))⟦m⟧) := by
  obtain ⟨φ', g, w, L, m, hg, hL, he, hs⟩ := hE.exists_graph_of_baseChange K
  let u₁ := fieldExtensionOverOpenIso K (Z := Over.mk f₁) hE.pointLocusFst
  let u₂ := fieldExtensionOverOpenIso K (Z := Over.mk f₂) hE.pointLocusSnd
  have hr : Set.range g = Set.range hE.pointLocusSnd.ι := by
    -- `φ(U₁) = φ(t₁(U₁')) = t₂(φ'(U₁')) = U₂`
    have h := (fieldExtension_map_left_comp_proj K _).symm.trans (congrArg (·.left ≫ _) hg.symm)
    have h' (x') : g (fieldExtensionProj K (overOpen (Z := Over.mk f₁) hE.pointLocusFst) x') =
        fieldExtensionProj K (Over.mk f₂) ((u₁ ≪≫ φ').hom.left x').1 := congr($h x')
    have : IsIso (u₁ ≪≫ φ').hom.left :=
      inferInstanceAs (IsIso ((Over.forget _).map (u₁ ≪≫ φ').hom))
    rw [Scheme.Opens.range_ι]
    exact range_eq_of_comp_eq (fieldExtensionProj K
      (overOpen (Z := Over.mk f₁) hE.pointLocusFst)).surjective
        (fieldExtensionProj K (Over.mk f₂)).surjective ((u₁ ≪≫ φ').hom.left).surjective h'
  let φ : overOpen (Z := Over.mk f₁) hE.pointLocusFst ⟶
      overOpen (Z := Over.mk f₂) hE.pointLocusSnd :=
    Over.homMk (IsOpenImmersion.lift _ g hr.subset)
      ((IsOpenImmersion.lift_fac_assoc hE.pointLocusSnd.ι g hr.subset f₂).trans w)
  have hφ : φ ≫ overOpenι (Z := Over.mk f₂) hE.pointLocusSnd = Over.homMk g w :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hφ' : u₁.hom ≫ φ'.hom = (fieldExtension K).map φ ≫ u₂.hom := by
    rw [← cancel_mono (overOpenι _), Category.assoc, Category.assoc, hg,
      fieldExtensionOverOpenIso_hom_comp_overOpenι, ← Functor.map_comp, hφ]
  have : IsIso ((fieldExtension K).map φ) :=
    (Iso.eq_comp_inv u₂).2 hφ'.symm ▸ inferInstance
  have : IsIso φ := isIso_of_isIso_fieldExtension_map K φ
  refine ⟨asIso φ, φ', L, m, (isBaseChangeOf_iff K _ _).2 hφ', hL, ?_, hs⟩
  simpa only [asIso_hom, hφ, Over.homMk_left] using he

end IsPartnerKernel

end DCAG.FieldKernels
