/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ClosedImmersionFunctions
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus

/-!
# The isomorphism between the loci of points

Let $Y_1$ and $Y_2$ be proper schemes over an algebraically closed field $k$ which are
Fourier–Mukai partners given by $E$, and let $U_i \subseteq Y_i$ be the open subscheme of the points
over which $\operatorname{Supp}(E)$ has finite fibre.  There is an isomorphism
$\phi \colon U_1 \to U_2$ over $k$ such that the restriction of $E$ to $U_1 \times_k Y_2$ is the
direct image of $\mathcal{L}[\varsigma]$ along the graph of $\phi$, for an invertible sheaf
$\mathcal{L}$ and a locally constant function $\varsigma$.

## Main results

* `DCAG.FieldKernels.ker_le_ker_of_relativeDual_iso`: the ideals of two closed subschemes on
  which $E$ and its relative dual are shifted invertible sheaves.
* `DCAG.FieldKernels.IsPartnerKernel.exists_graph`: the morphism $U_1 \to U_2$.
* `DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus`: the isomorphism, its action on
  the structure sheaves of closed points, and the support of $E$ over $U_1$ and $U_2$.

## References

* [Stacks, Tags 01KS, 08IB, 08DL]
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open AlgebraicGeometry CategoryTheory Limits
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.Duality hiding derivedPullback derivedPushforward
open DCAG.KunnethLowDegree (flat_of_spec_field)
open DCAG.Cohomology.DerivedBaseChange
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)
open DCAG.CompleteIntersection

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section OpenImmersion

variable {P V W Z : Scheme.{u}} (c : V ⟶ P) (t : W ⟶ V) [IsOpenImmersion t] (h : Z ⟶ V)
  (h' : Z ⟶ W)

/-- The restriction to an open subscheme $W$ of the derived direct image along a morphism $h$ with
image in $W$ is the derived direct image along the morphism to $W$ ([Stacks, Tag 08IB]). -/
def derivedPushforwardRestrictOpenIso (w : h' ≫ t = h) (M : DerivedCategory Z.Modules) :
    (derivedPullback t).obj ((derivedPushforward h).obj M) ≅ (derivedPushforward h').obj M :=
  have sq : IsPullback (𝟙 Z) h' h t := by
    simpa [w] using (IsPullback.of_vert_isIso (fst := h') (snd := 𝟙 Z) (f := 𝟙 W) (g := h')
      ⟨by simp⟩).flip.paste_vert (IsKernelPair.id_of_mono t)
  (derivedPushforwardRestrictIsoCanonical _ _ _ _
      (isPullback_toShHom_of_isOpenImmersion _ _ _ _ sq)).app M ≪≫
    (derivedPushforward h').mapIso ((AlgebraicGeometry.derivedPullbackIdIso Z).app M)

/-- If the restriction of $E$ to $V$ is the direct image along $h$, then so is its restriction to
an open subscheme $W$ of $V$ which contains the image of $h$. -/
def derivedPullbackIsoOfOpenImmersion {c' : W ⟶ P} (hc : t ≫ c = c') (w : h' ≫ t = h)
    {E : DerivedCategory P.Modules} {M : DerivedCategory Z.Modules}
    (e : (derivedPullback c).obj E ≅ (derivedPushforward h).obj M) : (derivedPullback c').obj E ≅
      (derivedPushforward h').obj M :=
  ((Scheme.Modules.derivedPullbackFactorIso t c c' hc).app E).symm ≪≫
    (derivedPullback t).mapIso e ≪≫
    derivedPushforwardRestrictOpenIso t h h' w M

/-- If the restriction of $E$ to an open subscheme $V$ is the direct image of
$\mathcal{L}[\varsigma]$ along a closed immersion $h$, then $\operatorname{Supp}(E) \cap V$ is the
image of $h$. -/
theorem derivedSupp_inter_range_eq [IsOpenImmersion c] [IsClosedImmersion h]
    {E : DerivedCategory P.Modules} (L : Z.Modules)
    [DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
      (s : LocallyConstant Z ℤ)
    (e : (derivedPullback c).obj E ≅
      (derivedPushforward h).obj (Scheme.Modules.locallyConstantShift L s)) :
    Scheme.Modules.derivedSupp E ∩ Set.range c = Set.range (h ≫ c) := by
  rw [← Set.image_preimage_eq_inter_range, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    ← Set.image_univ, ← Scheme.Modules.derivedSupp_locallyConstantShift L s]
  exact congrArg _ (((Scheme.Modules.derivedSupp_derivedPullback_of_isOpenImmersion c E).symm.trans
    (Scheme.Modules.derivedSupp_eq_of_iso e)).trans
      (Scheme.Modules.derivedSupp_derivedPushforward_of_isClosedImmersion h _))

end OpenImmersion

/-- The graph of a morphism to a separated scheme is a closed immersion ([Stacks, Tag 01KS]). -/
theorem isClosedImmersion_lift_id {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    [IsSeparated b] (g : X ⟶ Y) (w : 𝟙 X ≫ a = g ≫ b) :
    IsClosedImmersion (pullback.lift (𝟙 X) g w) := by
  have : IsClosedImmersion (pullback.lift (𝟙 X) g w ≫ pullback.fst a b) := by
    rw [pullback.lift_fst]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.fst a b)

/-- The transpose of the graph of a morphism to a separated scheme is a closed immersion. -/
theorem isClosedImmersion_lift_id_right {S X Y : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
    [IsSeparated a] (g : Y ⟶ X) (w : g ≫ a = 𝟙 Y ≫ b) :
    IsClosedImmersion (pullback.lift g (𝟙 Y) w) := by
  have : IsClosedImmersion (pullback.lift g (𝟙 Y) w ≫ pullback.snd a b) := by
    rw [pullback.lift_snd]
    infer_instance
  exact IsClosedImmersion.of_comp _ (pullback.snd a b)

/-- If the restriction of $E$ to $U \times_k Y_2$ is the direct image of a shifted invertible sheaf
along the graph of $g \colon U \to Y_2$, then $\operatorname{Supp}(E) \cap p_1^{-1}(U)$ is the
graph of $g$. -/
theorem derivedSupp_inter_preimage_fst_eq_range {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)} [IsSeparated f₂]
    {E : DerivedCategory (pullback f₁ f₂).Modules} {U : Y₁.Opens}
    (g : U.toScheme ⟶ Y₂) (w : U.ι ≫ f₁ = g ≫ f₂) (w' : 𝟙 _ ≫ U.ι ≫ f₁ = g ≫ f₂)
    (L : U.toScheme.Modules)
    [DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2 L]
    (s : LocallyConstant U.toScheme ℤ)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ U.ι)).obj E ≅
      (derivedPushforward (pullback.lift (𝟙 _) g w')).obj
        (Scheme.Modules.locallyConstantShift L s)) :
    Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' U =
      Set.range (pullback.lift U.ι g w) := by
  have := isClosedImmersion_lift_id (U.ι ≫ f₁) f₂ g w'
  have h := derivedSupp_inter_range_eq (baseChangeInclusion f₁ f₂ U.ι) _ L s e
  rw [range_baseChangeInclusion, Scheme.Opens.range_ι] at h
  have hg : pullback.lift (𝟙 _) g w' ≫ baseChangeInclusion f₁ f₂ U.ι = pullback.lift U.ι g w := by
    apply pullback.hom_ext <;> simp
  rw [h, hg]

/-- **A function which acts as zero on $A$ acts as zero on
$\mathbf{R}\mathcal{H}om(A, q^\times\mathcal{O}_Y)$**, over every open subscheme $U$ of an open
subscheme $W$ of $X$ ([Stacks, Tag 08DL]). -/
theorem isAnnihilatedByFunction_relativeDual {X Y W : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] (q : X ⟶ Y) (j : W ⟶ X)
    [IsOpenImmersion j] {A : DerivedCategory X.Modules} (hA : boundedCoherentDerived _ A)
    {U : W.Opens} {c : Γ(U.toScheme, ⊤)}
    (h : Scheme.Modules.IsAnnihilatedByFunction c
      ((derivedPullback U.ι).obj ((derivedPullback j).obj A))) :
    Scheme.Modules.IsAnnihilatedByFunction c
      ((derivedPullback U.ι).obj ((derivedPullback j).obj (q.relativeDual A))) := by
  let p := Scheme.Modules.derivedPullbackFactorIso U.ι j (U.ι ≫ j) rfl
  exact ((h.of_iso (p.app A)).derivedSheafHom _).of_iso
    ((Scheme.Modules.derivedPullbackDerivedSheafHomIso (U.ι ≫ j) A q.twistedStructureSheaf.obj
      (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent X A hA)
      (RingedSpace.isLocallyBoundedBelow_of_isBoundedBelow (X := X.toRingedSpace) _
        (q.isBoundedBelow_twistedInverseImageQc_obj _
          (DerivedCategoryB.isBoundedBelow_singleFunctor_zero_obj _)))).symm ≪≫
      (p.app _).symm)

/-- Let $B \cong \mathbf{R}\mathcal{H}om(A, q^\times\mathcal{O}_Y)$ on $X$ and let $W$ be an open
subscheme of $X$.  If $A|_W$ and $B|_W$ are the direct images of $\mathcal{L}_1[\varsigma_1]$ and
$\mathcal{L}_2[\varsigma_2]$ along closed immersions $i_1$ and $i_2$, for invertible sheaves
$\mathcal{L}_1$ and $\mathcal{L}_2$, then the ideal of $i_1$ is contained in that of $i_2$. -/
theorem ker_le_ker_of_relativeDual_iso {X Y W Z₁ Z₂ : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] (q : X ⟶ Y) (j : W ⟶ X)
    [IsOpenImmersion j] {A B : DerivedCategory X.Modules} (hA : boundedCoherentDerived _ A)
    (e : q.relativeDual A ≅ B) (i₁ : Z₁ ⟶ W) (i₂ : Z₂ ⟶ W) [IsClosedImmersion i₁]
    [IsClosedImmersion i₂] (L₁ : Z₁.Modules)
    [DCAG.SheafOfModules.IsInvertible Z₁.presheaf Z₁.ringCatSheaf.2 L₁]
      (s₁ : LocallyConstant Z₁ ℤ)
    (e₁ : (derivedPullback j).obj A ≅
      (derivedPushforward i₁).obj (Scheme.Modules.locallyConstantShift L₁ s₁))
    (L₂ : Z₂.Modules)
      [DCAG.SheafOfModules.IsInvertible Z₂.presheaf Z₂.ringCatSheaf.2 L₂]
    (s₂ : LocallyConstant Z₂ ℤ)
    (e₂ : (derivedPullback j).obj B ≅
      (derivedPushforward i₂).obj (Scheme.Modules.locallyConstantShift L₂ s₂)) :
    i₁.ker ≤ i₂.ker := by
  refine Scheme.IdealSheafData.le_def.2 fun U c hc ↦ ?_
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hc ⊢
  refine (IsClosedImmersion.isAnnihilatedByFunction_iff_app_eq_zero i₂ L₂ s₂ c).1 ?_
  exact (isAnnihilatedByFunction_relativeDual q j hA
    (((IsClosedImmersion.isAnnihilatedByFunction_iff_app_eq_zero i₁ L₁ s₁ c).2 hc).of_iso
      ((derivedPullback U.1.ι).mapIso e₁.symm))).of_iso
        ((derivedPullback U.1.ι).mapIso ((derivedPullback j).mapIso e ≪≫ e₂))

/-- If the graphs of $\phi \colon U \to V$ and $\psi \colon V \to U$ define the same closed
subscheme of $U \times V$, then $\phi$ and $\psi$ are inverse to each other. -/
theorem comp_eq_id_of_ker_graph_eq {S U V : Scheme.{u}}
    {a : U ⟶ S} {b : V ⟶ S} {φ : U ⟶ V} {ψ : V ⟶ U} (w : 𝟙 U ≫ a = φ ≫ b) (w' : ψ ≫ a = 𝟙 V ≫ b)
    [IsClosedImmersion (pullback.lift (𝟙 U) φ w)] [IsClosedImmersion (pullback.lift ψ (𝟙 V) w')]
    (h : (pullback.lift (𝟙 U) φ w).ker = (pullback.lift ψ (𝟙 V) w').ker) :
    φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ := by
  have h₁ := IsClosedImmersion.lift_fac (pullback.lift (𝟙 U) φ w) (pullback.lift ψ (𝟙 V) w') h.le
  have h₂ := IsClosedImmersion.lift_fac (pullback.lift ψ (𝟙 V) w') (pullback.lift (𝟙 U) φ w) h.ge
  have e₁ := congrArg (· ≫ pullback.fst a b) h₁
  have e₂ := congrArg (· ≫ pullback.snd a b) h₂
  simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.comp_id] at e₁ e₂
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨by simpa using congrArg (· ≫ pullback.fst a b) h₂,
    by simpa using congrArg (· ≫ pullback.snd a b) h₁⟩

namespace IsPartnerKernel

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂] [IsAlgClosed k]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE in
/-- If $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{y'}[m]$ for closed points $y$ and $y'$, then
$y'$ belongs to $U_2$. -/
theorem mem_pointLocusSnd_of_iso {y : Y₁} (hy : IsClosed ({y} : Set Y₁)) {y' : Y₂}
    (hy' : IsClosed ({y'} : Set Y₂)) {m : ℤ}
    (e : (fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y) ≅ (skyscraperObj Y₂ y')⟦m⟧) :
    y' ∈ hE.pointLocusSnd := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  refine (hE.mem_pointLocusSnd_iff hy').2 ⟨y, hy, -m, ?_⟩
  obtain ⟨⟨i⟩, -⟩ := hE.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
  let G := fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))
  let e₁ : skyscraperObj Y₂ y' ≅
      ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y))⟦-m⟧ :=
    ((shiftEquiv (DerivedCategory Y₂.Modules) m).unitIso.app _) ≪≫
      (shiftFunctor (DerivedCategory Y₂.Modules) (-m)).mapIso e.symm
  exact ⟨G.mapIso e₁ ≪≫ (G.commShiftIso (-m)).app _ ≪≫
    (shiftFunctor (DerivedCategory Y₁.Modules) (-m)).mapIso
      (i.app ⟨_, derivedCategoryBBounded_isCoherent_skyscraperObj y hy⟩)⟩

include hE in
/-- **The morphism $U_1 \to U_2$.**  There are a morphism $\phi \colon U_1 \to U_2$ over $k$, an
invertible sheaf $\mathcal{L}$ and a locally constant function $\varsigma$ on $U_1$ such that the
restriction of $E$ to $U_1 \times_k Y_2$ is the direct image of $\mathcal{L}[\varsigma]$ along the
graph of $\phi$, and $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[\varsigma(y)]$ for the
closed points $y$ of $U_1$. -/
theorem exists_graph {U : Y₁.Opens} (hU : U = hE.pointLocusFst) {V : Y₂.Opens}
    (hV : V = hE.pointLocusSnd) :
    ∃ (φ : U.toScheme ⟶ V.toScheme) (w : (φ ≫ V.ι) ≫ f₂ = U.ι ≫ f₁) (L : U.toScheme.Modules)
      (s : LocallyConstant U.toScheme ℤ),
      DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2 L
        ∧
      (∀ y, IsClosed ({y} : Set U.toScheme) → Nonempty ((fourierMukai f₁ f₂ E).obj
        (skyscraperObj Y₁ (U.ι y)) ≅ (skyscraperObj Y₂ (V.ι (φ y)))⟦s y⟧)) ∧
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ U.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := U.ι ≫ f₁) (g :=
          f₂) (𝟙 _) (φ ≫ V.ι) (by simp [w]))).obj
          (Scheme.Modules.locallyConstantShift L s)) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have hcl (z : {z : U.toScheme // IsClosed ({z} : Set U.toScheme)}) :=
    isClosed_singleton_of_isOpenImmersion f₁ U.ι z.2
  choose y hy m e using fun z ↦ (hE.mem_pointLocusFst_iff (hcl z)).1 (hU ▸ z.1.2)
  obtain ⟨g, w, L, s, hL, hg, hi⟩ := exists_iso_pushforward_graph (U.ι ≫ f₁) f₂
    (boundedCoherentDerived_derivedPullback_of_isOpenImmersion
      (baseChangeInclusion f₁ f₂ U.ι) hE.mem_boundedCoherentDerived) y hy m fun z ↦
        ⟨fibreRestrictionIso f₁ f₂ U.ι E z.2 ≪≫
          (integralTransformSkyscraperIsoFibre f₁ f₂ (hcl z) E).symm ≪≫ (e z).some⟩
  have := LocallyOfFiniteType.jacobsonSpace (U.ι ≫ f₁)
  have hr : Set.range g ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι, hV]
    rintro _ ⟨x, rfl⟩
    by_contra hx
    obtain ⟨c, hc, hc'⟩ := nonempty_inter_closedPoints (Z := (g ⁻¹' hE.pointLocusSnd)ᶜ) ⟨x, hx⟩
      (hE.pointLocusSnd.2.preimage g.continuous).isClosed_compl.isLocallyClosed
    refine hc ?_
    change g c ∈ hE.pointLocusSnd
    rw [(hg ⟨c, hc'⟩).1]
    exact hE.mem_pointLocusSnd_of_iso (hcl ⟨c, hc'⟩) (hy _) (e _).some
  have hφ : IsOpenImmersion.lift V.ι g hr ≫ V.ι = g := IsOpenImmersion.lift_fac _ _ _
  generalize IsOpenImmersion.lift V.ι g hr = φ at hφ
  subst hφ
  refine ⟨φ, w, L, s, hL, fun z hz ↦ ?_, hi⟩
  obtain ⟨h₁, h₂⟩ := hg ⟨z, hz⟩
  have h₁' : V.ι (φ z) = y ⟨z, hz⟩ := h₁
  rw [h₁', h₂]
  exact e ⟨z, hz⟩

section Inverse

variable {U : Y₁.Opens} {V : Y₂.Opens} (φ : U.toScheme ⟶ V.toScheme) (ψ : V.toScheme ⟶ U.toScheme)
  (w : (φ ≫ V.ι) ≫ f₂ = U.ι ≫ f₁) (w' : (ψ ≫ U.ι) ≫ f₁ = V.ι ≫ f₂)
  (L : U.toScheme.Modules) (L' : V.toScheme.Modules)
  [hL : DCAG.SheafOfModules.IsInvertible U.toScheme.presheaf U.toScheme.ringCatSheaf.2
    L]
  [hL' : DCAG.SheafOfModules.IsInvertible V.toScheme.presheaf V.toScheme.ringCatSheaf.2
    L']
  (s : LocallyConstant U.toScheme ℤ) (s' : LocallyConstant V.toScheme ℤ)
  (e : (derivedPullback (baseChangeInclusion f₁ f₂ U.ι)).obj E ≅
    (derivedPushforward (pullback.lift (f := U.ι ≫ f₁) (g := f₂) (𝟙 _) (φ ≫ V.ι) (by simp [w]))).obj
      (Scheme.Modules.locallyConstantShift L s))
  (e' : (derivedPullback (baseChangeInclusion f₂ f₁ V.ι)).obj
    (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
    (derivedPushforward (pullback.lift (f := V.ι ≫ f₂) (g :=
      f₁) (𝟙 _) (ψ ≫ U.ι) (by simp [w']))).obj
      (Scheme.Modules.locallyConstantShift L' s'))

omit [IsAlgClosed k] in
include hE hL hL' e e' in
/-- If the restriction of $E$ to $U \times_k Y_2$ is the direct image of a shifted invertible sheaf
along the graph of $\phi \colon U \to V$ and the restriction of $\mathbf{L}s^*E^r$ to
$V \times_k Y_1$ is one along the graph of $\psi \colon V \to U$, then $\phi$ and $\psi$ are
inverse to each other. -/
theorem comp_eq_id_of_graph_iso : φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  let t : pullback (U.ι ≫ f₁) (V.ι ≫ f₂) ⟶ pullback (U.ι ≫ f₁) f₂ :=
    pullback.map _ _ _ _ (𝟙 _) V.ι (𝟙 _) (by simp) (by simp)
  let t' : pullback (U.ι ≫ f₁) (V.ι ≫ f₂) ⟶ pullback (V.ι ≫ f₂) f₁ :=
    (pullbackSymmetry _ _).hom ≫ pullback.map _ _ _ _ (𝟙 _) U.ι (𝟙 _) (by simp) (by simp)
  let g₁ : U.toScheme ⟶ pullback (U.ι ≫ f₁) (V.ι ≫ f₂) := pullback.lift (𝟙 _) φ (by simp [← w])
  let g₂ : V.toScheme ⟶ pullback (U.ι ≫ f₁) (V.ι ≫ f₂) := pullback.lift ψ (𝟙 _) (by simp [← w'])
  let j := t ≫ baseChangeInclusion f₁ f₂ U.ι
  have hj : (t' ≫ baseChangeInclusion f₂ f₁ V.ι) ≫ (pullbackSymmetry f₂ f₁).hom = j := by
    apply pullback.hom_ext <;> simp [j, t, t', baseChangeInclusion, pullback.map]
  have : IsClosedImmersion g₁ := isClosedImmersion_lift_id _ _ φ _
  have : IsClosedImmersion g₂ := isClosedImmersion_lift_id_right _ _ ψ _
  let e₁ : (derivedPullback j).obj E ≅
      (derivedPushforward g₁).obj (Scheme.Modules.locallyConstantShift L s) :=
    derivedPullbackIsoOfOpenImmersion _ t _ g₁ rfl
      (by apply pullback.hom_ext <;> simp [g₁, t, pullback.map]) e
  let e₂ : (derivedPullback j).obj (rightKernel f₁ f₂ E) ≅
      (derivedPushforward g₂).obj (Scheme.Modules.locallyConstantShift L' s') :=
    ((Scheme.Modules.derivedPullbackFactorIso _ _ _ hj).app _).symm ≪≫
      derivedPullbackIsoOfOpenImmersion _ t' _ g₂ rfl
        (by apply pullback.hom_ext <;> simp [g₂, t', pullback.map]) e'
  obtain ⟨i⟩ := hE.nonempty_relativeDual_rightKernel_iso
  have hI : g₁.ker = g₂.ker := le_antisymm
    (ker_le_ker_of_relativeDual_iso (pullback.snd f₁ f₂) j hE.mem_boundedCoherentDerived
      (Iso.refl _) g₁ g₂ L s e₁ L' s' e₂)
    (ker_le_ker_of_relativeDual_iso (pullback.snd f₁ f₂) j hE.boundedCoherentDerived_rightKernel i
      g₂ g₁ L' s' e₂ L s e₁)
  exact comp_eq_id_of_ker_graph_eq _ _ hI

end Inverse

include hE in
/-- **Proposition 3.15 (2) and (3)** (`prop:locus`).

Source statement: "Denote by $j\colon U_1 \times_k Y_2 \to Y_1 \times_k Y_2$ the base change along
$p_1$ of the inclusion of $U_1$ into $Y_1$. There exist an isomorphism $\phi\colon U_1 \to U_2$ of
schemes over $k$, an invertible sheaf $\mathcal{L}$ on $U_1$, and a locally constant function
$\varsigma$ on $U_1$ with integer values such that $\mathbf{L}j^\ast E \cong
\mathbf{R}(\operatorname{id}_{U_1}, \phi)_\ast \mathcal{L}[\varsigma]$. Here
$(\operatorname{id}_{U_1}, \phi)\colon U_1 \to U_1 \times_k Y_2$ is the graph morphism of the
composition of $\phi$ with the inclusion of $U_2$ into $Y_2$. In fact, for every closed point $y$
of $U_1$, $\Phi_E(\mathbf{R}(\iota_y)_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(y))}) \cong
\mathbf{R}(\iota_{\phi(y)})_\ast \mathcal{O}_{\operatorname{Spec}(\kappa(\phi(y)))}[\varsigma(y)]$.
We have $\operatorname{Supp}(E) \cap (p_1)^{-1}(U_1) = \operatorname{Supp}(E) \cap
(p_2)^{-1}(U_2)$, and this subset of $Y_1 \times_k Y_2$ is the graph of $\phi$."

**The isomorphism $U_1 \cong U_2$.**  Let $Y_1$ and $Y_2$ be proper schemes over an
algebraically closed field $k$ and $E$ a kernel of an equivalence.  There are an isomorphism
$\phi \colon U_1 \to U_2$ over $k$, an invertible sheaf $\mathcal{L}$ and a locally constant
function $\varsigma$ on $U_1$ such that

* the restriction of $E$ to $U_1 \times_k Y_2$ is the direct image of $\mathcal{L}[\varsigma]$
  along the graph of $\phi$;
* $\Phi_E(\mathcal{O}_y) \cong \mathcal{O}_{\phi(y)}[\varsigma(y)]$ for every closed point $y$ of
  $U_1$;
* $\operatorname{Supp}(E) \cap p_1^{-1}(U_1) = \operatorname{Supp}(E) \cap p_2^{-1}(U_2)$, and
  this set is the graph of $\phi$. -/
@[paper Lan26n "prop:locus" "(2) and (3)"]
theorem exists_iso_pointLocus :
    ∃ (φ : hE.pointLocusFst.toScheme ≅ hE.pointLocusSnd.toScheme)
      (w : (φ.hom ≫ hE.pointLocusSnd.ι) ≫ f₂ = hE.pointLocusFst.ι ≫ f₁)
      (L : hE.pointLocusFst.toScheme.Modules)
      (s : LocallyConstant hE.pointLocusFst.toScheme ℤ),
      DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L ∧
      Nonempty ((derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj E ≅
        (derivedPushforward (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ hE.pointLocusSnd.ι) (by simp [w]))).obj
            (Scheme.Modules.locallyConstantShift L s)) ∧
      (∀ y, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom y)))⟦s y⟧)) ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Scheme.Modules.derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' hE.pointLocusSnd ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Set.range (pullback.lift hE.pointLocusFst.ι (φ.hom ≫ hE.pointLocusSnd.ι) w.symm) := by
  obtain ⟨_, _, _⟩ := isNoetherian_of_isProper f₁ f₂
  have : AlgebraicGeometry.IsNoetherian (pullback f₂ f₁) :=
    isNoetherian_of_locallyOfFiniteType (pullback.fst f₂ f₁)
  obtain ⟨φ, w, L, s, hL, hs, ⟨e⟩⟩ := hE.exists_graph rfl rfl
  obtain ⟨ψ, w', L', s', hL', -, ⟨e'⟩⟩ := hE.swapKernel_rightKernel.exists_graph
    hE.pointLocusFst_swapKernel_rightKernel.symm hE.pointLocusSnd_swapKernel_rightKernel.symm
  obtain ⟨h₁, h₂⟩ := hE.comp_eq_id_of_graph_iso φ ψ w w' L L' s s' e e'
  have hr := derivedSupp_inter_preimage_fst_eq_range _ w.symm _ L s e
  refine ⟨⟨φ, ψ, h₁, h₂⟩, w, L, s, hL, ⟨e⟩, hs, ?_, hr⟩
  have hr' := derivedSupp_inter_preimage_fst_eq_range _ w'.symm _ L' s' e'
  let σ := (pullbackSymmetry f₂ f₁).hom
  have hσ : σ ⁻¹' (Scheme.Modules.derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' hE.pointLocusSnd) =
      Set.range (pullback.lift hE.pointLocusSnd.ι (ψ ≫ hE.pointLocusFst.ι) w'.symm) := by
    rw [← hr', hE.derivedSupp_swapKernel_rightKernel, Set.preimage_inter, ← Set.preimage_comp,
      ← TopCat.coe_comp, ← Scheme.Hom.comp_base, pullbackSymmetry_hom_comp_snd]
  have hψ : pullback.lift hE.pointLocusSnd.ι (ψ ≫ hE.pointLocusFst.ι) w'.symm ≫ σ =
      ψ ≫ pullback.lift hE.pointLocusFst.ι (φ ≫ hE.pointLocusSnd.ι) w.symm := by
    apply pullback.hom_ext <;> simp [σ, reassoc_of% h₂]
  have : IsIso ψ := ⟨φ, h₂, h₁⟩
  rw [hr, ← Set.image_preimage_eq (_ ∩ _) σ.surjective, hσ, ← Set.range_comp, ← TopCat.coe_comp,
    ← Scheme.Hom.comp_base, hψ, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.range_eq_univ.2 ψ.surjective, Set.image_univ]

end IsPartnerKernel

end DCAG.FieldKernels
