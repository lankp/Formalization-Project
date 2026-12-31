/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineClosedSubspaceExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, statements and docstrings
revised.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ClosedSubspaceRange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeIdealSheafDirected.Capture
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Extending finitely presented closed subspaces of an affine space

Let `Y` be affine, let $U_i$ be finitely many quasi-compact opens of `Y`, and let $T_i$ be closed in
$U_i$ and of finite presentation, with $T_i \cap U_j = T_j \cap U_i$.  There is a closed subspace of
`Y` of finite presentation whose intersection with each $U_i$ is $T_i$.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.exists_isFiniteType_comap_eq`: the statement for affine
  schemes, in terms of ideal sheaves of finite type.
* `AlgebraicGeometry.Space.exists_closedSubspace_extension_of_isAffineSpace`: the statement for
  affine algebraic spaces.

## References

* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- The inverse image of a finite intersection of ideal sheaves along an open immersion is the
intersection of the inverse images. -/
theorem comap_iInf_of_isOpenImmersion {V : Scheme.{u}} (a : V ⟶ X) [IsOpenImmersion a]
    {ι : Type*} [Finite ι] (M : ι → X.IdealSheafData) :
    (⨅ i, M i).comap a = ⨅ i, (M i).comap a := by
  refine IdealSheafData.ext (funext fun W ↦ ?_)
  simp only [ideal_comap_of_isOpenImmersion, ideal_iInf, iInf_apply, Ideal.comap_iInf]

/-- The direct image of an ideal sheaf `I` along `f`, restricted along an open immersion, is the
kernel of the base change of the closed subscheme of `I`. -/
theorem comap_map_eq_ker_pullback_snd {V Z : Scheme.{u}} (I : Z.IdealSheafData) (f : Z ⟶ X)
    [QuasiCompact (I.subschemeι ≫ f)] (a : V ⟶ X) [IsOpenImmersion a] :
    (I.map f).comap a = (pullback.snd (I.subschemeι ≫ f) a).ker := by
  refine IdealSheafData.ext (funext fun W ↦ (ideal_comap_of_isOpenImmersion _ a W).trans ?_)
  exact (ker_ideal_of_isPullback_of_isOpenImmersion (I.subschemeι ≫ f) (pullback.snd _ a)
    (pullback.fst _ a) a (IsPullback.of_hasPullback (I.subschemeι ≫ f) a).flip W).symm

/-- If the closed subscheme of $I_i$ in the open $V_i$, intersected with a second open $V_j$, lies
in the closed subscheme of $I_j$, then $I_j$ is contained in the restriction to $V_j$ of the direct
image of $I_i$. -/
theorem le_comap_map_of_inf_le {Vi Vj : Scheme.{u}} (Ai : Vi ⟶ X) [IsOpenImmersion Ai]
    (Aj : Vj ⟶ X) [IsOpenImmersion Aj] (Ii : Vi.IdealSheafData) (Ij : Vj.IdealSheafData)
    [QuasiCompact (Ii.subschemeι ≫ Ai)]
    (h : Subobject.mk (Ii.subschemeι ≫ Ai) ⊓ Subobject.mk Aj ≤
      Subobject.mk (Ij.subschemeι ≫ Aj)) :
    Ij ≤ (Ii.map Ai).comap Aj := by
  rw [comap_map_eq_ker_pullback_snd]
  have hf : (Subobject.mk (Ij.subschemeι ≫ Aj)).Factors
      (pullback.snd (Ii.subschemeι ≫ Ai) Aj ≫ Aj) := by
    refine Subobject.factors_of_le _ h ((Subobject.inf_factors _).2 ⟨?_, ?_⟩)
    · exact (Subobject.mk_factors_iff _ _).2
        ⟨pullback.fst (Ii.subschemeι ≫ Ai) Aj, pullback.condition⟩
    · exact (Subobject.mk_factors_iff _ _).2 ⟨pullback.snd (Ii.subschemeι ≫ Ai) Aj, rfl⟩
  obtain ⟨g₀, hg₀⟩ := (Subobject.mk_factors_iff _ _).1 hf
  let g : pullback (Ii.subschemeι ≫ Ai) Aj ⟶ Ij.subscheme := g₀
  have hg : g ≫ Ij.subschemeι ≫ Aj = pullback.snd (Ii.subschemeι ≫ Ai) Aj ≫ Aj := hg₀
  have hg' : g ≫ Ij.subschemeι = pullback.snd (Ii.subschemeι ≫ Ai) Aj :=
    (cancel_mono Aj).1 (by rw [Category.assoc]; exact hg)
  rw [← hg']
  calc Ij = Ij.subschemeι.ker := Ij.ker_subschemeι.symm
    _ ≤ (g ≫ Ij.subschemeι).ker := Hom.le_ker_comp g _

/-- A finite sum of ideal sheaves of finite type is of finite type. -/
theorem isFiniteType_iSup {ι : Type*} [Finite ι] (J : ι → X.IdealSheafData)
    (hJ : ∀ i, (J i).IsFiniteType) : (⨆ i, J i).IsFiniteType := by
  classical
  have := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  refine Finset.sup_induction DCAG.FiniteTypeIdealSheaf.isFiniteType_bot
    (fun a ha b hb ↦ ha.sup hb) fun i _ ↦ hJ i

/-- The closed subscheme of `J`, intersected with the subobject of a monomorphism `a`, is the closed
subscheme of the restriction of `J` along `a`. -/
theorem inf_mk_eq_mk_comap {V : Scheme.{u}} (J : X.IdealSheafData) (a : V ⟶ X) [Mono a] :
    Subobject.mk J.subschemeι ⊓ Subobject.mk a = Subobject.mk ((J.comap a).subschemeι ≫ a) := by
  refine le_antisymm (Subobject.le_of_factors ?_) (le_inf ?_ ?_)
  · set P := Subobject.mk J.subschemeι ⊓ Subobject.mk a
    let u := (Subobject.mk J.subschemeι).factorThru P.arrow
      (Subobject.inf_arrow_factors_left _ _) ≫ (Subobject.underlyingIso J.subschemeι).hom
    let v := (Subobject.mk a).factorThru P.arrow
      (Subobject.inf_arrow_factors_right _ _) ≫ (Subobject.underlyingIso a).hom
    have hu : u ≫ J.subschemeι = P.arrow := by
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
    have hv : v ≫ a = P.arrow := by
      rw [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk, Subobject.factorThru_arrow]
    have key : (pullback.lift v u (hv.trans hu.symm) ≫ (J.comapIso a).inv) ≫
        (J.comap a).subschemeι ≫ a = P.arrow := by
      rw [Category.assoc, comapIso_inv_subschemeι_assoc, pullback.lift_fst_assoc, hv]
    exact (Subobject.mk_factors_iff _ _).2 ⟨_, key⟩
  · exact Subobject.mk_le_mk_of_comm ((J.comapIso a).hom ≫ pullback.snd a J.subschemeι)
      (by rw [Category.assoc, ← pullback.condition, comapIso_hom_fst_assoc])
  · exact Subobject.mk_le_mk_of_comm _ rfl

/-- Two monomorphisms that define the same subobject have the same kernel. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ker_eq_of_mk_eq {Z₁ Z₂ : Scheme.{u}} {f : Z₁ ⟶ X}
    {g : Z₂ ⟶ X} [Mono f] [Mono g] (h : Subobject.mk f = Subobject.mk g) : f.ker = g.ker := by
  refine le_antisymm ?_ ?_
  · rw [← Subobject.ofMkLEMk_comp h.ge]; exact Hom.le_ker_comp _ _
  · rw [← Subobject.ofMkLEMk_comp h.le]; exact Hom.le_ker_comp _ _

variable [IsAffine X]

/-- The intersection of the direct images of ideal sheaves $I_i$ on finitely many opens $V_i$ whose
closed subschemes agree on the overlaps restricts to $I_j$ on $V_j$. -/
private theorem comap_iInf_map_eq {ι : Type*} [Finite ι] {V : ι → Scheme.{u}}
    (A : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (A i)] [∀ i, CompactSpace (V i)]
    (I : ∀ i, (V i).IdealSheafData)
    (hcompat : ∀ i j, Subobject.mk ((I i).subschemeι ≫ A i) ⊓ Subobject.mk (A j) =
      Subobject.mk ((I j).subschemeι ≫ A j) ⊓ Subobject.mk (A i)) (j : ι) :
    (⨅ i, (I i).map (A i)).comap (A j) = I j := by
  refine le_antisymm ((comap_mono (A j) (iInf_le _ j)).trans (comap_map_le _ _)) ?_
  rw [comap_iInf_of_isOpenImmersion]
  refine le_iInf fun i ↦ le_comap_map_of_inf_le (A i) (A j) (I i) (I j) ?_
  rw [hcompat i j]
  exact inf_le_left

/-- Let the restriction of an ideal sheaf `K` along an open immersion be of finite type.  On the
image of an affine open, `K` coincides with an ideal sheaf of finite type contained in `K`. -/
private theorem exists_isFiniteType_le_ideal_image (K : X.IdealSheafData) {V : Scheme.{u}}
    (a : V ⟶ X) [IsOpenImmersion a] (hK : (K.comap a).IsFiniteType) (w : V.affineOpens) :
    ∃ J : X.IdealSheafData, J.IsFiniteType ∧ J ≤ K ∧
      K.ideal ⟨a ''ᵁ w, w.2.image_of_isOpenImmersion _⟩ ≤
        J.ideal ⟨a ''ᵁ w, w.2.image_of_isOpenImmersion _⟩ := by
  have hfg : (K.ideal ⟨a ''ᵁ w, w.2.image_of_isOpenImmersion _⟩).FG := by
    have h : K.ideal ⟨a ''ᵁ w, w.2.image_of_isOpenImmersion _⟩ =
        ((K.comap a).ideal w).map (a.appIso w).inv.hom := by
      rw [ideal_comap_of_isOpenImmersion K a w, Ideal.map_comap_of_surjective]
      exact (ConcreteCategory.bijective_of_isIso (a.appIso w).inv).2
    rw [h]
    exact (hK w).map _
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨J, hJ, hJK, hJs⟩ := DCAG.FiniteTypeIdealSheaf.exists_isFiniteType_le_forall_mem
    K _ s fun x hx ↦ hs ▸ Ideal.subset_span hx
  refine ⟨J, hJ, hJK, ?_⟩
  rw [← hs, Ideal.span_le]
  exact hJs

/-- Let $V_i$ be finitely many quasi-compact opens of an affine scheme `X` and let $I_i$ be ideal
sheaves of finite type on them whose closed subschemes agree on the overlaps.  There is an ideal
sheaf of finite type on `X` whose restriction to each $V_i$ is $I_i$. -/
@[ega "II 8.10.6" "special case"]
theorem exists_isFiniteType_comap_eq {ι : Type*} [Finite ι] {V : ι → Scheme.{u}}
    (A : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (A i)] [∀ i, CompactSpace (V i)]
    (I : ∀ i, (V i).IdealSheafData) (hI : ∀ i, (I i).IsFiniteType)
    (hcompat : ∀ i j, Subobject.mk ((I i).subschemeι ≫ A i) ⊓ Subobject.mk (A j) =
      Subobject.mk ((I j).subschemeι ≫ A j) ⊓ Subobject.mk (A i)) :
    ∃ J : X.IdealSheafData, J.IsFiniteType ∧ ∀ i, J.comap (A i) = I i := by
  set K : X.IdealSheafData := ⨅ i, (I i).map (A i)
  have hK : ∀ j, K.comap (A j) = I j := comap_iInf_map_eq A I hcompat
  have hcov : ∀ i, ∃ σ : Finset (V i).affineOpens,
      ⨆ w : σ, ((w.1 : (V i).affineOpens) : (V i).Opens) = ⊤ := fun i ↦
    (TopologicalSpace.IsOpenCover.mk
      (iSup_affineOpens_eq_top (V i))).exists_finite_of_compactSpace.imp fun _ h ↦ h.iSup_eq_top
  choose σ hσ using hcov
  let W (i : ι) (w : σ i) : X.affineOpens :=
    ⟨A i ''ᵁ (w.1 : (V i).affineOpens), w.1.2.image_of_isOpenImmersion _⟩
  have h : ∀ i (w : σ i), ∃ J : X.IdealSheafData, J.IsFiniteType ∧ J ≤ K ∧
      K.ideal (W i w) ≤ J.ideal (W i w) := fun i w ↦
    exists_isFiniteType_le_ideal_image K (A i) (by rw [hK i]; exact hI i) w.1
  choose J hJ hJK hKJ using h
  have hle : (⨆ p : (Σ i, σ i), J p.1 p.2) ≤ K := iSup_le fun p ↦ hJK p.1 p.2
  refine ⟨⨆ p : (Σ i, σ i), J p.1 p.2, isFiniteType_iSup _ fun p ↦ hJ p.1 p.2, fun i ↦ ?_⟩
  refine le_antisymm ((comap_mono (A i) hle).trans (hK i).le) ?_
  rw [← hK i]
  refine le_of_iSup_eq_top (fun w : σ i ↦ w.1) (hσ i) fun w ↦ ?_
  rw [ideal_comap_of_isOpenImmersion, ideal_comap_of_isOpenImmersion]
  refine Ideal.comap_mono ((hKJ i w).trans ?_)
  exact (le_iSup (fun p : (Σ i, σ i) ↦ J p.1 p.2) ⟨i, w⟩) (W i w)

end AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {U₀ : BigFppfOver B S hS}

/-- The functor of points of an intersection of two subschemes is the intersection of their functors
of points. -/
theorem subschemePoints_inf (Z₁ Z₂ : Subobject ((BigFppfOver.toScheme B S hS).obj U₀)) :
    subschemePoints B S hS (Z₁ ⊓ Z₂) =
      subschemePoints B S hS Z₁ ⊓ subschemePoints B S hS Z₂ := by
  refine le_antisymm (fun T f hf ↦ ?_) (fun T f hf ↦ ?_)
  · have h := (Subobject.inf_factors _).1 ((mem_subschemePoints_iff B S hS f).1 hf)
    exact ⟨(mem_subschemePoints_iff B S hS f).2 h.1, (mem_subschemePoints_iff B S hS f).2 h.2⟩
  · exact (mem_subschemePoints_iff B S hS f).2 ((Subobject.inf_factors _).2
      ⟨(mem_subschemePoints_iff B S hS f).1 hf.1, (mem_subschemePoints_iff B S hS f).1 hf.2⟩)

/-- The functor of points of the subscheme of a monomorphism of the site is the range of the
monomorphism. -/
theorem subschemePoints_mk_eq_range {V : BigFppfOver B S hS} (i : V ⟶ U₀)
    [Mono ((BigFppfOver.toScheme B S hS).map i)] :
    subschemePoints B S hS (Subobject.mk ((BigFppfOver.toScheme B S hS).map i)) =
      Subfunctor.range (yoneda.map i) :=
  subschemePoints_eq_range B S hS i (Subobject.underlyingIso _).symm
    (Subobject.underlyingIso_arrow _)

/-- The arrow of the subobject of an immersion is an immersion. -/
private theorem isImmersion_arrow_mk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsImmersion f] :
    AlgebraicGeometry.IsImmersion (Subobject.mk f).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk f]
  infer_instance

/-- The intersection of an immersed subobject with an open subscheme is immersed. -/
private theorem isImmersion_arrow_inf {X : Scheme.{u}} (P O : Subobject X)
    (hP : AlgebraicGeometry.IsImmersion P.arrow) (hO : AlgebraicGeometry.IsOpenImmersion O.arrow) :
    AlgebraicGeometry.IsImmersion (P ⊓ O).arrow := by
  have hb : AlgebraicGeometry.IsOpenImmersion (Subobject.ofLE (P ⊓ O) P (by simp)) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsOpenImmersion)
      (Subobject.inf_isPullback P O).flip hO
  rw [← Subobject.ofLE_arrow (h := (inf_le_left : P ⊓ O ≤ P))]
  infer_instance

/-- The arrow of the subobject of an open immersion is an open immersion. -/
private theorem isOpenImmersion_arrow_mk {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.IsOpenImmersion f] :
    AlgebraicGeometry.IsOpenImmersion (Subobject.mk f).arrow := by
  rw [← Subobject.underlyingIso_hom_comp_eq_mk f]
  infer_instance

/-- An isomorphism of presheaves has every property of morphisms of schemes that respects
isomorphisms and contains the identities. -/
theorem inverseImage_presheaf_of_isIso (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (hP : ∀ X : Scheme.{u}, P (𝟙 X)) {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    [IsIso f] : (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf f :=
  presheaf_of_isIso B S hS (MorphismProperty.RespectsIso.inverseImage _ _) (fun V ↦ by
    change P ((BigFppfOver.toScheme B S hS).map (𝟙 V))
    rw [(BigFppfOver.toScheme B S hS).map_id]
    exact hP _) f

/-- For subspaces $T \subseteq U$ of `Y`, the inverse image of `T` along a morphism `φ` from a
scheme is the range of the base change of $T \subseteq U$ followed by that of $U \subseteq Y$. -/
theorem preimage_eq_range_yoneda_map_of_le {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {T₀ : BigFppfOver B S hS} {U T : Subfunctor Y} (hTU : T ≤ U) (φ : yoneda.obj T₀ ⟶ Y)
    (r : yoneda.relativelyRepresentable U.ι)
    (c : yoneda.relativelyRepresentable (T.preimage U.ι).ι) :
    T.preimage φ = Subfunctor.range (yoneda.map (c.snd (r.fst φ) ≫ r.snd φ)) := by
  refine le_antisymm (fun A g hg ↦ ?_) (fun A g hg ↦ ?_)
  · have hgU : g ∈ (U.preimage φ).obj A := hTU _ hg
    rw [← range_yoneda_snd_eq_preimage B S hS φ r] at hgU
    obtain ⟨h, rfl⟩ := hgU
    have hw := congrArg (fun m ↦ m.app A h) (r.isPullback φ).w
    simp only [NatTrans.comp_app_apply] at hw
    have hhC : h ∈ ((T.preimage U.ι).preimage (r.fst φ)).obj A := by
      change (U.ι.app A ((r.fst φ).app A h)) ∈ T.obj A
      rw [hw]
      exact hg
    rw [← range_yoneda_snd_eq_preimage B S hS (r.fst φ) c] at hhC
    obtain ⟨k, rfl⟩ := hhC
    exact ⟨k, by simp [yoneda_map_app, Category.assoc]⟩
  · obtain ⟨k, rfl⟩ := hg
    have hk : (k : A.unop ⟶ c.pullback (r.fst φ)) ≫ c.snd (r.fst φ) ∈
        ((T.preimage U.ι).preimage (r.fst φ)).obj A := by
      rw [← range_yoneda_snd_eq_preimage B S hS (r.fst φ) c]
      exact ⟨k, rfl⟩
    have hw := congrArg (fun m ↦ m.app A ((k : A.unop ⟶ c.pullback (r.fst φ)) ≫
      c.snd (r.fst φ))) (r.isPullback φ).w
    simp only [NatTrans.comp_app_apply] at hw
    change (φ.app A ((yoneda.map (c.snd (r.fst φ) ≫ r.snd φ)).app A k)) ∈ T.obj A
    have hk' : U.ι.app A ((r.fst φ).app A ((k : A.unop ⟶ c.pullback (r.fst φ)) ≫
        c.snd (r.fst φ))) ∈ T.obj A := hk
    rw [hw] at hk'
    simpa [yoneda_map_app, Category.assoc] using hk'

/-- Let `U` be a quasi-compact open subspace of `Y` and `T` a closed subspace of `U` of finite
presentation, and let `Y` be isomorphic to a scheme. Then `U` is a quasi-compact open subscheme, and
`T` is the closed subscheme of `U` of an ideal sheaf of finite type. -/
theorem exists_isFiniteType_preimage_eq_subschemePoints {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {T₀ : BigFppfOver B S hS} (φ : yoneda.obj T₀ ⟶ Y) [IsIso φ] {U T : Subfunctor Y}
    (hU : IsOpenSubspace B S hS U) (hUqc : IsQuasiCompactSpace B S hS U.toFunctor) (hTU : T ≤ U)
    (hTc : IsClosedSubspace B S hS (T.preimage U.ι))
    (hTf : IsFinitePresentation B S hS (T.preimage U.ι).ι) :
    ∃ (V : Scheme.{u}) (A : V ⟶ (BigFppfOver.toScheme B S hS).obj T₀)
      (_ : AlgebraicGeometry.IsOpenImmersion A) (_ : CompactSpace V) (I : V.IdealSheafData),
      I.IsFiniteType ∧ U.preimage φ = subschemePoints B S hS (Subobject.mk A) ∧
        T.preimage φ = subschemePoints B S hS (Subobject.mk (I.subschemeι ≫ A)) := by
  let F := BigFppfOver.toScheme B S hS
  let r := hU.2.rep
  let b := r.fst φ
  let c := hTc.2.rep
  have : AlgebraicGeometry.IsOpenImmersion (F.map (r.snd φ)) := hU.2.property_snd φ
  have : IsIso b := (r.isPullback φ).isIso_fst_of_isIso
  have : AlgebraicGeometry.IsClosedImmersion (F.map (c.snd b)) := hTc.2.property_snd b
  have : CompactSpace (F.obj (r.pullback φ)) := compactSpace_of_isQuasiCompactSpace_yoneda_obj
    B S hS (isQuasiCompactSpace_of_iso B S hS (asIso b).symm hUqc)
  have hfg : (F.map (c.snd b)).ker.IsFiniteType := fun A ↦
    fg_ideal_ker_rep_snd_of_isFinitePresentation B S hS
      (Z := ⟨(T.preimage U.ι).toFunctor, hTc.1⟩) (X := ⟨U.toFunctor, hU.1⟩)
      (ObjectProperty.homMk (T.preimage U.ι).ι) hTc.2 hTf
      (inverseImage_presheaf_of_isIso B S hS (@Etale.{u}) (fun _ ↦ inferInstance) b) A
  have : Mono (F.map (c.snd b ≫ r.snd φ)) := by
    rw [F.map_comp]
    infer_instance
  have hmk : Subobject.mk ((F.map (c.snd b)).ker.subschemeι ≫ F.map (r.snd φ)) =
      Subobject.mk (F.map (c.snd b ≫ r.snd φ)) :=
    (Subobject.mk_eq_mk_of_comm _ _ (asIso (F.map (c.snd b)).toImage)
      (by rw [asIso_hom, ← Category.assoc, Scheme.Hom.toImage_imageι, F.map_comp])).symm
  refine ⟨_, F.map (r.snd φ), inferInstance, inferInstance, _, hfg, ?_, ?_⟩
  · rw [subschemePoints_mk_eq_range]
    exact (range_yoneda_snd_eq_preimage B S hS φ r).symm
  · rw [hmk, subschemePoints_mk_eq_range]
    exact preimage_eq_range_yoneda_map_of_le B S hS hTU φ r c

/-- The inverse image, along an isomorphism with a scheme, of the closed subscheme of an ideal sheaf
of finite type is a closed subspace of finite presentation. -/
private theorem isClosedSubspace_and_isFinitePresentation_preimage
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    {T₀ : BigFppfOver B S hS} (e : Y ≅ yoneda.obj T₀)
    {J : ((BigFppfOver.toScheme B S hS).obj T₀).IdealSheafData} (hJ : J.IsFiniteType) :
    IsClosedSubspace B S hS ((subschemePoints B S hS (Subobject.mk J.subschemeι)).preimage e.hom) ∧
      IsFinitePresentation B S hS
        ((subschemePoints B S hS (Subobject.mk J.subschemeι)).preimage e.hom).ι := by
  let F := BigFppfOver.toScheme B S hS
  let Z : Subobject (F.obj T₀) := Subobject.mk J.subschemeι
  have hZ : AlgebraicGeometry.IsClosedImmersion Z.arrow := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk]
    infer_instance
  have hc : IsClosedSubspace B S hS ((subschemePoints B S hS Z).preimage e.hom) := by
    refine isClosedSubspace_preimage B S hS e.hom _ (isAlgebraicSpace_yoneda B S hS T₀) hY ?_
    rw [subschemePoints_eq_range B S hS (subschemeι B S hS Z inferInstance) (Iso.refl _)
      (Category.id_comp _)]
    exact isClosedSubspace_range_yoneda_map B S hS _ hZ
  refine ⟨hc, (isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
    (Z := ⟨_, hc.1⟩) (X := ⟨Y, hY⟩) (ObjectProperty.homMk (Subfunctor.ι _)) hc.2
    (inverseImage_presheaf_of_isIso B S hS (@Etale.{u}) (fun _ ↦ inferInstance) e.inv)
    (inverseImage_presheaf_of_isIso B S hS (@Surjective.{u}) (fun _ ↦ inferInstance)
      e.inv)).2 fun A ↦ ?_⟩
  have : AlgebraicGeometry.IsClosedImmersion (F.map (hc.2.rep.snd e.inv)) :=
    hc.2.property_snd e.inv
  have hmk : Subobject.mk (F.map (hc.2.rep.snd e.inv)) = Z := by
    refine subschemePoints_injective B S hS (isImmersion_arrow_mk _) inferInstance ?_
    rw [subschemePoints_mk_eq_range, range_yoneda_snd_eq_preimage B S hS e.inv hc.2.rep,
      ← Subfunctor.preimage_comp, e.inv_hom_id, Subfunctor.preimage_id]
  change ((F.map (hc.2.rep.snd e.inv)).ker.ideal A).FG
  rw [(Scheme.Hom.ker_eq_of_mk_eq hmk).trans J.ker_subschemeι]
  exact hJ A

/-- Let `Y` be isomorphic to a scheme $X_0$, and let `J` be an ideal sheaf of finite type on $X_0$
that restricts to $I_i$ on open subschemes $A_i$.  There is a closed subspace of `Y` of finite
presentation whose intersection with the open subspace $U_i$ of $A_i$ is the subspace $T_i$ of the
closed subscheme of $I_i$. -/
theorem exists_closedSubspace_of_isFiniteType {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) {T₀ : BigFppfOver B S hS} (e : Y ≅ yoneda.obj T₀)
    {J : ((BigFppfOver.toScheme B S hS).obj T₀).IdealSheafData} (hJ : J.IsFiniteType)
    {ι : Type*} (U T : ι → Subfunctor Y) {V : ι → Scheme.{u}}
    (A : ∀ i, V i ⟶ (BigFppfOver.toScheme B S hS).obj T₀)
    [∀ i, AlgebraicGeometry.IsOpenImmersion (A i)] (I : ∀ i, (V i).IdealSheafData)
    (hJI : ∀ i, J.comap (A i) = I i)
    (hUpts : ∀ i, (U i).preimage e.inv = subschemePoints B S hS (Subobject.mk (A i)))
    (hTpts : ∀ i, (T i).preimage e.inv =
      subschemePoints B S hS (Subobject.mk ((I i).subschemeι ≫ A i))) :
    ∃ T' : Subfunctor Y, IsClosedSubspace B S hS T' ∧ IsFinitePresentation B S hS T'.ι ∧
      ∀ i, T' ⊓ U i = T i := by
  obtain ⟨hc, hf⟩ := isClosedSubspace_and_isFinitePresentation_preimage B S hS hY e hJ
  refine ⟨_, hc, hf, fun i ↦ ?_⟩
  have h : ((subschemePoints B S hS (Subobject.mk J.subschemeι)).preimage e.hom ⊓ U i).preimage
      e.inv = (T i).preimage e.inv := by
    change ((subschemePoints B S hS (Subobject.mk J.subschemeι)).preimage e.hom).preimage e.inv ⊓
      (U i).preimage e.inv = _
    rw [← Subfunctor.preimage_comp, e.inv_hom_id, Subfunctor.preimage_id, hUpts, hTpts,
      ← subschemePoints_inf, Scheme.IdealSheafData.inf_mk_eq_mk_comap, hJI]
  simpa only [← Subfunctor.preimage_comp, e.hom_inv_id, Subfunctor.preimage_id] using
    congrArg (fun Z : Subfunctor (yoneda.obj T₀) ↦ Z.preimage e.hom) h

/-- Let `Y` be an affine algebraic space, let $U_i$ be finitely many quasi-compact open subspaces,
and let $T_i$ be a closed subspace of $U_i$ of finite presentation, with $T_i \cap U_j = T_j \cap
U_i$. There is a closed subspace of `Y` of finite presentation whose intersection with each $U_i$ is
$T_i$. -/
theorem exists_closedSubspace_extension_of_isAffineSpace
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hYa : IsAffineSpace B S hS Y)
    {ι : Type} [Finite ι] (U : ι → Subfunctor Y) (hU : ∀ i, IsOpenSubspace B S hS (U i))
    (hUqc : ∀ i, IsQuasiCompactSpace B S hS (U i).toFunctor)
    (T : ι → Subfunctor Y) (hTU : ∀ i, T i ≤ U i)
    (hTc : ∀ i, IsClosedSubspace B S hS ((T i).preimage (U i).ι))
    (hTf : ∀ i, IsFinitePresentation B S hS ((T i).preimage (U i).ι).ι)
    (hcompat : ∀ i j, T i ⊓ U j = T j ⊓ U i) :
    ∃ T' : Subfunctor Y, IsClosedSubspace B S hS T' ∧ IsFinitePresentation B S hS T'.ι ∧
      ∀ i, T' ⊓ U i = T i := by
  obtain ⟨T₀, hT₀, ⟨e⟩⟩ := hYa
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj T₀) := hT₀
  choose V A hA hV I hI hUpts hTpts using fun i ↦
    exists_isFiniteType_preimage_eq_subschemePoints B S hS e.inv (hU i) (hUqc i) (hTU i) (hTc i)
      (hTf i)
  have hcompat₀ : ∀ i j, Subobject.mk ((I i).subschemeι ≫ A i) ⊓ Subobject.mk (A j) =
      Subobject.mk ((I j).subschemeι ≫ A j) ⊓ Subobject.mk (A i) := by
    intro i j
    refine subschemePoints_injective B S hS
      (isImmersion_arrow_inf _ _ (isImmersion_arrow_mk _) (isOpenImmersion_arrow_mk _))
      (isImmersion_arrow_inf _ _ (isImmersion_arrow_mk _) (isOpenImmersion_arrow_mk _)) ?_
    rw [subschemePoints_inf, subschemePoints_inf, ← hTpts, ← hUpts, ← hTpts, ← hUpts]
    exact congrArg (Subfunctor.preimage · e.inv) (hcompat i j)
  obtain ⟨J, hJft, hJ⟩ := Scheme.IdealSheafData.exists_isFiniteType_comap_eq A I hI hcompat₀
  exact exists_closedSubspace_of_isFiniteType B S hS hY e hJft U T A I hJ hUpts hTpts

end AlgebraicGeometry.Space
