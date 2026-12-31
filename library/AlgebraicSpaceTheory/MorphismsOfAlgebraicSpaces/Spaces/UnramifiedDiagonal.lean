/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnramifiedDiagonal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import SchemeTheory.GroupoidSchemes.QuotientSheaf.KernelPair
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import SchemeTheory.MorphismsOfSchemes.Etale.OpenImmersionCriterion

/-!
# The relative diagonal of an unramified morphism of algebraic spaces

## Main results

* `CategoryTheory.Limits.isPullback_kernelPair_diagonal`: the kernel pair of `p : A ⟶ X ×[Y] V` is
  the base change of the relative diagonal of `X ⟶ Y` to the kernel pair of `A ⟶ V`.
* `AlgebraicGeometry.Space.presheaf_etale_diagonal_of_isUnramified`: the relative diagonal of an
  unramified morphism is étale.
* `AlgebraicGeometry.Space.isOpenImmersion_diagonal_of_isUnramified`: **Stacks 05W1, (1)**, it is an
  open immersion.

## References

* [Stacks Project, Tag 05W1](https://stacks.math.columbia.edu/tag/05W1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Limits

/-- Let `f : X ⟶ Y` and `ψ : V ⟶ Y`, and let `p : A ⟶ X ×[Y] V` have the components `α : A ⟶ X` and
`β : A ⟶ V`. The morphism from the kernel pair `R` of `p` to the kernel pair `W` of `β` is the base
change of the relative diagonal of `f` along `W ⟶ X ×[Y] X`. -/
theorem isPullback_kernelPair_diagonal {C : Type u} [Category.{v} C] [HasPullbacks C]
    {X Y V A R W : C} {f : X ⟶ Y} {ψ : V ⟶ Y} {p : A ⟶ pullback f ψ} {α : A ⟶ X} {β : A ⟶ V}
    (hα : p ≫ pullback.fst f ψ = α) (hβ : p ≫ pullback.snd f ψ = β)
    {r₁ r₂ : R ⟶ A} (hR : IsPullback r₁ r₂ p p)
    {w₁ w₂ : W ⟶ A} (hW : IsPullback w₁ w₂ β β)
    {j : R ⟶ W} (hj₁ : j ≫ w₁ = r₁) (hj₂ : j ≫ w₂ = r₂) {θ : W ⟶ pullback f f}
    (hθ₁ : θ ≫ pullback.fst f f = w₁ ≫ α) (hθ₂ : θ ≫ pullback.snd f f = w₂ ≫ α) :
    IsPullback (r₁ ≫ α) j (pullback.diagonal f) θ := by
  have hr : r₁ ≫ α = r₂ ≫ α := by rw [← hα, reassoc_of% hR.w]
  have hcomm : CommSq (r₁ ≫ α) j (pullback.diagonal f) θ := ⟨by
    apply pullback.hom_ext
    · simp [hθ₁, reassoc_of% hj₁]
    · simp [hθ₂, reassoc_of% hj₂, hr]⟩
  have h₁ (c : PullbackCone (pullback.diagonal f) θ) : c.fst = c.snd ≫ w₁ ≫ α := by
    simpa [hθ₁] using c.condition =≫ pullback.fst f f
  have h₂ (c : PullbackCone (pullback.diagonal f) θ) : c.fst = c.snd ≫ w₂ ≫ α := by
    simpa [hθ₂] using c.condition =≫ pullback.snd f f
  have hp (c : PullbackCone (pullback.diagonal f) θ) :
      (c.snd ≫ w₁) ≫ p = (c.snd ≫ w₂) ≫ p := by
    apply pullback.hom_ext
    · simp only [Category.assoc, hα]
      rw [← h₁, ← h₂]
    · simp only [Category.assoc, hβ, hW.w]
  refine .of_isLimit' hcomm (PullbackCone.IsLimit.mk hcomm.w (fun c ↦ hR.lift _ _ (hp c))
    (fun c ↦ ?_) (fun c ↦ hW.hom_ext ?_ ?_) (fun c m _ hm ↦ hR.hom_ext ?_ ?_))
  · rw [hR.lift_fst_assoc, Category.assoc, ← h₁]
  · rw [Category.assoc, hj₁, hR.lift_fst]
  · rw [Category.assoc, hj₂, hR.lift_snd]
  · rw [hR.lift_fst, ← hj₁, reassoc_of% hm]
  · rw [hR.lift_snd, ← hj₂, reassoc_of% hm]

end CategoryTheory.Limits

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism `f : X ⟶ Y` of algebraic spaces has étale charts `ψ : h_V ⟶ Y` and `h_U ⟶ X`, with
`ψ` surjective, and a morphism `m : U ⟶ V` over `f` such that `h_U ⟶ X ×[Y] h_V` is surjective and
étale. -/
private theorem exists_etale_chart_over_target
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    ∃ (V U : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ Y) (m : U ⟶ V)
      (p : yoneda.obj U ⟶ pullback f ψ),
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf ψ ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (p ≫ pullback.fst f ψ) ∧
      p ≫ pullback.snd f ψ = yoneda.map m ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf p := by
  obtain ⟨V, ψ, hψs, hψe⟩ := hY.exists_atlas
  obtain ⟨U₀, q₀, hq₀s, hq₀e⟩ := hX.exists_atlas
  have hrep : yoneda.relativelyRepresentable ψ := hψe.rep
  have sqU : IsPullback (yoneda.map (hrep.fst' (q₀ ≫ f)))
      (yoneda.map (hrep.snd (q₀ ≫ f))) ψ (q₀ ≫ f) := hrep.isPullback' (q₀ ≫ f)
  have hc : (yoneda.map (hrep.snd (q₀ ≫ f)) ≫ q₀) ≫ f
      = yoneda.map (hrep.fst' (q₀ ≫ f)) ≫ ψ := by
    rw [Category.assoc]; exact sqU.w.symm
  have hfst : pullback.lift _ _ hc ≫ pullback.fst f ψ
      = yoneda.map (hrep.snd (q₀ ≫ f)) ≫ q₀ := pullback.lift_fst _ _ hc
  have sqP : IsPullback (pullback.lift _ _ hc) (yoneda.map (hrep.snd (q₀ ≫ f)))
      (pullback.fst f ψ) q₀ := by
    refine IsPullback.of_right ?_ hfst (IsPullback.of_hasPullback f ψ).flip
    rw [pullback.lift_snd _ _ hc]
    exact sqU
  refine ⟨V, hrep.pullback (q₀ ≫ f), ψ, hrep.fst' (q₀ ≫ f), pullback.lift _ _ hc,
    hψs, hψe, ?_, pullback.lift_snd _ _ hc,
    presheaf_of_isPullback B S hS sqP.flip hq₀s, presheaf_of_isPullback B S hS sqP.flip hq₀e⟩
  rw [hfst]
  exact etale_comp_of_scheme B S hS _ q₀ (hψe.property (q₀ ≫ f) _ _ sqU) hq₀e

/-- Let `p : h_U ⟶ X ×[Y] h_V` lie over `m : U ⟶ V`. The kernel pair of `p` is the base change of
the relative diagonal of `f` to `U ×[V] U`. -/
private theorem exists_isPullback_kernelPair_diagonal_yoneda
    {V U R : BigFppfOver B S hS} (f : X ⟶ Y) (ψ : yoneda.obj V ⟶ Y) (m : U ⟶ V)
    (p : yoneda.obj U ⟶ pullback f ψ) (hpsnd : p ≫ pullback.snd f ψ = yoneda.map m)
    {k₁ k₂ : R ⟶ U} (sqR : IsPullback (yoneda.map k₁) (yoneda.map k₂) p p) :
    ∃ (hkm : k₁ ≫ m = k₂ ≫ m)
      (hθ : (yoneda.map (pullback.fst m m) ≫ p ≫ pullback.fst f ψ) ≫ f
        = (yoneda.map (pullback.snd m m) ≫ p ≫ pullback.fst f ψ) ≫ f),
      IsPullback (yoneda.map k₁ ≫ p ≫ pullback.fst f ψ) (yoneda.map (pullback.lift k₁ k₂ hkm))
        (pullback.diagonal f) (pullback.lift _ _ hθ) := by
  have hkm : k₁ ≫ m = k₂ ≫ m := by
    apply yoneda.map_injective
    have h := sqR.w =≫ pullback.snd f ψ
    simpa only [Category.assoc, hpsnd, Functor.map_comp] using h
  have hside : ∀ {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (t : Z ⟶ yoneda.obj U),
      (t ≫ p ≫ pullback.fst f ψ) ≫ f = (t ≫ p ≫ pullback.snd f ψ) ≫ ψ := by
    intro Z t
    simp only [Category.assoc]
    rw [pullback.condition]
  have hθ : (yoneda.map (pullback.fst m m) ≫ p ≫ pullback.fst f ψ) ≫ f
      = (yoneda.map (pullback.snd m m) ≫ p ≫ pullback.fst f ψ) ≫ f := by
    rw [hside, hside, hpsnd, ← Functor.map_comp, ← Functor.map_comp,
      pullback.condition (f := m) (g := m)]
  refine ⟨hkm, hθ, isPullback_kernelPair_diagonal (f := f) (ψ := ψ) (p := p) rfl hpsnd sqR
    (yoneda.map_isPullback (IsPullback.of_hasPullback m m)) ?_ ?_
    (pullback.lift_fst _ _ hθ) (pullback.lift_snd _ _ hθ)⟩
  · rw [← Functor.map_comp, pullback.lift_fst]
  · rw [← Functor.map_comp, pullback.lift_snd]

/-- A morphism `h_a ⟶ Z` lifts along a surjective étale `q : h_W ⟶ Z` after a surjective étale base
change of `a`. -/
private theorem exists_etale_lift {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {W a : BigFppfOver B S hS}
    {q : yoneda.obj W ⟶ Z}
    (hs : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q)
    (he : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf q) (h : yoneda.obj a ⟶ Z) :
    ∃ (a' : BigFppfOver B S hS) (c : a' ⟶ a) (v : a' ⟶ W),
      AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map c) ∧
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map c) ∧
      yoneda.map v ≫ q = yoneda.map c ≫ h :=
  have sq := he.rep.isPullback' h
  ⟨_, he.rep.snd h, he.rep.fst' h, hs.property _ _ _ sq, he.property _ _ _ sq, sq.w⟩

/-- Let `p : h_U ⟶ X ×[Y] h_V` be surjective and étale over `m : U ⟶ V`. A morphism `h_a ⟶ X ×[Y] X`
lifts to `U ×[V] U` after a surjective étale base change of `a`. -/
private theorem exists_etale_lift_kernelPair
    {V U a : BigFppfOver B S hS} {f : X ⟶ Y} {ψ : yoneda.obj V ⟶ Y} {m : U ⟶ V}
    {p : yoneda.obj U ⟶ pullback f ψ}
    (hψs : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hψe : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf ψ)
    (hpsnd : p ≫ pullback.snd f ψ = yoneda.map m)
    (hps : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    (hpe : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf p)
    {θ : yoneda.obj (pullback m m) ⟶ pullback f f}
    (hθ₁ : θ ≫ pullback.fst f f = yoneda.map (pullback.fst m m) ≫ p ≫ pullback.fst f ψ)
    (hθ₂ : θ ≫ pullback.snd f f = yoneda.map (pullback.snd m m) ≫ p ≫ pullback.fst f ψ)
    (g : yoneda.obj a ⟶ pullback f f) :
    ∃ (a' : BigFppfOver B S hS) (c : a' ⟶ a) (l : a' ⟶ pullback m m),
      AlgebraicGeometry.Surjective ((BigFppfOver.toScheme B S hS).map c) ∧
      AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map c) ∧
      yoneda.map l ≫ θ = yoneda.map c ≫ g := by
  obtain ⟨a₀, c₀, v, hs₀, he₀, e₀⟩ := exists_etale_lift B S hS hψs hψe (g ≫ pullback.fst f f ≫ f)
  have h₁ : (yoneda.map c₀ ≫ g ≫ pullback.fst f f) ≫ f = yoneda.map v ≫ ψ := by
    rw [e₀]; simp only [Category.assoc]
  have h₂ : (yoneda.map c₀ ≫ g ≫ pullback.snd f f) ≫ f = yoneda.map v ≫ ψ := by
    rw [e₀, pullback.condition]; simp only [Category.assoc]
  obtain ⟨a₁, c₁, w₁, hs₁, he₁, e₁⟩ := exists_etale_lift B S hS hps hpe (pullback.lift _ _ h₁)
  obtain ⟨a₂, c₂, w₂, hs₂, he₂, e₂⟩ :=
    exists_etale_lift B S hS hps hpe (yoneda.map c₁ ≫ pullback.lift _ _ h₂)
  have e₁' : yoneda.map (c₂ ≫ w₁) ≫ p = yoneda.map (c₂ ≫ c₁) ≫ pullback.lift _ _ h₁ := by
    simp only [Functor.map_comp, Category.assoc, e₁]
  have e₂' : yoneda.map w₂ ≫ p = yoneda.map (c₂ ≫ c₁) ≫ pullback.lift _ _ h₂ := by
    simp only [Functor.map_comp, Category.assoc, e₂]
  have hm : (c₂ ≫ w₁) ≫ m = w₂ ≫ m := yoneda.map_injective (by
    rw [yoneda.map_comp _ m, yoneda.map_comp _ m, ← hpsnd, reassoc_of% e₁', reassoc_of% e₂',
      pullback.lift_snd, pullback.lift_snd])
  refine ⟨a₂, c₂ ≫ c₁ ≫ c₀, pullback.lift _ _ hm, ?_, ?_, pullback.hom_ext ?_ ?_⟩
  · rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  · rw [Category.assoc, hθ₁, ← yoneda.map_comp_assoc, pullback.lift_fst, reassoc_of% e₁',
      pullback.lift_fst]
    simp only [Functor.map_comp, Category.assoc]
  · rw [Category.assoc, hθ₂, ← yoneda.map_comp_assoc, pullback.lift_snd, reassoc_of% e₂',
      pullback.lift_fst]
    simp only [Functor.map_comp, Category.assoc]

/-- Let `m : U ⟶ V` be unramified, and let `k₁, k₂ : R ⟶ U` agree over `V`. If `k₁` is étale, then
so is `R ⟶ U ×[V] U`. -/
private theorem etale_lift_of_unramified {V U R : BigFppfOver B S hS} {m : U ⟶ V}
    (hm : AlgebraicGeometry.Unramified ((BigFppfOver.toScheme B S hS).map m)) {k₁ k₂ : R ⟶ U}
    (hk : k₁ ≫ m = k₂ ≫ m)
    (hk₁ : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map k₁)) :
    AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map (pullback.lift k₁ k₂ hk)) := by
  have : AlgebraicGeometry.Unramified ((BigFppfOver.toScheme B S hS).map (pullback.fst m m)) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Unramified.{u})
      ((BigFppfOver.toScheme B S hS).map_isPullback (IsPullback.of_hasPullback m m)).flip hm
  have := AlgebraicGeometry.formallyUnramified_of_unramified
    ((BigFppfOver.toScheme B S hS).map (pullback.fst m m))
  have : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map (pullback.lift k₁ k₂ hk) ≫
      (BigFppfOver.toScheme B S hS).map (pullback.fst m m)) := by
    rwa [← Functor.map_comp, pullback.lift_fst]
  exact AlgebraicGeometry.Etale.of_comp _ ((BigFppfOver.toScheme B S hS).map (pullback.fst m m))

/-- The represented base changes of the relative diagonal of an unramified morphism of algebraic
spaces are étale. -/
theorem presheaf_etale_diagonal_of_isUnramified
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsUnramified B S hS f) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.diagonal f) := by
  obtain ⟨V, U, ψ, m, p, hψs, hψe, hqe, hpsnd, hps, hpe⟩ :=
    exists_etale_chart_over_target B S hS hX hY f
  have hm : AlgebraicGeometry.Unramified ((BigFppfOver.toScheme B S hS).map m) := by
    refine hf U V (p ≫ pullback.fst f ψ) ψ m hqe hψe ?_
    rw [← hpsnd, Category.assoc, Category.assoc, pullback.condition]
  obtain ⟨R, k₂, k₁', sqR⟩ := hpe.rep p
  obtain ⟨k₁, rfl⟩ := yoneda.map_surjective k₁'
  obtain ⟨hk, hθ, sqK⟩ := exists_isPullback_kernelPair_diagonal_yoneda B S hS f ψ m p hpsnd sqR
  have hkE := etale_lift_of_unramified B S hS hm hk (hpe.property p (yoneda.map k₂) k₁ sqR.flip)
  have hrep := relativelyRepresentable_pullbackDiagonal B S hS f hX
  refine presheaf_of_etale_cover B S hS _ hrep fun a g ↦ ?_
  obtain ⟨a', c, l, hs, he, hl⟩ := exists_etale_lift_kernelPair B S hS hψs hψe hpsnd hps hpe
    (pullback.lift_fst _ _ hθ) (pullback.lift_snd _ _ hθ) g
  have sqL := (yoneda.map_isPullback
    (IsPullback.of_hasPullback (pullback.lift k₁ k₂ hk) l)).paste_horiz sqK
  rw [hl] at sqL
  have : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine ⟨a', c, hs, he, property_of_isPullback_of_isPullback B S hS (hrep.isPullback _) sqL ?_⟩
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Etale.{u})
    ((BigFppfOver.toScheme B S hS).map_isPullback (IsPullback.of_hasPullback _ _)) hkE

/-- **Stacks 05W1, (1).** The relative diagonal of an unramified morphism of algebraic spaces is an
open immersion. See also [SGA, 1 I 3.4], [SGA, 3 XI 1.3]. -/
@[stacks 05W1 "part (1)", ega "IV 17.4.2" "a) ⇒ b)"]
theorem isOpenImmersion_diagonal_of_isUnramified
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y)
    (hf : IsUnramified B S hS f) :
    IsOpenImmersion B S hS (pullback.diagonal f) := by
  have hetale := presheaf_etale_diagonal_of_isUnramified B S hS hX hY f hf
  refine ⟨hetale.rep, fun a b gg fst snd hsq ↦ ?_⟩
  have : Mono ((BigFppfOver.toScheme B S hS).map snd) :=
    (presheaf_monomorphisms_pullbackDiagonal B S hS f hX).property gg fst snd hsq
  have : AlgebraicGeometry.Etale ((BigFppfOver.toScheme B S hS).map snd) :=
    hetale.property gg fst snd hsq
  have h := (AlgebraicGeometry.tfae_isOpenImmersion ((BigFppfOver.toScheme B S hS).map snd)).out 2 1
  exact h.1 ⟨inferInstance, inferInstance⟩

end AlgebraicGeometry.Space

end
