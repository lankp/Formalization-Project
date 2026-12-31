/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineEtaleDescent.lean and
StacksFrontier/AlgebraicGeometry/Descent/QuasiAffineFlatChartDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.AffineBaseQuasiCompactDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.OpenImmersionFlatChartDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ClosedImmersionLocalCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.ImmersionEtaleDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import SchemeTheory.Descent.QuasiAffineHullDescent
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite

/-!
# Effective descent of quasi-affine morphisms

Let `r : A ⟶ h_c` be a descent datum of quasi-affine morphisms along a morphism `q : c ⟶ a`
of affine objects of the big fppf site, surjective, flat and locally of finite presentation.  Then
`A ≅ h_v`, and `Γ(v, ⊤) = Γ(c, ⊤) ⊗ C` for an algebra `C` over `Γ(a, ⊤)`.  The descended sheaf is an
open subscheme of `Spec C`.

## Main results

* `AlgebraicGeometry.Space.exists_candidate_object_of_isPushout`: `Spec C` in the site.
* `AlgebraicGeometry.Space.presheaf_pullback_snd_isQuasiAffineHom_of_flatChart`: affine `a` and `c`.
* `AlgebraicGeometry.Space.isEffectiveDescentAlongSurjectiveEtale_isQuasiAffineHom`: surjective
  étale morphisms of the site.

## References

* [Stacks Project, Tag 0247](https://stacks.math.columbia.edu/tag/0247)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry

/-- Let `κ` be an uncountable strong limit cardinal and `V` a scheme of size less than `κ`.  If a
ring `C` embeds into `Γ(V, ⊤)`, then `Spec C` has size less than `κ`. -/
theorem Scheme.size_Spec_lt_of_injective_sections {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hsl : Cardinal.IsStrongPrelimit κ) {C : CommRingCat.{u}} {V : Scheme.{u}}
    {p : C ⟶ Γ(V, ⊤)} (hp : Function.Injective p.hom) (hV : V.size < κ) :
    (Spec C).size < κ := by
  rw [Scheme.size_Spec]
  refine max_lt hκ (lt_of_le_of_lt ?_ (hsl hV))
  exact (Cardinal.mk_le_of_injective hp).trans (V.mk_sections_le_two_pow_size ⊤)

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of schemes with `Z` affine, and
`Γ(Z, ⊤) ⟶ C ⟶ Γ(X, ⊤)` a factorization of the map on global sections.  Then `X ⟶ Spec C ⟶ Z` is
`f ≫ g`. -/
private theorem toSpecΓ_comp_eq_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) [IsAffine Z]
    {C : CommRingCat.{u}} {k : Γ(Z, ⊤) ⟶ C} {p : C ⟶ Γ(X, ⊤)}
    (h : g.appTop ≫ f.appTop = k ≫ p) :
    (X.toSpecΓ ≫ Spec.map p) ≫ Spec.map k ≫ Z.isoSpec.inv = f ≫ g := by
  have hSpec : Spec.map p ≫ Spec.map k = Spec.map f.appTop ≫ Spec.map g.appTop := by
    rw [← Spec.map_comp, ← Spec.map_comp, h]
  rw [Category.assoc, reassoc_of% hSpec, ← Scheme.toSpecΓ_naturality_assoc,
    ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- A ring map `C ⟶ Γ(X, ⊤)` that equalizes two morphisms to `X` on sections gives a morphism
`X ⟶ Spec C` that equalizes them. -/
private theorem comp_toSpecΓ_eq {X P : Scheme.{u}} {f g : P ⟶ X} {C : CommRingCat.{u}}
    {p : C ⟶ Γ(X, ⊤)} (h : p ≫ f.appTop = p ≫ g.appTop) :
    f ≫ X.toSpecΓ ≫ Spec.map p = g ≫ X.toSpecΓ ≫ Spec.map p := by
  rw [Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp,
    ← Spec.map_comp, h]

/-- Let `w : v ⟶ c` and `q : c ⟶ a` be morphisms of the site with `a` and `c` affine, and `Γ(v, ⊤)`
the pushout of `Γ(c, ⊤)` and `C` over `Γ(a, ⊤)`, for an injective ring map `C ⟶ Γ(v, ⊤)` that
equalizes `s` and `ρ₂ : P₂ ⟶ v` on sections.  Then `Spec C` is an object `T` of the site over `a`,
the canonical morphism `v ⟶ Spec C` is a morphism `v ⟶ T` over `a` that equalizes `s` and `ρ₂`, and
`Spec Γ(v, ⊤)` is the fibre product of `c` and `T` over `a`. -/
theorem exists_candidate_object_of_isPushout {v c a P₂ : BigFppfOver B S hS} (w : v ⟶ c)
    (q : c ⟶ a) (s ρ₂ : P₂ ⟶ v) (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c)) {C : CommRingCat.{u}}
    {kR : Γ((BigFppfOver.toScheme B S hS).obj a, ⊤) ⟶ C}
    {pR : C ⟶ Γ((BigFppfOver.toScheme B S hS).obj v, ⊤)} (hpinj : Function.Injective pR.hom)
    (po : IsPushout ((BigFppfOver.toScheme B S hS).map q).appTop kR
      ((BigFppfOver.toScheme B S hS).map w).appTop pR)
    (hinvR : pR ≫ ((BigFppfOver.toScheme B S hS).map s).appTop
      = pR ≫ ((BigFppfOver.toScheme B S hS).map ρ₂).appTop) :
    ∃ (T : BigFppfOver B S hS) (i : T ⟶ a) (kT : v ⟶ T)
      (p : Spec Γ((BigFppfOver.toScheme B S hS).obj v, ⊤) ⟶
        (BigFppfOver.toScheme B S hS).obj T),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ kT ≫ i = w ≫ q ∧
        s ≫ kT = ρ₂ ≫ kT ∧
        (BigFppfOver.toScheme B S hS).map kT
          = ((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ p ∧
        IsPullback (Spec.map ((BigFppfOver.toScheme B S hS).map w).appTop
            ≫ ((BigFppfOver.toScheme B S hS).obj c).isoSpec.inv) p
          ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map i) := by
  have hCmem : B.Contains (Spec C) :=
    Scheme.size_Spec_lt_of_injective_sections B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit
      hpinj v.left.property
  have hkvi := toSpecΓ_comp_eq_comp ((BigFppfOver.toScheme B S hS).map w)
    ((BigFppfOver.toScheme B S hS).map q) po.w
  rw [← Functor.map_comp] at hkvi
  refine ⟨siteObject B S hS hCmem ((Spec.map kR
      ≫ ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv) ≫ B.inclusion.map a.hom),
    Over.homMk (ObjectProperty.homMk (Spec.map kR
      ≫ ((BigFppfOver.toScheme B S hS).obj a).isoSpec.inv))
      (by apply ObjectProperty.hom_ext; rfl),
    BigFppfOver.homMk B S hS hCmem _
      (((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ Spec.map pR)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ B.inclusion.map a.hom) hkvi).trans
        (BigFppfOver.toScheme_map_comp_hom (w ≫ q)))),
    Spec.map pR, inferInstanceAs (IsAffine (Spec C)), ?_, ?_, rfl, ?_⟩
  · refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp]
    exact hkvi
  · refine (BigFppfOver.toScheme B S hS).map_injective ?_
    simp only [Functor.map_comp]
    exact comp_toSpecΓ_eq hinvR
  · exact (po.op.map Scheme.Spec).flip.of_iso (Iso.refl _)
      ((BigFppfOver.toScheme B S hS).obj c).isoSpec.symm (Iso.refl _)
      ((BigFppfOver.toScheme B S hS).obj a).isoSpec.symm (Category.id_comp _).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Scheme.isoSpec_inv_naturality _) (Category.id_comp _).symm

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
    {A : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A ⟶ X} {r : A ⟶ yoneda.obj c}

/-- Let `e : A ≅ h_v` be a descent datum over `w : v ⟶ c`, and `s : c ×[a] v ⟶ v` its action.  If
`k : v ⟶ T` equalizes `s` and the projection, then any two morphisms to `v` that agree over `X` and
over `a` agree after `k`. -/
private theorem comp_eq_comp_of_descentAction {v P₂ T : BigFppfOver B S hS} {w : v ⟶ c}
    {e : A ≅ yoneda.obj v} (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hew : e.hom ≫ yoneda.map w = r)
    {ρ₁ : P₂ ⟶ c} {ρ₂ s : P₂ ⟶ v} (sq₂ : IsPullback ρ₁ ρ₂ q (w ≫ q)) (hs₁ : s ≫ w = ρ₁)
    (hs₂ : yoneda.map s ≫ e.inv ≫ m = yoneda.map ρ₂ ≫ e.inv ≫ m) {k : v ⟶ T}
    (hk : s ≫ k = ρ₂ ≫ k) ⦃W : BigFppfOver B S hS⦄ (ζ₁ ζ₂ : W ⟶ v)
    (hm : yoneda.map ζ₁ ≫ e.inv ≫ m = yoneda.map ζ₂ ≫ e.inv ≫ m)
    (hq : ζ₁ ≫ w ≫ q = ζ₂ ≫ w ≫ q) : ζ₁ ≫ k = ζ₂ ≫ k := by
  have vsq : IsPullback (e.inv ≫ m) (yoneda.map w) f (yoneda.map q ≫ h) :=
    sq.of_iso e (Iso.refl X) (Iso.refl _) (Iso.refl Y) (by simp) (by simp [hew]) (by simp) (by simp)
  have cond : (ζ₁ ≫ w) ≫ q = ζ₂ ≫ w ≫ q := by rwa [Category.assoc]
  have hu : sq₂.lift (ζ₁ ≫ w) ζ₂ cond ≫ s = ζ₁ := by
    refine descentAction_unique vsq ?_ ?_
    · rw [Category.assoc, hs₁, sq₂.lift_fst]
    · rw [Functor.map_comp, Category.assoc, hs₂, ← Category.assoc, ← Functor.map_comp,
        sq₂.lift_snd, hm]
  rw [← hu, Category.assoc, hk, ← Category.assoc, sq₂.lift_snd]

/-- Let `A ≅ h_v` be a descent datum along `q : c ⟶ a`, and `k : v ⟶ T` a morphism over `a` with
`A ⟶ X ×[Y] h_a ⟶ h_T` equal to `k`.  Then `h_v ⟶ h_{c ×[a] T}` is the base change of the morphism
`X ×[Y] h_a ⟶ h_T`. -/
private theorem isPullback_lift_of_comp_eq {v T : BigFppfOver B S hS} {w : v ⟶ c}
    {i : T ⟶ a} {k : v ⟶ T} (hki : k ≫ i = w ≫ q) {e : A ≅ yoneda.obj v}
    (hew : e.hom ≫ yoneda.map w = r) {κ : A ⟶ pullback f h}
    (sq : IsPullback κ r (pullback.snd f h) (yoneda.map q)) {g : pullback f h ⟶ yoneda.obj T}
    (hgκ : κ ≫ g = e.hom ≫ yoneda.map k) (hg : g ≫ yoneda.map i = pullback.snd f h) :
    IsPullback κ (e.hom ≫ yoneda.map (pullback.lift w k hki.symm)) g
      (yoneda.map (pullback.snd q i)) := by
  refine IsPullback.of_bot ?_ ?_ (((IsPullback.of_hasPullback q i).map yoneda).flip)
  · rwa [Category.assoc, ← Functor.map_comp, pullback.lift_fst, hew, hg]
  · rw [hgκ, Category.assoc, ← Functor.map_comp, pullback.lift_snd]

/-- Let `v ⟶ Spec Γ(v, ⊤)` be an open immersion and `Spec Γ(v, ⊤)` the fibre product of `c` and `T`
over `a`.  Then `v ⟶ c ×[a] T` is an open immersion. -/
private theorem isOpenImmersion_map_lift {v T : BigFppfOver B S hS} {w : v ⟶ c} {i : T ⟶ a}
    {k : v ⟶ T} (hki : k ≫ i = w ≫ q) [IsAffine ((BigFppfOver.toScheme B S hS).obj c)]
    [_root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).obj v).toSpecΓ]
    {p : Spec Γ((BigFppfOver.toScheme B S hS).obj v, ⊤) ⟶ (BigFppfOver.toScheme B S hS).obj T}
    (hk : (BigFppfOver.toScheme B S hS).map k =
      ((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ p)
    (sq : IsPullback (Spec.map ((BigFppfOver.toScheme B S hS).map w).appTop
      ≫ ((BigFppfOver.toScheme B S hS).obj c).isoSpec.inv) p
      ((BigFppfOver.toScheme B S hS).map q) ((BigFppfOver.toScheme B S hS).map i)) :
    _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (pullback.lift w k hki.symm)) := by
  have csq := (IsPullback.of_hasPullback q i).map (BigFppfOver.toScheme B S hS)
  have hcomp : (BigFppfOver.toScheme B S hS).map (pullback.lift w k hki.symm)
      = ((BigFppfOver.toScheme B S hS).obj v).toSpecΓ ≫ (sq.isoIsPullback _ _ csq).hom := by
    refine csq.hom_ext ?_ ?_
    · rw [← Functor.map_comp, pullback.lift_fst, Category.assoc, sq.isoIsPullback_hom_fst,
        ← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
    · rw [← Functor.map_comp, pullback.lift_snd, Category.assoc, sq.isoIsPullback_hom_snd, hk]
  rw [hcomp]
  infer_instance

/-- Let `A ≅ h_v ⟶ h_c` be an open immersion, and the base change of a morphism `g : F ⟶ h_a` from a
sheaf along a morphism `q : c ⟶ a` that is surjective, flat and locally of finite presentation.
Then `g` is an open immersion. -/
private theorem presheaf_isOpenImmersion_of_isPullback {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) {g : F ⟶ yoneda.obj a} {κ : A ⟶ F}
    {v : BigFppfOver B S hS} (e : A ≅ yoneda.obj v) {θ : v ⟶ c}
    (hθ : _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map θ))
    (sq : IsPullback κ (e.hom ≫ yoneda.map θ) g (yoneda.map q))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q)) :
    (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g := by
  have _ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  exact MorphismProperty.snd_of_isPullback (IsPullback.id_horiz g) (IsPullback.of_hasPullback _ _)
    (presheaf_pullback_snd_isOpenImmersion_of_flatChart (h := 𝟙 (yoneda.obj a)) hF
      (BigFppfOver.isSheaf_yoneda_obj B S hS a) (by rwa [Category.comp_id]) hqs hqf hqp
      (MorphismProperty.RespectsIso.precomp _ e.hom _
        ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2 hθ)))

/-- Let `g : F ⟶ h_T` be an open immersion with `T` affine and `h_v ⟶ F` the base change of a
surjective morphism `T' ⟶ T`.  If `v` is quasi-compact and `T ⟶ a` a morphism to an affine object,
then `F ⟶ h_T ⟶ h_a` is quasi-affine. -/
private theorem presheaf_isQuasiAffineHom_comp_of_isOpenImmersion
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {v T T' : BigFppfOver B S hS} {g : F ⟶ yoneda.obj T}
    (hg : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsOpenImmersion.{u})
      (BigFppfOver.toScheme B S hS)).presheaf g)
    {t : T' ⟶ T} (ht : Surjective ((BigFppfOver.toScheme B S hS).map t))
    {κ : yoneda.obj v ⟶ F} {θ : v ⟶ T'} (sq : IsPullback κ (yoneda.map θ) g (yoneda.map t))
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj v)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a)) (i : T ⟶ a) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (g ≫ yoneda.map i) := by
  have _hqari := isQuasiAffineHom_respectsIso.{u}
  have _hri : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))).RespectsIso :=
    (MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) _).respectsIso
  obtain ⟨b, i₀, hi₀, j, hj⟩ : ∃ (b : BigFppfOver B S hS) (i₀ : b ⟶ T),
      _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map i₀) ∧
      ∃ j : F ≅ yoneda.obj b, j.hom ≫ yoneda.map i₀ = g :=
    ⟨_, _, hg.property_snd (𝟙 (yoneda.obj T)), descentObjIso hg.rep, descentObjIso_hom_comp hg.rep⟩
  obtain ⟨ψ, hψ⟩ := yoneda.map_surjective (κ ≫ j.hom)
  have sqψ : IsPullback (yoneda.map ψ) (yoneda.map θ) (yoneda.map i₀) (yoneda.map t) :=
    sq.of_iso (Iso.refl _) j (Iso.refl _) (Iso.refl _) (by simp [hψ]) (by simp) (by simp [hj])
      (by simp)
  have hψs : Surjective ((BigFppfOver.toScheme B S hS).map ψ) := MorphismProperty.of_isPullback
    ((IsPullback.of_map_of_faithful yoneda sqψ).map (BigFppfOver.toScheme B S hS)).flip ht
  have _ : CompactSpace ((BigFppfOver.toScheme B S hS).obj b) :=
    ⟨by rw [← Set.range_eq_univ.2 hψs.surj]; exact isCompact_range (Scheme.Hom.continuous _)⟩
  rw [← hj, Category.assoc, ← Functor.map_comp]
  exact MorphismProperty.RespectsIso.precomp _ j.hom _
    ((BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS _ _).2
      (isQuasiAffineHom_of_isQuasiAffine _
        (Scheme.IsQuasiAffine.of_isImmersion ((BigFppfOver.toScheme B S hS).map i₀)) ha))

/-- Let `r : A ⟶ h_c` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`,
for a morphism `q : c ⟶ a` of affine objects that is surjective, flat and locally of finite
presentation.  If `r` is quasi-affine, then so is `X ×[Y] h_a ⟶ h_a`.  See [Stacks, Tag 0247]. -/
theorem presheaf_pullback_snd_isQuasiAffineHom_of_flatChart
    (hXs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q))
    (hqp : LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map q))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) := by
  obtain ⟨v, w, e, hwqa, hew, P₂, ρ₁, ρ₂, s, sq₂, hs₁, hs₂, Cr, kR, pR, hpinj, po, hinvR⟩ :=
    exists_descentHullPushout_of_isPullback sq hr ha hc hqs hqf
  have _ : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj v) :=
    (isQuasiAffineHom_iff_isQuasiAffine _).1 hwqa
  have _ := ((isQuasiAffineHom_iff_toSpecΓ ((BigFppfOver.toScheme B S hS).map w)).1 hwqa).1
  obtain ⟨T, i, kT, pT, _, hki, hsk, hFkT, hspec⟩ :=
    exists_candidate_object_of_isPushout w q s ρ₂ ha hc hpinj po hinvR
  have hw : m ≫ f = (r ≫ yoneda.map q) ≫ h := by rw [sq.w, Category.assoc]
  obtain ⟨g, hgκ, hg⟩ := exists_comparison_of_invariant
    ((IsPullback.of_hasPullback f h).lift_fst _ _ hw)
    ((IsPullback.of_hasPullback f h).lift_snd _ _ hw)
    (isLocallySurjective_datumToPullback_of_flat sq hqs hqf hqp) hki e hew
    (comp_eq_comp_of_descentAction sq hew sq₂ hs₁ hs₂ hsk)
  have sq' := isPullback_lift_of_comp_eq hki hew (sq.of_right' (IsPullback.of_hasPullback f h))
    hgκ hg
  have csq := (IsPullback.of_hasPullback q i).map (BigFppfOver.toScheme B S hS)
  have hgoi := presheaf_isOpenImmersion_of_isPullback
    (BigFppfOver.isSheaf_pullback_yoneda_obj f h hXs hYs) e
    (isOpenImmersion_map_lift hki hFkT hspec) sq' (MorphismProperty.of_isPullback csq hqs)
    (MorphismProperty.of_isPullback csq hqf) (MorphismProperty.of_isPullback csq hqp)
  rw [← hg]
  exact presheaf_isQuasiAffineHom_comp_of_isOpenImmersion hgoi
    (MorphismProperty.of_isPullback csq hqs) (θ := pullback.lift w kT hki.symm)
    (κ := e.inv ≫ (IsPullback.of_hasPullback f h).lift _ _ hw)
    (sq'.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp))
    ha i

/-- Let `r : A ⟶ h_c` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`,
for a surjective étale morphism `q : c ⟶ a` of affine objects.  If `r` is quasi-affine, then so is
`X ×[Y] h_a ⟶ h_a`. -/
theorem presheaf_pullback_snd_isQuasiAffineHom_of_affineBase
    (hXs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hYs : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f h) :=
  presheaf_pullback_snd_isQuasiAffineHom_of_flatChart hXs hYs ha hc hqs inferInstance inferInstance
    sq hr

/-- Let `P` be a property that is Zariski local on the target, and `π : F ⟶ h_a` a representable
morphism.  If for every affine `V` over `a` the base change of `π` is `h_W ⟶ h_V` for a morphism
`W ⟶ V` with `P`, then `π` has `P`. -/
theorem presheaf_of_forall_isAffine {P : MorphismProperty Scheme.{u}} [IsZariskiLocalAtTarget P]
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π : F ⟶ yoneda.obj a}
    (hπ : yoneda.relativelyRepresentable π)
    (H : ∀ {V : BigFppfOver B S hS} (u : V ⟶ a), IsAffine ((BigFppfOver.toScheme B S hS).obj V) →
      ∃ (W : BigFppfOver B S hS) (pr : W ⟶ V) (k : yoneda.obj W ⟶ F),
        IsPullback k (yoneda.map pr) π (yoneda.map u) ∧
          P ((BigFppfOver.toScheme B S hS).map pr)) :
    (P.inverseImage (BigFppfOver.toScheme B S hS)).presheaf π := by
  have _ := MorphismProperty.RespectsIso.inverseImage P (BigFppfOver.toScheme B S hS)
  refine MorphismProperty.relative_of_snd hπ fun Z g ↦ ?_
  obtain ⟨g, rfl⟩ := yoneda.map_surjective g
  refine IsZariskiLocalAtTarget.of_iSup_eq_top
    (fun U : ((BigFppfOver.toScheme B S hS).obj Z).affineOpens ↦
      (U.1 : ((BigFppfOver.toScheme B S hS).obj Z).Opens)) (iSup_affineOpens_eq_top _) fun U ↦ ?_
  obtain ⟨V, u, _, hrange, hV⟩ := BigFppfOver.exists_affineOpen_restrict B S hS Z U
  obtain ⟨W, pr, k, hpb, hP⟩ := H (u ≫ g) hV
  rw [← show ((BigFppfOver.toScheme B S hS).map u).opensRange = U.1 from
    TopologicalSpace.Opens.ext hrange]
  refine (MorphismProperty.arrow_mk_iso_iff P (morphismRestrictOpensRange _ _)).mpr ?_
  rw [Functor.map_comp] at hpb
  have sq := hpb.of_right' (hπ.isPullback (yoneda.map g))
  obtain ⟨t, ht⟩ := yoneda.map_surjective ((hπ.isPullback (yoneda.map g)).lift k
    (yoneda.map pr ≫ yoneda.map u) (by rw [hpb.w, Category.assoc]))
  rw [← ht] at sq
  exact MorphismProperty.snd_of_isPullback (IsPullback.of_hasPullback _ _)
    ((IsPullback.of_map_of_faithful yoneda sq).map (BigFppfOver.toScheme B S hS)) hP

/-- Let `r : A ⟶ h_c` be the base change of a morphism of sheaves `f : X ⟶ Y` along `h_c ⟶ h_a ⟶ Y`,
for a surjective étale morphism `c ⟶ a`.  If `r` is quasi-affine, then so is `X ×[Y] h_V ⟶ h_V` for
every affine `V` over `a`. -/
private theorem presheaf_pullback_snd_isQuasiAffineHom_of_isAffine
    (hX : Presheaf.IsSheaf (BigFppfOver.topology B S hS) X)
    (hY : Presheaf.IsSheaf (BigFppfOver.topology B S hS) Y)
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqe : Etale ((BigFppfOver.toScheme B S hS).map q))
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r) {V : BigFppfOver B S hS} (u : V ⟶ a)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (pullback.snd f (yoneda.map u ≫ h)) := by
  have _ := isQuasiAffineHom_respectsIso.{u}
  have _ := preservesLimitsOfShape_walkingCospan_toScheme B S hS
  have hstable := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  have hsq := (IsPullback.of_hasPullback q u).map (BigFppfOver.toScheme B S hS)
  obtain ⟨c₁, p, hc₁, hps, hpe, -⟩ :=
    BigFppfOver.exists_affine_surjective_etale_refinement hV (pullback.snd q u)
      (MorphismProperty.of_isPullback hsq hqs) (MorphismProperty.of_isPullback hsq hqe)
  have sq' := (IsPullback.of_hasPullback _ (yoneda.map p)).paste_horiz
    (isPullback_restrict_of_isPullback sq u)
  rw [← Category.assoc (yoneda.map p), ← Functor.map_comp] at sq'
  exact presheaf_pullback_snd_isQuasiAffineHom_of_affineBase hX hY hV hc₁ hps hpe sq'
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _)
      (MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hr))

/-- Quasi-affine morphisms of schemes descend effectively along surjective étale morphisms of the
big fppf site of `S`. -/
@[stacks 0247 "effective descent along a surjective étale chart of the site",
  sga "1 VIII 7.9" "surjective étale cover"]
theorem isEffectiveDescentAlongSurjectiveEtale_isQuasiAffineHom
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    IsEffectiveDescentAlongSurjectiveEtale B S hS
      (@_root_.AlgebraicGeometry.IsQuasiAffineHom.{u} : MorphismProperty Scheme.{u}) := by
  have _ := isQuasiAffineHom_respectsIso.{u}
  intro X Y f hX hY a c h q hqs hqe A m r sq hr
  have key {V : BigFppfOver B S hS} (u : V ⟶ a)
      (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V)) :=
    exists_isPullback_restrict_of_presheaf f h u
      (presheaf_pullback_snd_isQuasiAffineHom_of_isAffine hX hY hqs hqe sq hr u hV)
  obtain ⟨W, k, hk, hsurj, -⟩ := exists_affineOpen_cover_isPullback (pullback.snd f h) key
  obtain ⟨μ, hμ, hbound⟩ := exists_size_bound_of_descentDatum f h q hqs hqe m r sq hr.rep
  exact presheaf_of_forall_isAffine (relativelyRepresentable_pullback_snd f h
    (isRepresentable_of_zariskiCover_of_size_le B S hS
      (BigFppfOver.isSheaf_pullback_yoneda_obj f h hX hY)
      (((BigFppfOver.toScheme B S hS).obj a).mk_affineOpens_le_size.trans_lt a.left.property)
      hμ W (fun U ↦ hbound (W U) (k U) (hk U)) k hk hsurj)) key

end Space

end AlgebraicGeometry
