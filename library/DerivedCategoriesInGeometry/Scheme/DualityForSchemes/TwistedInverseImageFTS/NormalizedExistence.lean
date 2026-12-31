/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/NormalizedExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import SchemeTheory.LimitsOfSchemes.SchemeRestriction
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ClosedImmersionUpperShriekDualizing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.NormalizedUniqueness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekAffineComparison.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.GlueingComplexes.SchemeOpenSystemLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpens
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedDualizingTransitivity
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism

/-!
# Existence of normalized dualizing complexes

Let `S` be Noetherian with a dualizing complex `ω_S^•` and `X` of finite type over `S`. For the
upper shriek formalism of a choice of compactifications, the local models `ω_W^• = (W → S)^! ω_S^•`
on the opens `W ⊆ X` separated over `S`, with the canonical comparisons `ω_W^•|_{W'} ≅ ω_{W'}^•`,
form a system of locally given objects. Their negative self-Ext vanishes, `ω_W^•` being dualizing,
so they glue along a finite covering of `X` by opens separated over `S` ([Stacks, Tag 08DG]). The
glued complex `K` comes with isomorphisms `α_W : K|_W ≅ ω_W^•` for *every* open `W` separated over
`S`, compatible with restriction: restricting it to the members of a covering gives a dualizing
complex normalized relative to `ω_S^•` and that covering ([Stacks, Tag 0AU9]).

## Main definitions

* `DCAG.Duality.NormalizedOnOpens`: a dualizing complex normalized relative to `ω_S^•`, with
  isomorphisms `K|_W ≅ ω_W^•` for every open `W` separated over `S`.
* `DCAG.Duality.normalizedDualizingComplexOfCompactifications`: the dualizing complex `ω_X^•`
  normalized relative to `ω_S^•` ([Stacks, Tag 0AUA]), for the upper shriek functors of
  compactifications.

## Main results

* `DCAG.Duality.eq_zero_shift_one_of_isDualizingComplex`: `Ext^{-1}(K, K) = 0` for a dualizing
  complex `K`.
* `DCAG.Duality.UpperShriek.exists_localIso_ofCompactifications`: a complex with compatible
  identifications `K|_W ≅ ω_W^•` for every open `W` separated over `S`.
* `DCAG.Duality.NormalizedOnOpens.existsUnique_iso_ofCompactifications`: the dualizing complex
  normalized relative to `ω_S^•` is unique up to unique isomorphism.

## References

* [Stacks Project, Tag 0AU8](https://stacks.math.columbia.edu/tag/0AU8)
* [Stacks Project, Tag 0AU9](https://stacks.math.columbia.edu/tag/0AU9)
* [Stacks Project, Tag 0AUA](https://stacks.math.columbia.edu/tag/0AUA)
* [Stacks Project, Tag 08DG](https://stacks.math.columbia.edu/tag/08DG)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.DerivedModel (derivedPullbackCongr)
open DCAG.DerivedPullback.Composition (derivedPullbackCompIsoCanonical)

universe u w

namespace DCAG.Duality

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

/-- **A dualizing complex has no `Ext^{-1}`**: every morphism `K[1] ⟶ K` vanishes. This is
`DCAG.Duality.eq_zero_of_isDualizingComplex` on the open `X`, restriction to which is an
equivalence. -/
theorem eq_zero_shift_one_of_isDualizingComplex {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) (g : K⟦(1 : ℤ)⟧ ⟶ K) :
    g = 0 := by
  let L := DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
    (⊤ : X.Opens).ι.toLRSHom.toShHom
  have h0 := eq_zero_of_isDualizingComplex K hK ⊤ ((L.commShiftIso (1 : ℤ)).inv.app K ≫ L.map g)
  have hLg : L.map g = 0 :=
    (Iso.hom_inv_id_app_assoc (L.commShiftIso (1 : ℤ)) K (L.map g)).symm.trans
      ((congrArg (fun t => (L.commShiftIso (1 : ℤ)).hom.app K ≫ t) h0).trans comp_zero)
  exact (DCAG.Cohomology.GlueingComplexes.bijective_map_top (K⟦(1 : ℤ)⟧) K).1
    (hLg.trans (Functor.map_zero _ _ _).symm)

end Standard

namespace UpperShriek

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))
  {X S : Scheme.{u}} {p : X ⟶ S} (hp : IsFiniteTypeOverNoetherian p)
  (ωS : quasiCoherentDerivedCategoryPlusOfModel S)

/-- The canonical comparison `ω_W^•|_{W'} ≅ ω_{W'}^•` of the local models on opens `W' ≤ W`
separated over `S`, restriction being derived pullback. -/
def localModelPullbackIso {W' W : X.Opens} (h : W' ≤ W) (hW : IsShriekable (W.ι ≫ p))
    (hW' : IsShriekable (W'.ι ≫ p)) :
    (derivedPullback (X.homOfLE h)).obj ((shriekOf c (W.ι ≫ p) hW).obj ωS).obj.obj ≅
      ((shriekOf c (W'.ι ≫ p) hW').obj ωS).obj.obj :=
  (pullbackOpenIso c (X.homOfLE h) (hp.isShriekable_homOfLE h)
      ((shriekOf c (W.ι ≫ p) hW).obj ωS)).symm ≪≫
    (ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso
      ((factorIsoOf c (X.homOfLE_ι_assoc h p) (hp.isShriekable_homOfLE h) hW hW').app ωS).symm

/-- The isomorphism `j^! = Lj^*` for an open immersion `j` is natural. -/
private theorem pullbackOpenIso_hom_naturality {U V : Scheme.{u}} {j : U ⟶ V}
    (hj : IsShriekable j) [IsOpenImmersion j] {A B : quasiCoherentDerivedCategoryPlusOfModel V}
    (f : A ⟶ B) :
    ((shriekOf c j hj).map f).hom.hom ≫ (pullbackOpenIso c j hj B).hom =
      (pullbackOpenIso c j hj A).hom ≫ (derivedPullback j).map f.hom.hom :=
  congrArg (fun g => g.hom) ((shriekOfIsoPullbackOfIsOpenImmersion c j hj).hom.naturality f)

/-- For open immersions with `h ≫ j = k`, the isomorphisms `h^! = Lh^*`, `j^! = Lj^*` and
`k^! = Lk^*` are compatible with `k^! ≅ h^! ∘ j^!` and `Lk^* ≅ Lh^* ∘ Lj^*`. -/
private theorem pullbackOpenIso_hom_comp {U V W : Scheme.{u}} {h : U ⟶ V} {j : V ⟶ W} {k : U ⟶ W}
    (e : h ≫ j = k) (hh : IsShriekable h) (hj : IsShriekable j) (hk : IsShriekable k)
    [IsOpenImmersion h] [IsOpenImmersion j] [IsOpenImmersion k]
    (K : quasiCoherentDerivedCategoryPlusOfModel W) :
    (pullbackOpenIso c k hk K).hom =
      ((factorIsoOf c e hh hj hk).hom.app K).hom.hom ≫
        (pullbackOpenIso c h hh ((shriekOf c j hj).obj K)).hom ≫
        (derivedPullback h).map (pullbackOpenIso c j hj K).hom ≫
        (derivedPullbackCompIsoCanonical h.toLRSHom.toShHom j.toLRSHom.toShHom ≪≫
          derivedPullbackCongr (congrArg (fun m : U ⟶ W ↦ m.toLRSHom.toShHom) e)).hom.app
            K.obj.obj :=
  congrArg (fun f => f.hom) (shriekOfIsoPullbackOfIsOpenImmersion_factorIso c e hh hj hk K)

private theorem cocycle_shriek_chase {D D' : Type*} [Category D] [Category D'] (R : D' ⥤ D)
    {ω₃ a b c' z₃ : D} {s₁ s₂ s₃ : D'}
    (Φ₃ : ω₃ ≅ c') (Φ₁ : ω₃ ≅ a) (G₁ : a ≅ b) (F₁₂ : c' ≅ b) (P₃ : c' ≅ z₃)
    (P₁a : a ≅ R.obj s₁) (P₁b : b ≅ R.obj s₂) (Φ₂ : s₁ ≅ s₂) (P₂ : s₂ ≅ s₃) (cc : R.obj s₃ ≅ z₃)
    (hassoc : Φ₁.hom ≫ G₁.hom = Φ₃.hom ≫ F₁₂.hom)
    (hnat : G₁.hom ≫ P₁b.hom = P₁a.hom ≫ R.map Φ₂.hom)
    (hbridge : P₃.hom = F₁₂.hom ≫ P₁b.hom ≫ R.map P₂.hom ≫ cc.hom) :
    P₃.inv ≫ Φ₃.inv = cc.inv ≫ R.map (P₂.inv ≫ Φ₂.inv) ≫ P₁a.inv ≫ Φ₁.inv := by
  have key : (Φ₁ ≪≫ P₁a ≪≫ R.mapIso (Φ₂ ≪≫ P₂) ≪≫ cc).hom = (Φ₃ ≪≫ P₃).hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
    rw [hbridge, ← reassoc_of% hassoc, reassoc_of% hnat]
  have := congrArg Iso.inv (Iso.ext key)
  simp only [Iso.trans_inv, Functor.mapIso_inv, Category.assoc] at this
  rw [← this, Functor.map_comp, Category.assoc]

/-- The comparisons of the local models satisfy the cocycle condition: this is the associativity of
the isomorphisms `(g ∘ f)^! ≅ f^! ∘ g^!` ([Stacks, Tag 0ATY]), read through `j^! = Lj^*` for open
immersions. -/
theorem localModelPullbackIso_cocycle {W'' W' W : X.Opens} (h₁ : W'' ≤ W') (h₂ : W' ≤ W)
    (hW : IsShriekable (W.ι ≫ p)) (hW' : IsShriekable (W'.ι ≫ p))
    (hW'' : IsShriekable (W''.ι ≫ p)) :
    (localModelPullbackIso c hp ωS (h₁.trans h₂) hW hW'').hom =
      (derivedPullbackCompIsoCanonical (X.homOfLE h₁).toLRSHom.toShHom
          (X.homOfLE h₂).toLRSHom.toShHom ≪≫
        derivedPullbackCongr (congrArg (fun m : W''.toScheme ⟶ W.toScheme ↦ m.toLRSHom.toShHom)
          (X.homOfLE_homOfLE h₁ h₂))).inv.app ((shriekOf c (W.ι ≫ p) hW).obj ωS).obj.obj ≫
        (derivedPullback (X.homOfLE h₁)).map (localModelPullbackIso c hp ωS h₂ hW hW').hom ≫
          (localModelPullbackIso c hp ωS h₁ hW' hW'').hom := by
  have hh₁ := hp.isShriekable_homOfLE h₁
  have hh₂ := hp.isShriekable_homOfLE h₂
  have hh₃ := hp.isShriekable_homOfLE (h₁.trans h₂)
  have e₁ := X.homOfLE_ι_assoc h₁ p
  have e₂ := X.homOfLE_ι_assoc h₂ p
  have e₃ := X.homOfLE_ι_assoc (h₁.trans h₂) p
  let K := (shriekOf c (W.ι ≫ p) hW).obj ωS
  have hassoc := congrArg (fun t => t.hom.hom) (factorIsoOf_assoc c (X.homOfLE_homOfLE h₁ h₂) e₂
    e₃ e₁ hh₁ hh₂ hW hh₃ hW' hW'' ωS)
  exact cocycle_shriek_chase (derivedPullback (X.homOfLE h₁))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso ((factorIsoOf c e₃ hh₃ hW hW'').app ωS))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso ((factorIsoOf c e₁ hh₁ hW' hW'').app ωS))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso
      ((shriekOf c (X.homOfLE h₁) hh₁).mapIso ((factorIsoOf c e₂ hh₂ hW hW').app ωS)))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso
      ((factorIsoOf c (X.homOfLE_homOfLE h₁ h₂) hh₁ hh₂ hh₃).app K))
    (pullbackOpenIso c (X.homOfLE (h₁.trans h₂)) hh₃ K)
    (pullbackOpenIso c (X.homOfLE h₁) hh₁ ((shriekOf c (W'.ι ≫ p) hW').obj ωS))
    (pullbackOpenIso c (X.homOfLE h₁) hh₁ ((shriekOf c (X.homOfLE h₂) hh₂).obj K))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso ((factorIsoOf c e₂ hh₂ hW hW').app ωS))
    (pullbackOpenIso c (X.homOfLE h₂) hh₂ K)
    ((derivedPullbackCompIsoCanonical (X.homOfLE h₁).toLRSHom.toShHom
          (X.homOfLE h₂).toLRSHom.toShHom ≪≫
        derivedPullbackCongr (congrArg (fun m : W''.toScheme ⟶ W.toScheme ↦ m.toLRSHom.toShHom)
          (X.homOfLE_homOfLE h₁ h₂))).app K.obj.obj)
    hassoc (pullbackOpenIso_hom_naturality c hh₁ ((factorIsoOf c e₂ hh₂ hW hW').hom.app ωS))
    (pullbackOpenIso_hom_comp c (X.homOfLE_homOfLE h₁ h₂) hh₁ hh₂ hh₃ K)

/-- An isomorphism of `D⁺_QCoh` given by an isomorphism of the underlying objects of `D(𝒪_X)`. -/
abbrev plusIsoMk {Z : Scheme.{u}} {A B : quasiCoherentDerivedCategoryPlusOfModel Z}
    (e : A.obj.obj ≅ B.obj.obj) : A ≅ B :=
  ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)

private theorem restrict_localIso_chase {C D : Type*} [Category C] [Category D] (L : C ⥤ D)
    {k₀ k₁ k₃ o₁ o₂ : D} {y w ω : C} (F₁ : k₀ ⟶ k₁) (ρa : k₁ ≅ L.obj y) (ρω : o₁ ≅ L.obj ω)
    (Φ : o₂ ≅ o₁) (cc : L.obj w ≅ k₃) (ρW : y ⟶ w) (aW : w ⟶ ω) (x : k₁ ⟶ o₁)
    (aW' : k₃ ⟶ o₂) (ρW' : k₀ ⟶ k₃)
    (hnat : x ≫ ρω.hom = ρa.hom ≫ L.map (ρW ≫ aW))
    (hρ : ρW' = F₁ ≫ ρa.hom ≫ L.map ρW ≫ cc.hom)
    (ha : aW' = cc.inv ≫ L.map aW ≫ ρω.inv ≫ Φ.inv) :
    F₁ ≫ x ≫ Φ.inv = ρW' ≫ aW' := by
  have hx : x = ρa.hom ≫ L.map (ρW ≫ aW) ≫ ρω.inv := by
    rw [← reassoc_of% hnat]
    simp
  rw [hx, hρ, ha]
  simp

/-- **The local models are dualizing**: `ω_W^• = (W → S)^! ω_S^•` is a dualizing complex on every
open `W` separated over `S`. -/
private theorem isDualizingComplex_shriekOf_obj
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj)
    (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)) :
    haveI := hp.opens_noetherian W
    IsDualizingComplex ((shriekOf c (W.ι ≫ p) hW).obj ωS).obj.obj := by
  have := hp.base_noetherian
  have := hp.opens_noetherian W
  exact isDualizingComplex_upperShriek_obj
    (ftsHomOf (W.ι ≫ p) hW.separatedFiniteType (isSeparatedFiniteType_id S) (Category.comp_id _))
    (c _ hW) ωS.obj hωS

/-- The local models `ω_W^•` glue: there is a dualizing complex `F` in `D(𝒪_X)` with isomorphisms
`F|_W ≅ ω_W^•` for every open `W` separated over `S`, compatible with restriction. -/
private theorem exists_isDualizingComplex_localIso
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj)
    {ι : Type w} (𝒰 : SeparatedCovering p ι) :
    haveI := hp.source_noetherian
    ∃ (F : DerivedCategory X.Modules)
      (a : ∀ (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)),
        (derivedPullback W.ι).obj F ≅ ((shriekOf c (W.ι ≫ p) hW).obj ωS).obj.obj),
      (∀ {W' W : X.Opens} (h : W' ≤ W) (hW : IsShriekable (W.ι ≫ p))
        (hW' : IsShriekable (W'.ι ≫ p)), (a W' hW').hom =
          (derivedPullbackCompIsoCanonical (X.homOfLE h).toLRSHom.toShHom W.ι.toLRSHom.toShHom ≪≫
            derivedPullbackCongr (congrArg (fun m : W'.toScheme ⟶ X ↦ m.toLRSHom.toShHom)
              (X.homOfLE_ι h))).inv.app F ≫
            (derivedPullback (X.homOfLE h)).map (a W hW).hom ≫
              (localModelPullbackIso c hp ωS h hW hW').hom) ∧ IsDualizingComplex F := by
  have := hp.base_noetherian
  have := hp.source_noetherian
  have := 𝒰.finite
  obtain ⟨F, a, ha⟩ := DCAG.Cohomology.GlueingComplexes.exists_solution_locallySmall
    (fun W : X.Opens => IsShriekable (W.ι ≫ p))
    (fun W hW => ((shriekOf c (W.ι ≫ p) hW).obj ωS).obj.obj)
    (fun h hW hW' => localModelPullbackIso c hp ωS h hW hW')
    (fun h₁ h₂ hW hW' hW'' => localModelPullbackIso_cocycle c hp ωS h₁ h₂ hW hW' hW'')
    (fun h hW => hp.isShriekable_le h hW)
    (fun W hW g => by
      have := hp.opens_noetherian W
      exact eq_zero_shift_one_of_isDualizingComplex _
        (isDualizingComplex_standard_of_isDualizingComplex
          (isDualizingComplex_shriekOf_obj c hp ωS hωS W hW)) g)
    𝒰.U 𝒰.shriekable 𝒰.covers
  refine ⟨F, a, ha, ?_⟩
  refine isDualizingComplex_of_isDualizingComplex_restrict 𝒰.U 𝒰.covers fun i => ?_
  have := hp.opens_noetherian (𝒰.U i)
  exact isDualizingComplex_of_iso
    ((derivedRestrictIsoDerivedPullback (𝒰.U i).ι).app F ≪≫ a _ (𝒰.shriekable i)).symm
    (isDualizingComplex_shriekOf_obj c hp ωS hωS _ (𝒰.shriekable i))

/-- **A complex that is `(W → S)^! ω_S^•` on every open `W` separated over `S`**
([Stacks, Tag 0AUA]), for the upper shriek functors of compactifications. Let `S` be Noetherian with
a dualizing complex `ω_S^•` and `X` of finite type over `S` admitting a finite covering by opens
separated over `S`. There is `K` in `D⁺_QCoh(𝒪_X)` with isomorphisms
`α_W : K|_W ≅ ω_W^• = (W → S)^! ω_S^•` for every open `W` separated over `S`, compatible with
restriction: for `W' ≤ W` the restriction of `α_W` to `W'` is `α_{W'}`. -/
theorem exists_localIso_ofCompactifications
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj)
    {ι : Type w} (𝒰 : SeparatedCovering p ι) :
    ∃ (K : quasiCoherentDerivedCategoryPlusOfModel X)
      (α : ∀ (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)),
        (ofCompactifications c).restrictTo hp W K ≅ (ofCompactifications c).localModel hW ωS),
      ∀ {W' W : X.Opens} (h : W' ≤ W) (hW : IsShriekable (W.ι ≫ p))
        (hW' : IsShriekable (W'.ι ≫ p)),
        (ofCompactifications c).restrictLocalIso hp ωS K h hW (α W hW) = α W' hW' := by
  have := hp.base_noetherian
  have := hp.source_noetherian
  obtain ⟨F, a, ha, hF⟩ := exists_isDualizingComplex_localIso c hp ωS hωS 𝒰
  let K : quasiCoherentDerivedCategoryPlusOfModel X :=
    ⟨⟨F, fun i => isQuasicoherent_homology_of_hasDualizingModelOn_cover
      (fun V : X.affineOpens => (V : X.Opens)) (fun V => V.2) (iSup_affineOpens_eq_top X)
      (fun V => hF V V.2) i⟩, isBoundedBelow_of_isDualizingComplex _ hF⟩
  refine ⟨K, fun W hW => plusIsoMk (pullbackOpenIso c W.ι (hp.isShriekable_ι W) K ≪≫ a W hW),
    fun {W' W} h hW hW' => ?_⟩
  have hh := hp.isShriekable_homOfLE h
  refine Iso.ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ ?_))
  exact restrict_localIso_chase (derivedPullback (X.homOfLE h))
    ((factorIsoOf c (X.homOfLE_ι h) hh (hp.isShriekable_ι W) (hp.isShriekable_ι W')).hom.app
      K).hom.hom
    (pullbackOpenIso c (X.homOfLE h) hh ((shriekOf c W.ι (hp.isShriekable_ι W)).obj K))
    (pullbackOpenIso c (X.homOfLE h) hh ((shriekOf c (W.ι ≫ p) hW).obj ωS))
    ((ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso
      ((factorIsoOf c (X.homOfLE_ι_assoc h p) hh hW hW').app ωS))
    ((derivedPullbackCompIsoCanonical (X.homOfLE h).toLRSHom.toShHom W.ι.toLRSHom.toShHom ≪≫
      derivedPullbackCongr (congrArg (fun m : W'.toScheme ⟶ X ↦ m.toLRSHom.toShHom)
        (X.homOfLE_ι h))).app F)
    (pullbackOpenIso c W.ι (hp.isShriekable_ι W) K).hom (a W hW).hom _ _ _
    (pullbackOpenIso_hom_naturality c hh (A := (ofCompactifications c).restrictTo hp W K)
      (B := (ofCompactifications c).localModel hW ωS)
      (plusIsoMk (pullbackOpenIso c W.ι (hp.isShriekable_ι W) K ≪≫ a W hW)).hom)
    (pullbackOpenIso_hom_comp c (X.homOfLE_ι h) hh (hp.isShriekable_ι W) (hp.isShriekable_ι W') K)
    (ha h hW hW')

end UpperShriek

namespace SeparatedCovering

/-- **Finite coverings by opens separated over `S` exist**: the affine opens of `X` are
separated over `S` ([Stacks, Tag 01KV]) and finitely many of them cover `X`. -/
theorem exists_nonempty {X S : Scheme.{u}} {p : X ⟶ S} (hp : IsFiniteTypeOverNoetherian p) :
    ∃ ι : Type u, Nonempty (SeparatedCovering p ι) := by
  have := hp.base_noetherian
  have := hp.source_noetherian
  have := hp.locallyOfFiniteType
  obtain ⟨t, ht⟩ := (isCompact_univ : IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun V : X.affineOpens => ((V : X.Opens) : Set X)) (fun V => (V : X.Opens).isOpen)
    (fun x _ => by
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨V, hV⟩, hxV⟩)
  refine ⟨t, ⟨⟨fun V => (V.1 : X.Opens), inferInstance, ?_, fun V => ?_⟩⟩⟩
  · refine top_le_iff.mp fun x _ => ?_
    obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨⟨V, hV⟩, hx⟩
  · have : IsAffine (V.1 : X.Opens).toScheme := V.1.2
    have := hp.opens_noetherian (V.1 : X.Opens)
    exact { target_noetherian := hp.base_noetherian
            separatedFiniteType := ⟨⟨inferInstance, inferInstance⟩,
              quasiCompact_of_noetherianSpace_source _⟩ }

/-- The covering obtained by adding one member to a covering. -/
def addOpen {X S : Scheme.{u}} {p : X ⟶ S} {ι : Type w} (𝒰 : SeparatedCovering p ι)
    (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)) : SeparatedCovering p (Option ι) where
  U k := k.elim W 𝒰.U
  finite := haveI := 𝒰.finite; inferInstance
  covers := top_le_iff.mp (𝒰.covers.ge.trans (iSup_le fun i => le_iSup_of_le (some i) le_rfl))
  shriekable
    | none => hW
    | some i => 𝒰.shriekable i

end SeparatedCovering

namespace NormalizedOnOpens

variable (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))
  {X S : Scheme.{u}} {p : X ⟶ S} {hp : IsFiniteTypeOverNoetherian p}
  {ωS : quasiCoherentDerivedCategoryPlusOfModel S}

/-- **Existence of the dualizing complex normalized relative to `ω_S^•`**, for the upper shriek
functors of compactifications ([Stacks, Tag 0AU9]). It is compatible with restriction to the opens
separated over `S`. -/
theorem nonempty_ofCompactifications
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj) :
    Nonempty (NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS) := by
  obtain ⟨ι, ⟨𝒰⟩⟩ := SeparatedCovering.exists_nonempty hp
  obtain ⟨K, α, hα⟩ := UpperShriek.exists_localIso_ofCompactifications c hp ωS hωS 𝒰
  exact ⟨⟨K, α, hα⟩⟩

/-- A dualizing complex normalized relative to `ω_S^•` is a dualizing complex. -/
theorem isDualizingComplex_ofCompactifications
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj)
    (𝒦 : NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS) :
    haveI := hp.source_noetherian; IsDualizingComplex 𝒦.complex.obj.obj := by
  obtain ⟨ι, ⟨𝒰⟩⟩ := SeparatedCovering.exists_nonempty hp
  exact (𝒦.toNormalized 𝒰).isDualizingComplex_ofCompactifications c hωS

/-- **Uniqueness up to unique isomorphism** of the dualizing complex normalized relative to
`ω_S^•` ([Stacks, Tag 0AU7]): two of them are related by exactly one isomorphism carrying `α_W`
to `α'_W` for every open `W` separated over `S`. -/
theorem existsUnique_iso_ofCompactifications
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj)
    (𝒦 𝒦' : NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS) :
    ∃! e : 𝒦.complex ≅ 𝒦'.complex, ∀ (W : X.Opens) (hW : IsShriekable (W.ι ≫ p)),
      ((UpperShriek.ofCompactifications c).shriek W.ι (hp.isShriekable_ι W)).mapIso e ≪≫
        𝒦'.localIso W hW = 𝒦.localIso W hW := by
  obtain ⟨ι, ⟨𝒰⟩⟩ := SeparatedCovering.exists_nonempty hp
  obtain ⟨e, he, hu⟩ := Normalized.existsUnique_iso_ofCompactifications c hωS
    (𝒦.toNormalized 𝒰) (𝒦'.toNormalized 𝒰)
  refine ⟨e, fun W hW => ?_, fun e' he' => hu e' fun i => he' _ _⟩
  obtain ⟨e₁, he₁, -⟩ := Normalized.existsUnique_iso_ofCompactifications c hωS
    (𝒦.toNormalized (𝒰.addOpen W hW)) (𝒦'.toNormalized (𝒰.addOpen W hW))
  obtain rfl : e₁ = e := hu e₁ fun i => he₁ (some i)
  exact he₁ none

end NormalizedOnOpens

/-- **[Stacks, Tag 0AUA]** for the upper shriek functors of compactifications: the dualizing
complex `ω_X^•` normalized relative to `ω_S^•`, together with its isomorphisms
`α_W : ω_X^•|_W ≅ (W → S)^! ω_S^•` for the opens `W` separated over `S`. It is unique up to unique
isomorphism (`DCAG.Duality.NormalizedOnOpens.existsUnique_iso_ofCompactifications`), and it is
normalized relative to `ω_S^•` and every finite covering of `X` by opens separated over `S`
(`DCAG.Duality.NormalizedOnOpens.toNormalized`). -/
def normalizedDualizingComplexOfCompactifications
    (c : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsShriekable f → CompactificationOf (Over.mk f))
    {X S : Scheme.{u}} {p : X ⟶ S} (hp : IsFiniteTypeOverNoetherian p)
    (ωS : quasiCoherentDerivedCategoryPlusOfModel S)
    (hωS : haveI := hp.base_noetherian; IsDualizingComplex ωS.obj.obj) :
    NormalizedOnOpens (UpperShriek.ofCompactifications c) hp ωS :=
  Classical.choice (NormalizedOnOpens.nonempty_ofCompactifications c hωS)

end DCAG.Duality

end
