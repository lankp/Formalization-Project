/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineFlatChartCandidate.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Descent.AffineHomDescentCocycle
public import SchemeTheory.Descent.FpqcAffineChart

/-!
# Descent of affine morphisms to presheaves along a flat affine chart

Let `f : X ⟶ Y` be a morphism of presheaves on a big fppf site over `S`, `h : a ⟶ Y` a morphism from
an affine object of the site and `q : c ⟶ a` a surjective flat morphism of affine objects. If the
base change of `f` to `c` is represented by an affine morphism `v ⟶ c`, then `v` is the base change
of an affine morphism `b ⟶ a`.

## Main results

* `AlgebraicGeometry.Space.exists_affineCandidate_of_isPullback`: the statement above. The
  projection `v ⟶ b` does not distinguish morphisms to `v` with the same composites with `X` and
  `a`.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
* [Stacks Project, Tag 041Z](https://stacks.math.columbia.edu/tag/041Z)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Let `C ⟶ A` and `V ⟶ C` be morphisms of affine schemes such that `Γ(V)` is the pushout of `Γ(C)`
and a `Γ(A)`-algebra `R`. Then `V` is the fibre product of `C` and `Spec R` over `A`. -/
private lemma isPullback_isoSpec_hom_comp_of_isPushout {A C V D : Scheme.{u}} [IsAffine A]
    [IsAffine C] [IsAffine V] {q : C ⟶ A} {w : V ⟶ C} {i : D ⟶ A} {R : CommRingCat.{u}}
    {k : Γ(A, ⊤) ⟶ R} {p : R ⟶ Γ(V, ⊤)} (h : IsPushout q.appTop k w.appTop p) (ε : D ≅ Spec R)
    (hi : ε.hom ≫ Spec.map k ≫ A.isoSpec.inv = i) :
    IsPullback (V.isoSpec.hom ≫ Spec.map p ≫ ε.inv) w i q := by
  refine (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip.of_iso V.isoSpec.symm ε.symm
    C.isoSpec.symm A.isoSpec.symm ?_ ?_ ?_ ?_
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_hom_id_assoc]
  · exact (Scheme.isoSpec_inv_naturality w)
  · rw [Iso.symm_hom, Iso.symm_hom, ← hi, Iso.inv_hom_id_assoc]
  · exact (Scheme.isoSpec_inv_naturality q)

/-- Two morphisms to an affine scheme `V` that agree on the global sections in the image of a ring
homomorphism `p : R ⟶ Γ(V)` agree after the composite with `V ⟶ Spec R`. -/
private lemma comp_isoSpec_hom_comp_eq {P V : Scheme.{u}} [IsAffine V] {R : CommRingCat.{u}}
    {p : R ⟶ Γ(V, ⊤)} {s t : P ⟶ V} (h : p ≫ s.appTop = p ≫ t.appTop) :
    s ≫ V.isoSpec.hom ≫ Spec.map p = t ≫ V.isoSpec.hom ≫ Spec.map p := by
  rw [Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc,
    ← Spec.map_comp, ← Spec.map_comp, h]

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
  {a c : BigFppfOver B S hS} {h : yoneda.obj a ⟶ Y} {q : c ⟶ a}
  {A₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {m : A₀ ⟶ X} {r : A₀ ⟶ yoneda.obj c}

/-- A morphism of schemes over an object `a` of the site between objects of the site is a morphism
of the site. -/
private lemma exists_toScheme_map_eq {b d v : BigFppfOver B S hS} (i : b ⟶ d) (t : v ⟶ d)
    (φ : (BigFppfOver.toScheme B S hS).obj v ⟶ (BigFppfOver.toScheme B S hS).obj b)
    (h : φ ≫ (BigFppfOver.toScheme B S hS).map i = (BigFppfOver.toScheme B S hS).map t) :
    ∃ k : v ⟶ b, (BigFppfOver.toScheme B S hS).map k = φ := by
  refine ⟨Over.homMk (ObjectProperty.homMk φ) (ObjectProperty.hom_ext _ ?_), rfl⟩
  rw [← Over.w i, ← Over.w t]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ d.hom.hom) h)

/-- Let `v` represent the base change of `f` to `c`, let `P = c ×[a] v` and let `s : P ⟶ v` be the
action on `v`. A morphism from `v` that is invariant under the action takes the same value on two
morphisms to `v` with the same composites with `X` and `a`. -/
private lemma comp_eq_comp_of_descentAction {v b P W : BigFppfOver B S hS} {w : v ⟶ c}
    {y : yoneda.obj v ⟶ X} (vsq : IsPullback y (yoneda.map w) f (yoneda.map q ≫ h))
    {ρ₁ : P ⟶ c} {ρ₂ s : P ⟶ v} (sq₂ : IsPullback ρ₁ ρ₂ q (w ≫ q)) (hs₁ : s ≫ w = ρ₁)
    (hs₂ : yoneda.map s ≫ y = yoneda.map ρ₂ ≫ y) {k : v ⟶ b} (hk : s ≫ k = ρ₂ ≫ k)
    {ζ₁ ζ₂ : W ⟶ v} (hX : yoneda.map ζ₁ ≫ y = yoneda.map ζ₂ ≫ y)
    (ha : ζ₁ ≫ w ≫ q = ζ₂ ≫ w ≫ q) : ζ₁ ≫ k = ζ₂ ≫ k := by
  have hcond : (ζ₁ ≫ w) ≫ q = ζ₂ ≫ w ≫ q := (Category.assoc _ _ _).trans ha
  have hθ₂ : sq₂.lift (ζ₁ ≫ w) ζ₂ hcond ≫ ρ₂ = ζ₂ := sq₂.lift_snd _ _ hcond
  have hθs : sq₂.lift (ζ₁ ≫ w) ζ₂ hcond ≫ s = ζ₁ := by
    refine descentAction_unique vsq ?_ ?_
    · rw [Category.assoc, hs₁, sq₂.lift_fst]
    · rw [Functor.map_comp, Category.assoc, hs₂, ← Category.assoc, ← Functor.map_comp, hθ₂, hX]
  rw [← hθs, Category.assoc, hk, ← Category.assoc, hθ₂]

/-- Let `f : X ⟶ Y` be a morphism of presheaves on a big fppf site over `S`, `h : a ⟶ Y` a morphism
from an affine object of the site and `q : c ⟶ a` a surjective flat morphism of affine objects. Let
`r : A₀ ⟶ c` be the base change of `f` to `c`, represented by an affine morphism. Then there are an
affine morphism `i : b ⟶ a` of the site, an object `v` with `v = b ×[a] c` and an isomorphism
`A₀ ≅ v` over `c`, such that two morphisms to `v` with the same composites with `X` and `a` have the
same composites with `v ⟶ b`. -/
theorem exists_affineCandidate_of_isPullback
    (sq : IsPullback m r f (yoneda.map q ≫ h))
    (hr : (MorphismProperty.inverseImage (@_root_.AlgebraicGeometry.IsAffineHom.{u})
      (BigFppfOver.toScheme B S hS)).presheaf r)
    (ha : IsAffine ((BigFppfOver.toScheme B S hS).obj a))
    (hc : IsAffine ((BigFppfOver.toScheme B S hS).obj c))
    (hqs : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hqf : Flat ((BigFppfOver.toScheme B S hS).map q)) :
    ∃ (bb v : BigFppfOver B S hS) (i : bb ⟶ a) (k : v ⟶ bb) (w : v ⟶ c),
      _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map i) ∧
      IsPullback k w i q ∧
      ∃ e : A₀ ≅ yoneda.obj v, e.hom ≫ yoneda.map w = r ∧
        ∀ ⦃W : BigFppfOver B S hS⦄ (ζ₁ ζ₂ : W ⟶ v),
          yoneda.map ζ₁ ≫ e.inv ≫ m = yoneda.map ζ₂ ≫ e.inv ≫ m →
          ζ₁ ≫ w ≫ q = ζ₂ ≫ w ≫ q → ζ₁ ≫ k = ζ₂ ≫ k := by
  have hPqc : (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) ≤
      @_root_.AlgebraicGeometry.QuasiCompact.{u} := fun _ _ g (hg : IsAffineHom g) ↦ inferInstance
  have hPqs : (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u}) ≤
      @_root_.AlgebraicGeometry.QuasiSeparated.{u} := fun _ _ g (hg : IsAffineHom g) ↦ inferInstance
  obtain ⟨v, w, e, hwaff, hew, P, ρ₁, ρ₂, s, sq₂, hs₁, hs₂, R, k₀, p, hpinj, hinv, hpo⟩ :=
    exists_descentPushout_appTop_of_isPullback hPqc hPqs sq hr ha hc hqs hqf
  have hv : IsAffine ((BigFppfOver.toScheme B S hS).obj v) :=
    have : _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map w) := hwaff
    isAffine_of_isAffineHom ((BigFppfOver.toScheme B S hS).map w)
  obtain ⟨b, i, ε, hε⟩ := exists_bigFppfOver_Spec_of_injective_appTop ha hv k₀ hpinj
  have hb : IsAffine ((BigFppfOver.toScheme B S hS).obj b) := IsAffine.of_isIso ε.hom
  have hsq := isPullback_isoSpec_hom_comp_of_isPushout hpo ε hε
  obtain ⟨k, hk⟩ := exists_toScheme_map_eq i (w ≫ q) _ (by rw [Functor.map_comp]; exact hsq.w)
  rw [← hk] at hsq
  have hsk : s ≫ k = ρ₂ ≫ k := by
    refine (BigFppfOver.toScheme B S hS).map_injective ?_
    rw [Functor.map_comp, Functor.map_comp, hk]
    simpa only [Category.assoc] using comp_isoSpec_hom_comp_eq hinv =≫ ε.inv
  exact ⟨b, v, i, k, w, inferInstance, .of_map_of_faithful (BigFppfOver.toScheme B S hS) hsq,
    e, hew, fun W ζ₁ ζ₂ hX ha' ↦ comp_eq_comp_of_descentAction (isPullback_inv_comp_of_iso sq e hew)
      sq₂ hs₁ hs₂ hsk hX ha'⟩

end Space

end AlgebraicGeometry

end
