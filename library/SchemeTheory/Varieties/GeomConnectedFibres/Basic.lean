/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GeomConnectedFibres/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.ProperGeomConnected.Basic

/-!
# The fibres of `X ⟶ Spec Γ(X, ⊤)` are geometrically connected

Let `X` be a scheme proper over a field `k`. The canonical morphism `X ⟶ Spec Γ(X, ⊤)` commutes
with extension of the field `k` and is geometrically connected.

## Main results

In the namespace `DCAG.AlgebraicGeometry.ProperGeomConnected`:

* `isPushout_appTop_fieldBaseChange`: the global sections of the base change of `X` to a field
  extension `K` of `k` are `Γ(X, ⊤) ⊗ₖ K`.
* `isPullback_toSpecΓ_fieldBaseChange`: the morphism `X ⟶ Spec Γ(X, ⊤)` commutes with extension of
  the field.
* `geometricallyConnected_toSpecΓ_of_isProper_over_field`: the morphism `X ⟶ Spec Γ(X, ⊤)` is
  geometrically connected.

## References

* [Stacks Project, Tag 0FD1](https://stacks.math.columbia.edu/tag/0FD1)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.ProperGeomConnected

/-- Let `X` be a scheme proper over a field `k` and `K / k` a field extension. The global sections
of `X ×ₖ Spec K` are the pushout of `Γ(X, ⊤)` and `K` over `k`. -/
theorem isPushout_appTop_fieldBaseChange (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    letI g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    IsPushout f.appTop g.appTop (pullback.fst f g).appTop (pullback.snd f g).appTop := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have H : IsPullback (pullback.fst f g) (pullback.snd f g) f g := .of_hasPullback f g
  have hcompact : IsCompact (X := X) (⊤ : X.Opens) := by
    simpa using f.isCompact_preimage (U := ⊤) isCompact_univ
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have hiso : IsIso (pushoutSection (US := ⊤) (UT := ⊤) (UX := ⊤) (UY := ⊤) H
      (by simp) (by simp) (by simp)) :=
    isIso_pushoutSection_of_isQuasiSeparated_of_flat_right (H := H) (hUST := by simp)
      (hUSX := by simp) (hUY := by simp) (isAffineOpen_top _) (isAffineOpen_top _) hcompact
      isQuasiSeparated_univ
  simpa [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE] using
    (isIso_pushoutSection_iff H (by simp) (by simp) (by simp)).mp hiso

/-- Let `X` be a scheme proper over a field `k`, and let `Y` be its base change to a field extension
of `k`. The morphism `Y ⟶ Spec Γ(Y, ⊤)` is the base change of `X ⟶ Spec Γ(X, ⊤)`. -/
theorem isPullback_toSpecΓ_fieldBaseChange (k K : Type u) [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    letI g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    IsPullback (pullback.fst f g) (pullback f g).toSpecΓ X.toSpecΓ
      (Spec.map (pullback.fst f g).appTop) := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Y := pullback f g
  let p : Y ⟶ X := pullback.fst f g
  let q : Y ⟶ Spec (.of K) := pullback.snd f g
  have hspec : IsPullback (Spec.map q.appTop) (Spec.map p.appTop) (Spec.map g.appTop)
      (Spec.map f.appTop) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_appTop_fieldBaseChange k K f)).flip
  have houter : IsPullback (Y.toSpecΓ ≫ Spec.map q.appTop) p (Spec.map g.appTop)
      (X.toSpecΓ ≫ Spec.map f.appTop) := by
    refine (IsPullback.of_hasPullback f g).flip.of_iso (Iso.refl Y) (asIso (Spec (.of K)).toSpecΓ)
      (Iso.refl X) (asIso (Spec (.of k)).toSpecΓ) ?_ (Category.id_comp p).symm
      (Scheme.toSpecΓ_naturality g) (Scheme.toSpecΓ_naturality f)
    simp only [Iso.refl_hom, asIso_hom]
    exact Scheme.toSpecΓ_naturality q
  exact (IsPullback.of_right houter (Scheme.toSpecΓ_naturality p).symm hspec).flip

/-- The base change of `g : T ⟶ S` along a closed immersion `Spec K ⟶ S`, with `K` a field, is
connected if the fibre of `g` over the image point is. -/
theorem connectedSpace_pullback_of_isClosedImmersion {T S : Scheme.{u}} (g : T ⟶ S) (K : Type u)
    [Field K] (t : Spec (.of K) ⟶ S) [IsClosedImmersion t]
    (h : _root_.IsConnected (g ⁻¹' {t (IsLocalRing.closedPoint K)})) :
    ConnectedSpace ↥(pullback g t : Scheme.{u}) := by
  have hrange : Set.range t = ({t (IsLocalRing.closedPoint K)} : Set S) := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, rfl⟩, ?_⟩
    rintro s ⟨x, rfl⟩
    exact congrArg t (Subsingleton.elim x _)
  have hpre : Set.range (pullback.fst g t) = g ⁻¹' {t (IsLocalRing.closedPoint K)} := by
    rw [Scheme.Pullback.range_fst, hrange]
  exact (pullback.fst g t).isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp (hpre ▸ h))

/-- Let `X` be proper over a field `k` and `K` a field. If two morphisms `Spec K ⟶ Spec k` and
`Spec K ⟶ Spec Γ(X, ⊤)` agree over `Spec k`, then the second one factors through a closed immersion
to the spectrum of the global sections of `X ×ₖ Spec K`. -/
private lemma exists_isClosedImmersion_comp_eq {k K : Type u} [Field k] [Field K] [Algebra k K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (ψ : Γ(X, ⊤) ⟶ .of K)
    (hψ : f.appTop ≫ ψ =
      (Scheme.ΓSpecIso (.of k)).hom ≫ CommRingCat.ofHom (algebraMap k K)) :
    letI g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
    ∃ t : Spec (.of K) ⟶ Spec Γ(pullback f g, ⊤), IsClosedImmersion t ∧
      t ≫ Spec.map (pullback.fst f g).appTop = Spec.map ψ := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hpush : IsPushout f.appTop g.appTop (pullback.fst f g).appTop (pullback.snd f g).appTop :=
    isPushout_appTop_fieldBaseChange k K f
  have hcompat : f.appTop ≫ ψ = g.appTop ≫ (Scheme.ΓSpecIso (.of K)).hom :=
    hψ.trans (Scheme.ΓSpecIso_naturality _).symm
  let d : Γ(pullback f g, ⊤) ⟶ .of K := hpush.desc ψ (Scheme.ΓSpecIso (.of K)).hom hcompat
  have hd : (pullback.snd f g).appTop ≫ d = (Scheme.ΓSpecIso (.of K)).hom := hpush.inr_desc _ _ _
  have hsurj : Function.Surjective d.hom := fun a ↦
    ⟨(pullback.snd f g).appTop ((Scheme.ΓSpecIso (.of K)).inv a), by
      rw [← CommRingCat.comp_apply, hd, ← CommRingCat.comp_apply, Iso.inv_hom_id,
        CommRingCat.id_apply]⟩
  refine ⟨Spec.map d, .spec_of_surjective d hsurj, ?_⟩
  rw [← Spec.map_comp]
  exact congrArg Spec.map (hpush.inl_desc _ _ _)

/-- For `X` proper over a field, the morphism `X ⟶ Spec Γ(X, ⊤)` is geometrically connected. -/
@[stacks 0FD1, ega "III 4.3.4" "special case"]
theorem geometricallyConnected_toSpecΓ_of_isProper_over_field (k : Type u) [Field k]
    (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsProper f] :
    GeometricallyConnected X.toSpecΓ := by
  rw [geometricallyConnected_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let φ : CommRingCat.of k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
  let ψ : Γ(X, ⊤) ⟶ CommRingCat.of K := CommRingCat.ofHom (algebraMap Γ(X, ⊤) K)
  let : Algebra k K := (φ ≫ ψ).hom.toAlgebra
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  have hψ : f.appTop ≫ ψ =
      (Scheme.ΓSpecIso (.of k)).hom ≫ CommRingCat.ofHom (algebraMap k K) :=
    ((Iso.hom_inv_id_assoc (Scheme.ΓSpecIso (.of k)) (f.appTop ≫ ψ))).symm
  obtain ⟨t, _, ht⟩ := exists_isClosedImmersion_comp_eq f ψ hψ
  have houter := (IsPullback.of_hasPullback (pullback f g).toSpecΓ t).flip.paste_vert
    (isPullback_toSpecΓ_fieldBaseChange k K f).flip
  rw [ht] at houter
  exact houter.flip.isoPullback.hom.homeomorph.connectedSpace_iff.mp
    (connectedSpace_pullback_of_isClosedImmersion _ K t
      (isConnected_preimage_singleton_toSpecΓ (pullback.snd f g) _))

end DCAG.AlgebraicGeometry.ProperGeomConnected
