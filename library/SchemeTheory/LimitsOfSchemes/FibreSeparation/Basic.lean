/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreSeparation/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.LimitsOfSchemes.General.Approximation

/-!
# Separating a closed subscheme from a fibre

A closed subset of a base change `X ×_S T` of a quasi-compact morphism, disjoint from the fibre over
a point `t ∈ T`, is near `t` contained in the inverse image of a closed subset of `X ×_S T'`, for an
affine `T'` locally of finite presentation over `S`, which is disjoint from the corresponding fibre.

## Main results

* `AlgebraicGeometry.exists_affine_locallyFinitePresentation_separation`: the statement above.

## References

* [Stacks Project, Tag 05BD](https://stacks.math.columbia.edu/tag/05BD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits DCAG.AlgebraicGeometry.AffineLimitApproximation

universe u

namespace AlgebraicGeometry

attribute [local simp] pullback.lift_fst pullback.lift_snd
  pullback.lift_fst_assoc pullback.lift_snd_assoc

/-- A closed set disjoint from a fibre of a quasi-compact morphism is disjoint from a quasi-compact
open neighbourhood of that fibre. -/
private lemma exists_isCompact_opens_between {P V : Scheme.{u}} (q : P ⟶ V) [QuasiCompact q] (t : V)
    (K : TopologicalSpace.Closeds P) (ht : t ∉ q '' K) :
    ∃ W : P.Opens, IsCompact (W : Set P) ∧ q ⁻¹' {t} ⊆ W ∧ (W : Set P) ⊆ (K : Set P)ᶜ := by
  obtain ⟨W, hWc, hWo, h₁, h₂⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (q.isCompact_preimage_singleton t) K.isClosed.isOpen_compl fun x hx hxK ↦ ht ⟨x, hxK, hx⟩
  exact ⟨⟨W, hWo⟩, hWc, h₁, h₂⟩

/-- If an open `W` of `Q` separates the image of a closed subscheme `K` of a base change `P` of `Q`
from the fibre over `t`, the scheme-theoretic image of `K` is disjoint from the fibre over the image
of `t`. -/
private lemma notMem_image_support_map {P Q V T' : Scheme.{u}} {q : P ⟶ Q} {r : P ⟶ V} {s : Q ⟶ T'}
    {a : V ⟶ T'} (h : IsPullback q r s a) [QuasiCompact q] (t : V) (K : P.IdealSheafData)
    (W : Q.Opens) (hW : r ⁻¹' {t} ⊆ (q ⁻¹ᵁ W : P.Opens))
    (hK : ((q ⁻¹ᵁ W : P.Opens) : Set P) ⊆ (K.support : Set P)ᶜ) :
    a t ∉ s '' (K.map q).support.1 := by
  rintro ⟨y, hy, hyt⟩
  obtain ⟨x, hxy, hxt⟩ := Scheme.exists_preimage_of_isPullback h y t hyt
  have hcl : closure (q '' K.support) ⊆ (W : Set Q)ᶜ :=
    W.2.isClosed_compl.closure_subset_iff.mpr (by
      rintro _ ⟨z, hz, rfl⟩ hzW
      exact hK hzW hz)
  subst hxy
  exact hcl (by simpa using hy) (hW hxt)

private lemma notMem_image_support_comap {P P' V T : Scheme.{u}} {p : P' ⟶ P} {r : P ⟶ T}
    {r' : P' ⟶ V} {a : V ⟶ T} (h : p ≫ r = r' ≫ a) (I : P.IdealSheafData) (t : V)
    (ht : a t ∉ r '' I.support.1) : t ∉ r' '' (I.comap p).support := by
  rintro ⟨x, hx, rfl⟩
  refine ht ⟨p x, by simpa [Scheme.IdealSheafData.support_comap] using hx, ?_⟩
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

/-- A closed subset of a base change `X ×_S T` of a quasi-compact morphism, disjoint from the fibre
over `t ∈ T`, is over an affine neighbourhood of `t` contained in the inverse image of a closed
subset of `X ×_S T'`, for an affine `T'` locally of finite presentation over `S`, which is disjoint
from the fibre over the image of `t`. -/
@[stacks 05BD]
theorem exists_affine_locallyFinitePresentation_separation
    {X S T : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] (g : T ⟶ S)
    (t : T) (I : (pullback f g).IdealSheafData)
    (ht : t ∉ Set.image (pullback.snd f g) I.support.1) :
    ∃ (V : T.affineOpens) (htV : t ∈ V.1)
      (T' : Scheme.{u}) (_ : IsAffine T') (b : T' ⟶ S)
      (_ : LocallyOfFinitePresentation b) (a : V.1.toScheme ⟶ T')
      (_ : V.1.ι ≫ g = a ≫ b)
      (I' : (pullback f b).IdealSheafData)
      (p : pullback f (V.1.ι ≫ g) ⟶ pullback f g)
      (q : pullback f (V.1.ι ≫ g) ⟶ pullback f b),
      (p ≫ pullback.fst f g = pullback.fst f (V.1.ι ≫ g)) ∧
      (p ≫ pullback.snd f g = pullback.snd f (V.1.ι ≫ g) ≫ V.1.ι) ∧
      (q ≫ pullback.fst f b = pullback.fst f (V.1.ι ≫ g)) ∧
      (q ≫ pullback.snd f b = pullback.snd f (V.1.ι ≫ g) ≫ a) ∧
      (a ⟨t, htV⟩ ∉ Set.image (pullback.snd f b) I'.support.1) ∧
      (I'.comap q ≤ I.comap p) := by
  classical
  obtain ⟨U, V, htV, gV, hgV⟩ := exists_affine_neighborhood_lift g t
  have : IsAffine U.1.toScheme := U.2
  have : IsAffine V.1.toScheme := V.2
  obtain ⟨J, _, _, D, c, hc, e, b, hD, hb, he⟩ := exists_affine_limit_presentation gV
  have (j : J) : IsAffine (D.obj j) := hD j
  let bS : D ⟶ (Functor.const J).obj S :=
    { app j := b.app j ≫ U.1.ι
      naturality i j h := by simp }
  have hfac (j : J) : V.1.ι ≫ g = e.hom ≫ c.π.app j ≫ bS.app j := by simp [bS, ← hgV, he j]
  let p := pullback.map f (V.1.ι ≫ g) f g (𝟙 X) V.1.ι (𝟙 S) (by simp) (by simp)
  have hp₂ : p ≫ pullback.snd f g = pullback.snd f (V.1.ι ≫ g) ≫ V.1.ι := by simp [p, pullback.map]
  let K := I.comap p
  obtain ⟨W₀, hWc, hKW, hWK⟩ := exists_isCompact_opens_between (pullback.snd f (V.1.ι ≫ g))
    ⟨t, htV⟩ K.support (notMem_image_support_comap hp₂ I ⟨t, htV⟩ ht)
  obtain ⟨j, W', hW'⟩ := exists_open_baseChange_of_isLimit f (V.1.ι ≫ g)
    D c hc e bS hfac W₀ hWc
  let a := e.hom ≫ c.π.app j
  have hcomm : V.1.ι ≫ g = a ≫ bS.app j := by simpa [a] using hfac j
  let q := pullback.map f (V.1.ι ≫ g) f (bS.app j) (𝟙 X) a (𝟙 S) (by simp) (by simpa using hcomm)
  have hqpb := isPullback_baseChangeMap f (V.1.ι ≫ g) (bS.app j) a hcomm
  have : IsAffineHom q := MorphismProperty.of_isPullback hqpb.flip inferInstance
  have : LocallyOfFinitePresentation (bS.app j) := by have := hb j; dsimp [bS]; infer_instance
  exact ⟨V, htV, D.obj j, inferInstance, bS.app j, inferInstance, a, hcomm,
    K.map q, p, q, (by simp [p, pullback.map]), hp₂,
    (by simp [q, pullback.map]), (by simp [q, pullback.map]),
    notMem_image_support_map hqpb _ K W' (hW' ▸ hKW) (hW' ▸ hWK),
    Scheme.IdealSheafData.le_map_iff_comap_le.mp le_rfl⟩

end AlgebraicGeometry
