/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/ConnectedOpenSpreadOut.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.CohenMacaulaySlice.QuasiFiniteSlice
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.ConnectedFibreNeighbourhood
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.SpreadOutPreliminaries
public import SchemeTheory.MoreOnMorphisms.Flatness.FiniteNeighborhood

/-!
# Spreading out a geometrically connected open in a fibre

Let `f : X ⟶ S` be flat and of finite presentation with geometrically reduced fibres, and let `T` be
a geometrically connected open subscheme of the fibre over a point `s`. After an affine elementary
étale neighbourhood of `s`, the open `T` is the trace on the fibre of a quasi-compact open of the
base change all of whose fibres are geometrically connected.

A slice through a Cohen–Macaulay point of `T` (Tag 0570) is finite over an elementary étale
neighbourhood of `s` near this point (Tag 02LK).  With this multisection,
`AlgebraicGeometry.ConnectedComponentSection.exists_isCompact_opens_geometricallyConnected_fibers`
(Tag 057I) applies to the inverse image of a quasi-compact open of `X` with trace `T`.

## Main results

* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_open_geometricallyConnected`: a
  geometrically connected open of a fibre is, after an elementary étale base change, the trace of a
  quasi-compact open with geometrically connected fibres ([Stacks, Tag 055W]).

## References

* [Stacks Project, Lemma 37.46.2 (Tag 055W)](https://stacks.math.columbia.edu/tag/055W)
* [Stacks Project, Lemma 37.23.4 (Tag 0570)](https://stacks.math.columbia.edu/tag/0570)
* [Stacks Project, Lemma 37.46.1 (Tag 057I)](https://stacks.math.columbia.edu/tag/057I)
* [Stacks Project, Lemma 37.41.1 (Tag 02LK)](https://stacks.math.columbia.edu/tag/02LK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms
  AlgebraicGeometry.ConnectedComponentSection

universe u

namespace AlgebraicGeometry

/-- A point of a fibre which is closed there is closed in the fibre through its image. -/
private theorem isClosed_singleton_asFiber_fiberι {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (y : f.fiber s) (hy : IsClosed ({y} : Set (f.fiber s))) :
    IsClosed ({f.asFiber (f.fiberι s y)} : Set (f.fiber (f (f.fiberι s y)))) := by
  have key : ∀ {a : S} (x : X) (e : f x = a), IsClosed ({e ▸ f.asFiber x} : Set (f.fiber a)) →
      IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    rintro _ x rfl h
    exact h
  have e := Scheme.Hom.apply_fiberι f s y
  exact key _ e (by rwa [Scheme.Hom.cast_asFiber_fiberι f s y e])

/-- A point which is the only one of its fibre is isolated in it. -/
private theorem isIsolatedPoint_asFiber_of_eq_singleton {Z S : Scheme.{u}} (g : Z ⟶ S) (z : Z)
    (hz : {z' : Z | g z' = g z} = {z}) : IsIsolatedPoint (g.asFiber z) := by
  have huniv : ({g.asFiber z} : Set (g.fiber (g z))) = Set.univ := by
    refine (Set.eq_univ_of_forall fun w ↦ (g.fiberι _).isEmbedding.injective ?_)
    rw [Scheme.Hom.fiberι_asFiber]
    exact hz.le (Scheme.Hom.apply_fiberι g _ w)
  rw [isIsolatedPoint_iff, huniv]
  exact isOpen_univ

/-- A slice of `f` which is isolated in its fibre over `s` is finite over an elementary étale
neighbourhood `U` of `s`, after shrinking around the given point. The open `W` of the source and the
open `S₀` of the base are prescribed. -/
private theorem exists_elementary_finite_section {X S Z : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    (z : Z) {s : S} (hs : f (i z) = s) [Flat (i ≫ f)] [LocallyOfFinitePresentation (i ≫ f)]
    (hz : {z' : Z | (i ≫ f) z' = f (i z)} = {z}) (W : X.Opens) (hW : i z ∈ W) (S₀ : S.Opens)
    (hS₀ : s ∈ S₀) :
    ∃ U : EtaleNeighborhood S s, U.IsElementary ∧ IsAffine U.scheme ∧ (∀ u, U.toBase u ∈ S₀) ∧
      ∃ (F : Scheme.{u}) (q : F ⟶ U.scheme) (τ : F ⟶ X), IsFiniteLocallyFree q ∧
        τ ≫ f = q ≫ U.toBase ∧ Nonempty (q.fiber U.point) ∧ ∀ w, τ w ∈ W := by
  subst hs
  obtain ⟨N, hN, F₀, hfin, ⟨v, hv, huniq⟩, hpt⟩ := DCAG.Flatness.finiteNeighborhoodAt (i ≫ f) z
    (isIsolatedPoint_asFiber_of_eq_singleton (i ≫ f) z hz)
  let q₀ : F₀.toScheme ⟶ N.scheme := F₀.ι ≫ pullback.snd (i ≫ f) N.toBase
  let τ₀ : F₀.toScheme ⟶ X := F₀.ι ≫ pullback.fst (i ≫ f) N.toBase ≫ i
  have : IsFinite q₀ := hfin
  let D : N.scheme.Opens := ⟨(q₀ '' (τ₀ ⁻¹' W)ᶜ)ᶜ,
    (q₀.isClosedMap _ (W.2.preimage τ₀.continuous).isClosed_compl).isOpen_compl⟩
  have hD : N.point ∈ D := by
    rintro ⟨w, hw, hwN⟩
    obtain rfl := huniq w hwN
    refine hw ?_
    change i ((F₀.ι ≫ pullback.fst (i ≫ f) N.toBase) w) ∈ W
    rwa [(hpt w hv).1]
  obtain ⟨A, hA, hNA, hAD⟩ := exists_isAffineOpen_mem_and_subset
    (U := D ⊓ N.toBase ⁻¹ᵁ S₀) ⟨hD, show N.toBase N.point ∈ S₀ by rwa [N.map_point]⟩
  let V : EtaleNeighborhood N.scheme N.point := .ofEtale A.ι ⟨N.point, hNA⟩
  have hflf : IsFiniteLocallyFree (q₀ ∣_ A) :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  refine ⟨N.comp V,
    hN.comp (EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion A.ι ⟨N.point, hNA⟩),
    hA, fun u ↦ (hAD u.2).2, _, q₀ ∣_ A, (q₀ ⁻¹ᵁ A).ι ≫ τ₀, hflf, ?_,
    ⟨((q₀ ∣_ A).fiberHomeo _).symm ⟨⟨v, show q₀ v ∈ A from hv ▸ hNA⟩, ?_⟩⟩, fun w ↦ ?_⟩
  · change _ = q₀ ∣_ A ≫ A.ι ≫ N.toBase
    rw [morphismRestrict_ι_assoc]
    simp [τ₀, q₀, pullback.condition]
  · exact Subtype.ext ((morphismRestrict_base_coe q₀ A _).trans hv)
  · by_contra hw
    exact (hAD w.2).1 ⟨w.1, hw, rfl⟩

/-- If the trace of an open `W` of the source of `f` on the fibre over `s` is geometrically
connected, so is the fibre over `s` of the restriction of `f` to `W`. -/
private theorem geometricallyConnected_fiber_ι_comp {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (W : X.Opens) (T : (f.fiber s).Opens) (hT : f.fiberι s ⁻¹ᵁ W = T)
    [hconn : GeometricallyConnected (T.ι ≫ f.fiberToSpecResidueField s)] :
    GeometricallyConnected ((W.ι ≫ f).fiberToSpecResidueField s) := by
  let j : (W.ι ≫ f).fiber s ⟶ f.fiber s :=
    pullback.map (W.ι ≫ f) (S.fromSpecResidueField s) f (S.fromSpecResidueField s)
      W.ι (𝟙 _) (𝟙 S) (by simp) (by simp)
  have : IsOpenImmersion j :=
    MorphismProperty.of_isPullback (open_fiber_comparison_isPullback f W s).flip inferInstance
  have hrange : Set.range j = Set.range T.ι :=
    (open_fiber_comparison_range _ _ _).trans (hT ▸ T.range_ι.symm)
  let e := IsOpenImmersion.isoOfRangeEq j T.ι hrange
  have he : e.hom ≫ T.ι ≫ f.fiberToSpecResidueField s = (W.ι ≫ f).fiberToSpecResidueField s := by
    rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac]
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rw [← he]
  exact MorphismProperty.of_isPullback
    (IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 _) ⟨by simp⟩) hconn

/-- The base change of a quasi-compact open of the source of `f` along a morphism with image in an
affine open of the target is quasi-compact over the new base, provided that `f` maps the open to the
affine open. -/
private theorem quasiCompact_preimage_ι_comp_snd {X S U : Scheme.{u}} (f : X ⟶ S) (u : U ⟶ S)
    (W : X.Opens) (hW : IsCompact (W : Set X)) (S₀ : S.Opens) (hS₀ : IsAffineOpen S₀)
    (hWS : W ≤ f ⁻¹ᵁ S₀) (hu : ∀ a, u a ∈ S₀) :
    QuasiCompact ((pullback.fst f u ⁻¹ᵁ W).ι ≫ pullback.snd f u) := by
  have : IsAffine S₀.toScheme := hS₀
  have : CompactSpace W.toScheme := isCompact_iff_compactSpace.mp hW
  let w₀ : W.toScheme ⟶ S₀.toScheme := IsOpenImmersion.lift S₀.ι (W.ι ≫ f) <| by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact hWS a.2
  let u₀ : U ⟶ S₀.toScheme := IsOpenImmersion.lift S₀.ι u <| by
    rintro _ ⟨a, rfl⟩
    simpa using hu a
  have hw₀ : w₀ ≫ S₀.ι = W.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hu₀ : u₀ ≫ S₀.ι = u := IsOpenImmersion.lift_fac _ _ _
  have h := isPullback_preimage_ι_comp_snd f u W
  have h₀ : IsPullback (pullback.fst f u ∣_ W) ((pullback.fst f u ⁻¹ᵁ W).ι ≫ pullback.snd f u)
      w₀ u₀ :=
    ⟨⟨by rw [← cancel_mono S₀.ι, Category.assoc, Category.assoc, hw₀, hu₀, h.w]⟩,
      ⟨PullbackCone.IsLimit.mk _ (fun c ↦ h.lift c.fst c.snd (by
          rw [← hw₀, ← hu₀, ← Category.assoc, c.condition, Category.assoc]))
        (fun _ ↦ h.lift_fst _ _ _) (fun _ ↦ h.lift_snd _ _ _)
        fun _ _ h₁ h₂ ↦ h.hom_ext (h₁.trans (h.lift_fst _ _ _).symm)
          (h₂.trans (h.lift_snd _ _ _).symm)⟩⟩
  exact MorphismProperty.of_isPullback h₀ (quasiCompact_of_compactSpace w₀)

/-- Let `B` be an open of the source of a morphism `p`, flat and locally of finite presentation, to
an affine scheme, and let `O` be a quasi-compact open of `B` which contains the nonempty fibre of
`B` over `a` and whose nonempty fibres are geometrically connected. Then over an affine open
neighbourhood of `a`, the fibres of `O` are geometrically connected. -/
private theorem exists_isAffineOpen_geometricallyConnected_ι_comp {P U : Scheme.{u}} (p : P ⟶ U)
    [Flat p] [LocallyOfFinitePresentation p] (B : P.Opens) (O : B.toScheme.Opens) (a : U)
    (hne : Nonempty ((B.ι ≫ p).fiber a)) (hO : (B.ι ≫ p).fiberι a ⁻¹ᵁ O = ⊤)
    (hconn : ∀ b, Nonempty ((O.ι ≫ B.ι ≫ p).fiber b) →
      GeometricallyConnected ((O.ι ≫ B.ι ≫ p).fiberToSpecResidueField b)) :
    ∃ A : U.Opens, IsAffineOpen A ∧ a ∈ A ∧ ∀ b ∈ A,
      GeometricallyConnected (((B.ι ''ᵁ O).ι ≫ p).fiberToSpecResidueField b) := by
  let q := O.ι ≫ B.ι ≫ p
  obtain ⟨v⟩ := hne
  have ha : a ∈ (⟨Set.range q, q.isOpenMap.isOpen_range⟩ : U.Opens) :=
    ⟨⟨(B.ι ≫ p).fiberι a v, show v ∈ (B.ι ≫ p).fiberι a ⁻¹ᵁ O by rw [hO]; trivial⟩,
      Scheme.Hom.apply_fiberι (B.ι ≫ p) a v⟩
  obtain ⟨A, hA, haA, hAq⟩ := exists_isAffineOpen_mem_and_subset ha
  refine ⟨A, hA, haA, fun b hb ↦ ?_⟩
  obtain ⟨o, ho⟩ := hAq hb
  have hq : (B.ι.isoImage O).hom ≫ (B.ι ''ᵁ O).ι ≫ p = q := by
    rw [Scheme.Hom.isoImage_hom_ι_assoc]
  have hsq : IsPullback (B.ι.isoImage O).hom q ((B.ι ''ᵁ O).ι ≫ p) (𝟙 U) :=
    .of_horiz_isIso ⟨by rw [hq, Category.comp_id]⟩
  exact geometricallyConnected_of_pullback_fiber hsq b (hconn b ⟨(q.fiberHomeo b).symm ⟨o, ho⟩⟩)

/-- Let `V` be a quasi-compact open of the base change of `f` to an étale neighbourhood `U` whose
fibres over an affine open neighbourhood `A` of the distinguished point are geometrically connected.
Then the inverse image of `V` in the base change of `f` to `A` is quasi-compact with geometrically
connected fibres. -/
private theorem quasiCompact_and_geometricallyConnected_preimage {X S U : Scheme.{u}} (f : X ⟶ S)
    [QuasiSeparated f] (u : U ⟶ S) [QuasiSeparatedSpace U] (V : (pullback f u).Opens)
    (hV : IsCompact (V : Set ↥(pullback f u))) (A : U.Opens) (hA : IsAffineOpen A)
    (hconn : ∀ b ∈ A, GeometricallyConnected ((V.ι ≫ pullback.snd f u).fiberToSpecResidueField b))
    (m : pullback f (A.ι ≫ u) ⟶ pullback f u)
    (hm : IsPullback m (pullback.snd f (A.ι ≫ u)) (pullback.snd f u) A.ι) :
    QuasiCompact (m ⁻¹ᵁ V).ι ∧
      GeometricallyConnected ((m ⁻¹ᵁ V).ι ≫ pullback.snd f (A.ι ≫ u)) := by
  have : IsAffine A.toScheme := hA
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.mp hV
  have hsq : IsPullback (m ∣_ V) ((m ⁻¹ᵁ V).ι ≫ pullback.snd f (A.ι ≫ u))
      (V.ι ≫ pullback.snd f u) A.ι :=
    (isPullback_morphismRestrict m V).paste_vert hm
  have : QuasiCompact ((m ⁻¹ᵁ V).ι ≫ pullback.snd f (A.ι ≫ u)) :=
    MorphismProperty.of_isPullback hsq (quasiCompact_of_compactSpace _)
  have : CompactSpace (m ⁻¹ᵁ V).toScheme :=
    QuasiCompact.compactSpace_of_compactSpace ((m ⁻¹ᵁ V).ι ≫ pullback.snd f (A.ι ≫ u))
  have : QuasiSeparatedSpace ↥(pullback f (A.ι ≫ u)) :=
    quasiSeparatedSpace_of_quasiSeparated (pullback.snd f (A.ι ≫ u))
  refine ⟨quasiCompact_of_compactSpace _, ?_⟩
  rw [GeometricallyConnected.iff_geometricallyConnected_fiber]
  exact fun a ↦ (geometricallyConnected_fiber_iff_of_isPullback hsq a).2 (hconn _ a.2)

/-- An open `W` whose trace on the fibre over `s` is `T` contains the same points over `s` as `T`.
-/
private theorem mem_iff_mem_image_fiberι {X S : Scheme.{u}} (f : X ⟶ S) {s : S} {W : X.Opens}
    {T : (f.fiber s).Opens} (hT : f.fiberι s ⁻¹ᵁ W = T) {x : X} (hx : f x = s) :
    x ∈ W ↔ x ∈ f.fiberι s '' (T : Set (f.fiber s)) := by
  subst hT
  exact ⟨fun h ↦ ⟨(f.fiberHomeo s).symm ⟨x, hx⟩, by simpa using h, by simp⟩,
    fun ⟨_, ht, htx⟩ ↦ htx ▸ ht⟩

/-- If an open `O` of an open `B` contains the fibre of `B` over `a`, then `O` and `B` have the same
points over `a`. -/
private theorem mem_ι_image_iff_of_fiber {P U : Scheme.{u}} (p : P ⟶ U) (B : P.Opens)
    (O : B.toScheme.Opens) {a : U} (hO : (B.ι ≫ p).fiberι a ⁻¹ᵁ O = ⊤) {x : P} (hx : p x = a) :
    x ∈ B.ι ''ᵁ O ↔ x ∈ B :=
  ⟨fun ⟨b, _, hb⟩ ↦ hb ▸ b.2, fun hxB ↦
    ⟨⟨x, hxB⟩, (mem_iff_mem_image_fiberι (B.ι ≫ p) hO hx).2
      ⟨((B.ι ≫ p).fiberHomeo a).symm ⟨⟨x, hxB⟩, hx⟩, trivial,
        Scheme.Hom.fiberι_fiberHomeo_symm _ _ _⟩, rfl⟩⟩

/-- Let `W` be an open of `X` whose trace on the fibre over `s` is the geometrically connected open
`T`, let `u : U ⟶ S` map `a` to `s`, and let `q : F ⟶ U` be finite locally free with a lift
`τ : F ⟶ X` into `W` and a point over `a`. Then `T` is over `a` the trace of a quasi-compact open of
`X ×_S U` with geometrically connected fibres near `a`. -/
private theorem exists_isCompact_opens_of_finite_section {X S U F : Scheme.{u}} (f : X ⟶ S) {s : S}
    (T : (f.fiber s).Opens) [LocallyOfFinitePresentation f] [QuasiSeparated f] [Flat f]
    [GeometricallyReduced f] [GeometricallyConnected (T.ι ≫ f.fiberToSpecResidueField s)]
    (u : U ⟶ S) {a : U} (ha : u a = s) {W : X.Opens} (hWT : f.fiberι s ⁻¹ᵁ W = T)
    [QuasiCompact ((pullback.fst f u ⁻¹ᵁ W).ι ≫ pullback.snd f u)] {q : F ⟶ U} {τ : F ⟶ X}
    (hq : IsFiniteLocallyFree q) (hτ : τ ≫ f = q ≫ u) (hFne : Nonempty (q.fiber a))
    (hτW : ∀ w, τ w ∈ W) :
    ∃ V : (pullback f u).Opens, IsCompact (V : Set ↥(pullback f u)) ∧
      (∃ A : U.Opens, IsAffineOpen A ∧ a ∈ A ∧ ∀ b ∈ A,
        GeometricallyConnected ((V.ι ≫ pullback.snd f u).fiberToSpecResidueField b)) ∧
      ∀ x : ↥(pullback f u), pullback.snd f u x = a →
        (x ∈ V ↔ pullback.fst f u x ∈ f.fiberι s '' (T : Set (f.fiber s))) := by
  let B := pullback.fst f u ⁻¹ᵁ W
  let p := pullback.snd f u
  have := geometricallyReduced_comp_opens p B
  let σ : F ⟶ B.toScheme := IsOpenImmersion.lift B.ι (pullback.lift τ q hτ) <| by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change pullback.fst f u (pullback.lift τ q hτ w) ∈ W
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
    exact hτW w
  have hσ : σ ≫ B.ι ≫ p = q :=
    (IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (pullback.lift_snd _ _ _)
  have hBconn : GeometricallyConnected ((B.ι ≫ p).fiberToSpecResidueField a) :=
    (geometricallyConnected_fiber_iff_of_isPullback (isPullback_preimage_ι_comp_snd f u W) a).2
      (ha ▸ geometricallyConnected_fiber_ι_comp f s W T hWT)
  obtain ⟨O, hO, hOfib, hOconn⟩ := exists_isCompact_opens_geometricallyConnected_fibers (B.ι ≫ p) q
    σ hσ a ⟨inferInstance, inferInstance, inferInstance⟩ inferInstance hq hFne
    (fun _ ↦ inferInstance) hBconn
  have hBne : Nonempty ((B.ι ≫ p).fiber a) := by
    obtain ⟨w⟩ := hFne
    refine ⟨((B.ι ≫ p).fiberHomeo _).symm ⟨σ (q.fiberι _ w), ?_⟩⟩
    change (B.ι ≫ p) (σ (q.fiberι _ w)) = a
    rw [← Scheme.Hom.comp_apply, hσ, Scheme.Hom.apply_fiberι]
  refine ⟨B.ι ''ᵁ O, ?_,
    exists_isAffineOpen_geometricallyConnected_ι_comp p B O a hBne hOfib hOconn,
    fun x hx ↦ ?_⟩
  · rw [Scheme.Hom.coe_image]
    exact hO.image B.ι.continuous
  have hxs : f (pullback.fst f u x) = s := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hx, ha]
  exact (mem_ι_image_iff_of_fiber p B O hOfib hx).trans (mem_iff_mem_image_fiberι f hWT hxs)

/-- A geometrically connected open in the fibre over `s` is, after an affine elementary étale
neighbourhood `U` of `s`, the trace of a quasi-compact open `V` of the base change with
geometrically connected fibres near the distinguished point. -/
private theorem exists_isCompact_opens_etaleNeighborhood {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (T : (f.fiber s).Opens) (hfp : FinitePresentation f) [Flat f] [GeometricallyReduced f]
    [GeometricallyConnected (T.ι ≫ f.fiberToSpecResidueField s)] :
    ∃ U : EtaleNeighborhood S s, U.IsElementary ∧ IsAffine U.scheme ∧
      ∃ V : (pullback f U.toBase).Opens, IsCompact (V : Set ↥(pullback f U.toBase)) ∧
        (∃ A : U.scheme.Opens, IsAffineOpen A ∧ U.point ∈ A ∧ ∀ b ∈ A,
          GeometricallyConnected ((V.ι ≫ pullback.snd f U.toBase).fiberToSpecResidueField b)) ∧
        ∀ x : ↥(pullback f U.toBase), pullback.snd f U.toBase x = U.point →
          (x ∈ V ↔ pullback.fst f U.toBase x ∈ f.fiberι s '' (T : Set (f.fiber s))) := by
  have := hfp.locallyOfFinitePresentation
  have := hfp.quasiCompact
  have := hfp.quasiSeparated
  obtain ⟨S₀, hS₀, hsS₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : S.Opens)) (x := s) trivial
  have hTne : (T : Set (f.fiber s)).Nonempty := by
    obtain ⟨x, -⟩ := (T.ι ≫ f.fiberToSpecResidueField s).surjective default
    exact ⟨x.1, x.2⟩
  obtain ⟨W, hW, hWT, hWS⟩ := exists_isCompact_opens_preimage_fiber_eq f s T S₀ hsS₀
  obtain ⟨y, hyT, hycl, hyCM⟩ := exists_closed_cohenMacaulay_point_mem_opens f s T hTne
  obtain ⟨Z, i, z, _, hiz, -, _, _, -, hz⟩ :=
    DCAG.AlgebraicGeometry.exists_regularImmersion_locallyQuasiFinite_of_isCohenMacaulayAt
      f (f.fiberι s y) ⟨_, hyCM⟩
      (isClosed_singleton_asFiber_fiberι f s y (mem_closedPoints_iff.mp hycl))
  have hzs : f (i z) = s := hiz ▸ Scheme.Hom.apply_fiberι f s y
  obtain ⟨U, hU, hUa, hUS, F, q, τ, hq, hτ, hFne, hτW⟩ := exists_elementary_finite_section f i z hzs
    (by rwa [hiz]) W (hiz ▸ show y ∈ f.fiberι s ⁻¹ᵁ W from hWT ▸ hyT) S₀ hsS₀
  have := quasiCompact_preimage_ι_comp_snd f U.toBase W hW S₀ hS₀ hWS hUS
  exact ⟨U, hU, hUa, exists_isCompact_opens_of_finite_section f T U.toBase U.map_point hWT hq hτ
    hFne hτW⟩

/-- **Tag 055W**: a geometrically connected open in a fibre of a flat morphism of finite
presentation with geometrically reduced fibres is, after an affine elementary étale base change, the
trace on the fibre of a quasi-compact open with geometrically connected fibres. -/
@[stacks 055W]
theorem exists_elementaryEtaleNeighborhood_open_geometricallyConnected
    {X S : Scheme.{u}} (f : X ⟶ S) (s : S) (T : (f.fiber s).Opens)
    (hfp : FinitePresentation f) [Flat f] [GeometricallyReduced f]
    [GeometricallyConnected (T.ι ≫ f.fiberToSpecResidueField s)] :
    ∃ (U : EtaleNeighborhood S s) (_ : U.IsElementary) (_ : IsAffine U.scheme)
      (V : (pullback f U.toBase).Opens),
      QuasiCompact V.ι ∧ GeometricallyConnected (V.ι ≫ pullback.snd f U.toBase) ∧
      ∀ x : (pullback.snd f U.toBase).fiber U.point,
        ((pullback.snd f U.toBase).fiberι U.point x ∈ V) ↔
          pullback.fst f U.toBase ((pullback.snd f U.toBase).fiberι U.point x) ∈
            f.fiberι s '' (T : Set (f.fiber s)) := by
  have := hfp.quasiSeparated
  obtain ⟨U, hU, hUa, V, hV, ⟨A, hA, hUA, hconn⟩, hVT⟩ :=
    exists_isCompact_opens_etaleNeighborhood f s T hfp
  let UA : EtaleNeighborhood U.scheme U.point := .ofEtale A.ι ⟨U.point, hUA⟩
  let m : pullback f (A.ι ≫ U.toBase) ⟶ pullback f U.toBase :=
    pullback.map _ _ _ _ (𝟙 X) A.ι (𝟙 S) (by simp) (by simp)
  have hm := isPullback_pullbackMap_comp f U.toBase A.ι
  have hmfst : m ≫ pullback.fst f U.toBase = pullback.fst f (A.ι ≫ U.toBase) :=
    pullbackMap_comp_fst f U.toBase A.ι
  obtain ⟨hqc, hgc⟩ :=
    quasiCompact_and_geometricallyConnected_preimage f U.toBase V hV A hA hconn m hm
  refine ⟨U.comp UA, hU.comp (EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion A.ι _), hA,
    m ⁻¹ᵁ V, hqc, hgc, fun x ↦ ?_⟩
  set y := (pullback.snd f (U.comp UA).toBase).fiberι (U.comp UA).point x
  have hy : pullback.snd f U.toBase (m y) = U.point :=
    (congrArg (fun k : pullback f (A.ι ≫ U.toBase) ⟶ U.scheme ↦ k y) hm.w).trans
      (congrArg A.ι (Scheme.Hom.apply_fiberι (pullback.snd f (U.comp UA).toBase) _ x))
  refine (hVT (m y) hy).trans ?_
  exact iff_of_eq (congrArg (fun k : _ ⟶ X ↦ k y ∈ f.fiberι s '' (T : Set (f.fiber s))) hmfst)

end AlgebraicGeometry
