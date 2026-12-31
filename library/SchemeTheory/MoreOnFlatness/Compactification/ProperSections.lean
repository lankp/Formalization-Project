/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Compactification/ProperSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.MoreOnFlatness.Blowup.Separation

/-!
# Sections of proper morphisms and boundaries

Let `V` be an open of a scheme `Y`, `p : V ⟶ U` a proper morphism and `e : W ⟶ V` a section
of `p` over an open `W` of `U`.  The boundary is the set of the points of `V` that do not lie over
`W`.

## Main results

* `DCAG.Compactification.isClosedImmersion_lift_of_section`: let `T` be an open of `Y` that contains
  `W` and contains no point of the boundary. Then `W ⟶ U ×_S T` is a closed immersion.
* `DCAG.Compactification.section_range_disjoint_boundary_closure`: the section does not meet the
  closure of the boundary.
* `DCAG.Compactification.blowup_separates_proper_preimages_of_open_complements`: if `U` is the union
  of two opens, then after a `V`-admissible blowup the closures of the sets of points over the two
  complements are disjoint.
* `DCAG.Compactification.disjoint_image_boundaries_of_isIso_near_closure`: a criterion for the
  inverse images of two closed sets in a fibre product to be disjoint.
* `DCAG.Compactification.isNoetherian_of_isProper`: a scheme proper over a Noetherian scheme is
  Noetherian.

## References

* [Stacks Project, Tag 0ATU](https://stacks.math.columbia.edu/tag/0ATU)
* [Stacks Project, Tag 0F3V](https://stacks.math.columbia.edu/tag/0F3V)
* [Stacks Project, Tag 0F40](https://stacks.math.columbia.edu/tag/0F40)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Compactification

/-- The maps on points of an equality `f ≫ g = h`. -/
private theorem comp_base_apply_eq {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (H : f ≫ g = h) (x : X) : g.base (f.base x) = h.base x :=
  congrArg (fun k : X ⟶ Z ↦ k.base x) H

/-- If `c ∘ v` has values in `V`, then `v` has values in the inverse image of `V`. -/
private theorem range_subset_range_ι_preimage {A X Y : Scheme.{u}} (c : X ⟶ Y) (V : Y.Opens)
    (v : A ⟶ X) (h : ∀ a, c.base (v.base a) ∈ V) :
    Set.range v.base ⊆ Set.range (c ⁻¹ᵁ V).ι.base := by
  rintro _ ⟨a, rfl⟩
  exact ⟨⟨v.base a, h a⟩, rfl⟩

/-- A section of `p` over `W` is a section of the restriction of `p` to the inverse image of `W`. -/
private theorem exists_section_restrict {U Z : Scheme.{u}} (W : U.Opens) (p : Z ⟶ U)
    (e : W.toScheme ⟶ Z) [IsOpenImmersion e] (he : e ≫ p = W.ι) :
    ∃ s : W.toScheme ⟶ (p ⁻¹ᵁ W).toScheme, IsOpenImmersion s ∧
      s ≫ (p ⁻¹ᵁ W).ι = e ∧ s ≫ (p ∣_ W) = 𝟙 W.toScheme := by
  have hsub := range_subset_range_ι_preimage p W e fun w => by
    rw [comp_base_apply_eq he]
    exact w.2
  refine ⟨IsOpenImmersion.lift _ e hsub, inferInstance, IsOpenImmersion.lift_fac _ _ _, ?_⟩
  apply (cancel_mono W.ι).1
  rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, IsOpenImmersion.lift_fac, he,
    Category.id_comp]

/-- Let `V` be an open of a scheme `Y` separated over `S`.  The graph `V ⟶ U ×_S Y` of a proper
morphism `V ⟶ U` over `S` is a closed immersion. -/
theorem proper_graph_closedImmersion {S U Y : Scheme.{u}}
    (f : U ⟶ S) (q : Y ⟶ S) [IsSeparated q]
    (V : Y.Opens) (p : V.toScheme ⟶ U) [IsProper p]
    (h : p ≫ f = V.ι ≫ q) :
    IsClosedImmersion (pullback.lift p V.ι h) := by
  let m : V.toScheme ⟶ pullback f q := pullback.lift p V.ι h
  have : IsProper (m ≫ pullback.fst f q) := by
    rw [show m ≫ pullback.fst f q = p from pullback.lift_fst _ _ _]
    infer_instance
  have : Mono (m ≫ pullback.snd f q) := by
    rw [show m ≫ pullback.snd f q = V.ι from pullback.lift_snd _ _ _]
    infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono m).2
    ⟨IsProper.of_comp m (pullback.fst f q), mono_of_mono m (pullback.snd f q)⟩

/-- Let `V` and `T` be opens of a scheme `Y` separated over `S`.  The graph `V ∩ T ⟶ U ×_S T` of a
proper morphism `V ⟶ U` over `S` is a closed immersion. -/
theorem proper_graph_restrict_closedImmersion {S U Y : Scheme.{u}}
    (f : U ⟶ S) (q : Y ⟶ S) [IsSeparated q]
    (V : Y.Opens) (p : V.toScheme ⟶ U) [IsProper p]
    (h : p ≫ f = V.ι ≫ q) (T : Y.Opens) :
    ∃ g : (V.ι ⁻¹ᵁ T).toScheme ⟶ pullback f (T.ι ≫ q),
      IsClosedImmersion g ∧
      g ≫ pullback.fst f (T.ι ≫ q) = (V.ι ⁻¹ᵁ T).ι ≫ p ∧
      g ≫ pullback.snd f (T.ι ≫ q) = V.ι ∣_ T := by
  have := proper_graph_closedImmersion f q V p h
  let t : pullback f (T.ι ≫ q) ⟶ pullback f q :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ T.ι) (by simp [pullback.condition])
  let g : (V.ι ⁻¹ᵁ T).toScheme ⟶ pullback f (T.ι ≫ q) :=
    pullback.lift ((V.ι ⁻¹ᵁ T).ι ≫ p) (V.ι ∣_ T) (by
      rw [Category.assoc, h, ← Category.assoc, ← Category.assoc, morphismRestrict_ι])
  have ht : IsPullback (pullback.snd f (T.ι ≫ q)) t T.ι (pullback.snd f q) := by
    refine (IsPullback.of_right (h₁₂ := pullback.fst f q) (h₂₂ := q) (v₁₃ := f) ?_
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f q)).flip
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback f (T.ι ≫ q)
  have hg : IsPullback g (V.ι ⁻¹ᵁ T).ι t (pullback.lift p V.ι h) := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f (T.ι ≫ q)) (h₂₂ := pullback.snd f q)
      (v₁₃ := T.ι) ?_ (by ext <;> simp [g, t, morphismRestrict_ι]) ht
    rw [pullback.lift_snd, pullback.lift_snd]
    exact isPullback_morphismRestrict V.ι T
  exact ⟨g, MorphismProperty.of_isPullback hg.flip inferInstance, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩

/-- A section of a separated morphism is a closed immersion.  See also [EGA, I 5.4.2]. -/
@[ega "I 5.4.6", sga "3 VIB 5.6.3" "(i) ⇒ (ii)"]
theorem section_closedImmersion_of_isSeparated {T U : Scheme.{u}}
    (p : T ⟶ U) [IsSeparated p] (s : U ⟶ T)
    (hs : s ≫ p = 𝟙 U) : IsClosedImmersion s := by
  let graph : U ⟶ pullback (s ≫ p) p :=
    pullback.lift (𝟙 U) s (Category.id_comp (s ≫ p))
  have hgraph : IsClosedImmersion graph := by infer_instance
  have : IsIso (pullback.snd (s ≫ p) p) := by rw [hs]; infer_instance
  have hcomp : IsClosedImmersion (graph ≫ pullback.snd (s ≫ p) p) := inferInstance
  rwa [show graph ≫ pullback.snd (s ≫ p) p = s from pullback.lift_snd _ _ _] at hcomp

/-- Let `p : Z ⟶ U` be proper and `e` a section of `p` over the open `W`.  Then `e` is a closed
immersion into every open of `Z` that contains its image and lies over `W`. -/
theorem section_closedImmersion_in_open {U Z : Scheme.{u}}
    (W : U.Opens) (p : Z ⟶ U) [IsProper p]
    (e : W.toScheme ⟶ Z) [IsOpenImmersion e] (he : e ≫ p = W.ι)
    (T : Z.Opens) (hET : Set.range e.base ⊆ (T : Set Z))
    (hTW : T ≤ p ⁻¹ᵁ W) :
    IsClosedImmersion (IsOpenImmersion.lift T.ι e (by simpa using hET)) := by
  obtain ⟨s, -, hse, hs⟩ := exists_section_restrict W p e he
  have hsclosed : IsClosedImmersion s :=
    section_closedImmersion_of_isSeparated (p ∣_ W) s hs
  let eT : W.toScheme ⟶ T.toScheme :=
    IsOpenImmersion.lift T.ι e (by simpa using hET)
  let i : T.toScheme ⟶ (p ⁻¹ᵁ W).toScheme := Z.homOfLE hTW
  have heTi : eT ≫ i = s := by
    apply (cancel_mono (p ⁻¹ᵁ W).ι).1
    calc
      (eT ≫ i) ≫ (p ⁻¹ᵁ W).ι = eT ≫ T.ι := by
        rw [Category.assoc, Scheme.homOfLE_ι]
      _ = e := IsOpenImmersion.lift_fac _ _ _
      _ = s ≫ (p ⁻¹ᵁ W).ι := hse.symm
  have : IsClosedImmersion (eT ≫ i) := by rw [heTi]; exact hsclosed
  exact IsClosedImmersion.of_comp eT i

/-- Let `V` and `T` be opens of a scheme `Y` separated over `S`, `p : V ⟶ U` a proper morphism over
`S` and `e` a section of `p` over the open `W` of `U`.  If `e` factors through `T` and `V ∩ T` lies
over `W`, then `W ⟶ U ×_S T` is a closed immersion. -/
theorem isClosedImmersion_lift_of_section {S U Y : Scheme.{u}}
    (f : U ⟶ S) (q : Y ⟶ S) [IsSeparated q] (W : U.Opens) (V T : Y.Opens)
    (e : W.toScheme ⟶ V.toScheme) [IsOpenImmersion e]
    (p : V.toScheme ⟶ U) [IsProper p] (he : e ≫ p = W.ι) (h : p ≫ f = V.ι ≫ q)
    (gT : W.toScheme ⟶ T.toScheme) (hgT : gT ≫ T.ι = e ≫ V.ι)
    (hcross : W.ι ≫ f = gT ≫ (T.ι ≫ q)) (hTW : V.ι ⁻¹ᵁ T ≤ p ⁻¹ᵁ W) :
    IsClosedImmersion (pullback.lift W.ι gT hcross) := by
  have hET : Set.range e.base ⊆ (V.ι ⁻¹ᵁ T : Set V.toScheme) := by
    rintro _ ⟨w, rfl⟩
    change (e ≫ V.ι).base w ∈ T
    rw [← comp_base_apply_eq hgT]
    exact (gT w).2
  have := section_closedImmersion_in_open W p e he (V.ι ⁻¹ᵁ T) hET hTW
  obtain ⟨g, hg, hgfst, hgsnd⟩ := proper_graph_restrict_closedImmersion f q V p h T
  have hs : IsOpenImmersion.lift (V.ι ⁻¹ᵁ T).ι e (by simpa using hET) ≫ g =
      pullback.lift W.ι gT hcross := by
    apply pullback.hom_ext
    · rw [Category.assoc, hgfst, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, he]
    · rw [Category.assoc, hgsnd, pullback.lift_snd, ← cancel_mono T.ι, Category.assoc,
        morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, hgT]
  rw [← hs]
  infer_instance

/-- A scheme proper over a Noetherian scheme is Noetherian. -/
theorem isNoetherian_of_isProper {X S : Scheme.{u}}
    (f : X ⟶ S) [IsNoetherian S] [IsProper f] : IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  exact ⟨⟩

/-- The underlying set of a quasi-compact open subscheme is compact. -/
private theorem isCompact_of_compactSpace_toScheme {X : Scheme.{u}} (U : X.Opens)
    [CompactSpace U.toScheme] : IsCompact (U : Set X) := by
  simpa [Scheme.Hom.coe_opensRange] using isCompact_univ.image U.ι.continuous

/-- Let a quasi-compact and quasi-separated scheme `X` be the union of two quasi-compact opens.  The
inverse images of the two complements are closed, constructible and disjoint. -/
theorem preimage_complements_closed_constructible_disjoint
    {X Y : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X] (p : Y ⟶ X)
    (U₁ U₂ : X.Opens) [QuasiCompact U₁.ι] [QuasiCompact U₂.ι]
    (hcover : U₁ ⊔ U₂ = ⊤) :
    IsClosed (p.base ⁻¹' ((U₁ : Set X)ᶜ)) ∧
      IsClosed (p.base ⁻¹' ((U₂ : Set X)ᶜ)) ∧
      Topology.IsConstructible (p.base ⁻¹' ((U₁ : Set X)ᶜ)) ∧
      Topology.IsConstructible (p.base ⁻¹' ((U₂ : Set X)ᶜ)) ∧
      Disjoint (p.base ⁻¹' ((U₁ : Set X)ᶜ)) (p.base ⁻¹' ((U₂ : Set X)ᶜ)) := by
  have hclosed₁ : IsClosed ((U₁ : Set X)ᶜ) := U₁.isOpen.isClosed_compl
  have hclosed₂ : IsClosed ((U₂ : Set X)ᶜ) := U₂.isOpen.isClosed_compl
  have hconstructible : ∀ (U' : X.Opens) [QuasiCompact U'.ι],
      Topology.IsConstructible ((U' : Set X)ᶜ) := fun U' _ => by
    have : CompactSpace U'.toScheme := (quasiCompact_iff_compactSpace U'.ι).mp inferInstance
    exact ((isCompact_of_compactSpace_toScheme U').isConstructible U'.isOpen).compl
  have hdisjoint : Disjoint ((U₁ : Set X)ᶜ) ((U₂ : Set X)ᶜ) := by
    apply Set.disjoint_left.mpr
    intro x hx₁ hx₂
    have hx : x ∈ U₁ ⊔ U₂ := by simp [hcover]
    rcases hx with hx | hx
    · exact hx₁ hx
    · exact hx₂ hx
  exact ⟨hclosed₁.preimage p.continuous, hclosed₂.preimage p.continuous,
    p.isConstructible_preimage (hconstructible U₁),
    p.isConstructible_preimage (hconstructible U₂), hdisjoint.preimage _⟩

/-- Let `V` be an open of `Y`, `p : V ⟶ U` a proper morphism and `U` the union of two quasi-compact
opens.  There is a `V`-admissible blowup of `Y` in which the closures of the sets of points over the
two complements are disjoint. -/
theorem blowup_separates_proper_preimages_of_open_complements
    {S U Y : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S]
    [CompactSpace U] [QuasiSeparatedSpace U]
    [CompactSpace Y] [QuasiSeparatedSpace Y]
    (V : Y.Opens) (p : V.toScheme ⟶ U) (hp : IsProper p)
    (U₁ U₂ : U.Opens) [QuasiCompact U₁.ι] [QuasiCompact U₂.ι]
    (hcover : U₁ ⊔ U₂ = ⊤) :
    ∃ (Y' : Scheme.{u}) (b : Y' ⟶ Y),
      DCAG.Blowup.IsAdmissibleBlowup V b ∧
        Disjoint
          (closure (b.base ⁻¹' (V.ι.base ''
            (p.base ⁻¹' ((U₁ : Set U)ᶜ)))))
          (closure (b.base ⁻¹' (V.ι.base ''
            (p.base ⁻¹' ((U₂ : Set U)ᶜ))))) := by
  let : IsProper p := hp
  have : CompactSpace V.toScheme := (quasiCompact_iff_compactSpace p).mp inferInstance
  have hVcompact := isCompact_of_compactSpace_toScheme V
  have hsets := preimage_complements_closed_constructible_disjoint p U₁ U₂ hcover
  exact AlgebraicGeometry.exists_isAdmissibleBlowup_disjoint_closures
    V hVcompact _ _ hsets.1 hsets.2.1 hsets.2.2.1 hsets.2.2.2.1 hsets.2.2.2.2

/-- The image of a section of `p` over `W` does not meet the closure of the set of points of `V`
that do not lie over `W`. -/
theorem section_range_disjoint_boundary_closure
    {U Y : Scheme.{u}} (W : U.Opens) (V : Y.Opens)
    (e : W.toScheme ⟶ V.toScheme) (p : V.toScheme ⟶ U)
    [IsOpenImmersion e] (he : e ≫ p = W.ι) :
    Disjoint (Set.range (e ≫ V.ι).base)
      (closure (V.ι.base '' (p.base ⁻¹' ((W : Set U)ᶜ)))) := by
  let E : Set Y := Set.range (e ≫ V.ι).base
  let B : Set Y := V.ι.base '' (p.base ⁻¹' ((W : Set U)ᶜ))
  have hE : IsOpen E := (e ≫ V.ι).isOpenEmbedding.isOpen_range
  have hEB : Disjoint E B := by
    apply Set.disjoint_left.mpr
    rintro y ⟨x, rfl⟩ ⟨z, hzW, hzY⟩
    have hzY' : V.ι z = V.ι (e.base x) := by
      simpa only [Scheme.Hom.comp_base, TopCat.hom_comp,
        ContinuousMap.coe_comp, Function.comp_apply] using hzY
    have hzx : z = e.base x := V.ι.isOpenEmbedding.injective hzY'
    exact hzW (by rw [hzx, comp_base_apply_eq he]; exact x.2)
  exact hEB.closure_right hE

/-- Let `B` be closed and disjoint from `C`.  If the inverse image of `A` under `p` lies in that of
`B` under `q` and inverse images under `p` commute with the closure of `A`, then the inverse images
of the closure of `A` and of `C` are disjoint. -/
theorem disjoint_cross_boundary_of_closure_preimage
    {X Y Z : Scheme.{u}} (p : Z ⟶ X) (q : Z ⟶ Y)
    (A : Set X) (B C : Set Y) (hB : IsClosed B) (hBC : Disjoint B C)
    (hAB : p.base ⁻¹' A ⊆ q.base ⁻¹' B)
    (hclosure : p.base ⁻¹' closure A ⊆ closure (p.base ⁻¹' A)) :
    Disjoint (p.base ⁻¹' closure A) (q.base ⁻¹' C) :=
  (hBC.preimage _).mono_left <|
    hclosure.trans <| (closure_mono hAB).trans (hB.preimage q.continuous).closure_subset

/-- If `p` is an isomorphism over a neighbourhood of the closure of `A`, then the inverse image of
the closure of `A` lies in the closure of the inverse image of `A`. -/
theorem preimage_closure_subset_of_isIso_restrict
    {X Y : Scheme.{u}} (p : X ⟶ Y) (N : Y.Opens) (A : Set Y)
    (hAN : closure A ⊆ (N : Set Y)) [IsIso (p ∣_ N)] :
    p.base ⁻¹' closure A ⊆ closure (p.base ⁻¹' A) := by
  let O : X.Opens := p ⁻¹ᵁ N
  let r : O.toScheme ⟶ N.toScheme := p ∣_ N
  have : IsOpenImmersion r := by dsimp [r]; infer_instance
  intro x hx
  have hxO : x ∈ (O : Set X) := hAN hx
  let y : O.toScheme := ⟨x, hxO⟩
  have hpy : N.ι.base (r.base y) = p.base x := comp_base_apply_eq (morphismRestrict_ι p N) y
  have hN : r.base y ∈ N.ι.base ⁻¹' closure A := by
    change N.ι.base (r.base y) ∈ closure A
    rw [hpy]
    exact hx
  have hNcl : r.base y ∈ closure (N.ι.base ⁻¹' A) :=
    N.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hN
  have hOcl : y ∈ closure (r.base ⁻¹' (N.ι.base ⁻¹' A)) :=
    r.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hNcl
  have hXcl : O.ι.base y ∈
      closure (O.ι.base '' (r.base ⁻¹' (N.ι.base ⁻¹' A))) :=
    image_closure_subset_closure_image O.ι.continuous ⟨y, hOcl, rfl⟩
  have hsub : O.ι.base '' (r.base ⁻¹' (N.ι.base ⁻¹' A)) ⊆
      p.base ⁻¹' A := by
    rintro z ⟨z', hz', rfl⟩
    change p.base (O.ι.base z') ∈ A
    exact comp_base_apply_eq (morphismRestrict_ι p N) z' ▸ hz'
  exact closure_mono hsub hXcl

/-- A morphism that is an isomorphism over the open `N` is injective on the inverse image of `N`. -/
theorem injOn_preimage_of_isIso_restrict
    {X Y : Scheme.{u}} (p : X ⟶ Y) (N : Y.Opens) [IsIso (p ∣_ N)] :
    Set.InjOn p.base (p.base ⁻¹' (N : Set Y)) := by
  intro x hx y hy hxy
  let O := p ⁻¹ᵁ N
  let x' : O.toScheme := ⟨x, hx⟩
  let y' : O.toScheme := ⟨y, hy⟩
  have hxy' : (p ∣_ N).base x' = (p ∣_ N).base y' := by
    apply N.ι.isOpenEmbedding.injective
    rw [comp_base_apply_eq (morphismRestrict_ι p N) x',
      comp_base_apply_eq (morphismRestrict_ι p N) y']
    exact hxy
  exact congrArg Subtype.val ((p ∣_ N).isOpenEmbedding.injective hxy')

/-- Let `p` be injective over `N`, `B ⊆ N` and every point of `B` the image of some `a w`.  If `q`
maps the `a w` over `B` to `C`, then `q` maps the inverse image of `B` to `C`. -/
theorem preimage_subset_of_injOn_and_range
    {X Y Z W : Type*} (p : Z → X) (q : Z → Y) (a : W → Z)
    (B : Set X) (C : Set Y) (N : Set X)
    (hBN : B ⊆ N) (hinj : Set.InjOn p (p ⁻¹' N))
    (hsurj : B ⊆ Set.range (p ∘ a))
    (hmap : a ⁻¹' (p ⁻¹' B) ⊆ a ⁻¹' (q ⁻¹' C)) :
    p ⁻¹' B ⊆ q ⁻¹' C := by
  intro z hz
  obtain ⟨w, hw⟩ := hsurj hz
  have hpa : p (a w) = p z := hw
  have haw : p (a w) ∈ B := by rw [hpa]; exact hz
  have haz : a w = z := hinj (hBN haw) (hBN hz) hpa
  rw [← haz]
  exact hmap haw

/-- Let `p : Z ⟶ X` be an isomorphism over a neighbourhood of the closure of `B` and `q : Z ⟶ Y`.
Suppose that `B` lies in the image of `a : W ⟶ Z` and that `q` maps the points of `W` over `B` to
the closure of `C`.  If the closures of `C` and `D` are disjoint, then so are the inverse images of
the closures of `B` and `D`. -/
theorem disjoint_image_boundaries_of_isIso_near_closure
    {X Y Z W : Scheme.{u}} (p : Z ⟶ X) (q : Z ⟶ Y) (a : W ⟶ Z)
    (N : X.Opens) (B : Set X) (C D : Set Y)
    [IsIso (p ∣_ N)]
    (hBN : closure B ⊆ (N : Set X))
    (hsurj : B ⊆ Set.range (p.base ∘ a.base))
    (hmap : a.base ⁻¹' (p.base ⁻¹' B) ⊆
      a.base ⁻¹' (q.base ⁻¹' closure C))
    (hdisj : Disjoint (closure C) (closure D)) :
    Disjoint (p.base ⁻¹' closure B) (q.base ⁻¹' closure D) := by
  have hB : B ⊆ (N : Set X) := fun _ hx => hBN (subset_closure hx)
  have hpre : p.base ⁻¹' B ⊆ q.base ⁻¹' closure C :=
    preimage_subset_of_injOn_and_range p.base q.base a.base B
      (closure C) (N : Set X) hB
      (injOn_preimage_of_isIso_restrict p N) hsurj hmap
  exact disjoint_cross_boundary_of_closure_preimage p q B (closure C)
    (closure D) isClosed_closure hdisj hpre
    (preimage_closure_subset_of_isIso_restrict p N B hBN)

/-- If `p` is an isomorphism over `U` and `e` an isomorphism, then `e ≫ p` is an isomorphism over
`U`. -/
theorem isIso_restrict_of_iso_over {X Y Z : Scheme.{u}}
    (e : X ≅ Y) (p : Y ⟶ Z) (U : Z.Opens)
    [IsIso (p ∣_ U)] : IsIso ((e.hom ≫ p) ∣_ U) := by
  have : IsIso e.hom := Iso.isIso_hom e
  have he : IsIso (e.hom ∣_ (p ⁻¹ᵁ U)) := inferInstance
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' he inferInstance

end DCAG.Compactification
