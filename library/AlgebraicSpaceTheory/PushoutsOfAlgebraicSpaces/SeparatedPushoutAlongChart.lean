/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/SeparatedPushoutAlongChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.SeparatedElementarySquarePushout
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalChart
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquareGluing

/-!
# Separated pushouts along an open immersion and an étale morphism

Let `U` and `N` be separated over `Y`, `j : U₁ ⟶ N` an open immersion and `f : U₁ ⟶ U` a separated
étale morphism over `Y`.

## Main results

* `AlgebraicGeometry.Space.exists_isSeparated_isPushout_of_isClosedMap_offDiagonal`: the pushout `W
  = U ⊔_{U₁} N` is separated over `Y` if `U₁ ⟶ U ×_Y N` is closed and the closed sets of points of
  `U₁ ×_U U₁` off the diagonal have closed image in `N ×_Y N`
* `AlgebraicGeometry.Space.isClosedMorphism_pullbackLift_openSubspaceOfPoints`,
  `AlgebraicGeometry.Space.isClosed_image_pullbackMap_openSubspaceOfPoints`: the two conditions for
  an open subspace given by a set of points
* `AlgebraicGeometry.Space.exists_isSeparated_pushout_offDiagonal_chart`,
  `AlgebraicGeometry.Space.exists_isSeparated_pushout_of_isOpenImmersion`: the separated pushouts
  for a proper extension of an étale morphism and of an open immersion

## References

* [Stacks Project, Tag 0DVJ](https://stacks.math.columbia.edu/tag/0DVJ)
* [Stacks Project, Tag 0F45](https://stacks.math.columbia.edu/tag/0F45)
* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Topology

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Let `U` and `N` be separated over `Y`, `j : U₁ ⟶ N` an open immersion and `f : U₁ ⟶ U` a
separated étale morphism over `Y`.  If `U₁ ⟶ U ×_Y N` is closed and the image in `N ×_Y N` of every
closed set of points of `U₁ ×_U U₁` off the diagonal is closed, then there is a pushout `W = U
⊔_{U₁} N` of algebraic spaces which is separated over `Y`.  Its square is an elementary
distinguished square and cartesian. -/
theorem exists_isSeparated_isPushout_of_isClosedMap_offDiagonal {Y U N : AlgebraicSpaces B S hS}
    {U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU₁ : IsAlgebraicSpace B S hS U₁) {j : U₁ ⟶ N.obj}
    (hj : IsOpenImmersion B S hS j) {f : U₁ ⟶ U.obj} (hf : IsEtale B S hS f)
    (hfsep : IsSeparated B S hS f) {qU : U.obj ⟶ Y.obj} {qN : N.obj ⟶ Y.obj}
    (hqU : IsSeparated B S hS qU) (hqN : IsSeparated B S hS qN) (hcomm : f ≫ qU = j ≫ qN)
    (hUV : IsClosedMorphism B S hS (pullback.lift f j hcomm : U₁ ⟶ pullback qU qN))
    (hO : ∀ K : Set (points B S hS (pullback f f)), IsClosed K →
      Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal f))) →
      IsClosed (pointsMap B S hS _ (pullback.map f f qN qN j j qU hcomm hcomm) '' K)) :
    ∃ (W : AlgebraicSpaces B S hS) (Uw : Subfunctor W.obj) (e : U.obj ≅ Uw.toFunctor)
      (fW : N ⟶ W) (g : W.obj ⟶ Y.obj),
      IsElementaryDistinguishedSquare B S hS W.property Uw fW.hom ∧
      IsPullback j f fW.hom (e.hom ≫ Uw.ι) ∧
      IsPushout (ObjectProperty.homMk j : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ⟶ N)
        (ObjectProperty.homMk f : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ⟶ U) fW
        (ObjectProperty.homMk (e.hom ≫ Uw.ι) : U ⟶ W) ∧
      e.hom ≫ Uw.ι ≫ g = qU ∧ fW.hom ≫ g = qN ∧ IsSeparated B S hS g := by
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  let t := asIso (Subfunctor.toRange j)
  have ht : t.hom ≫ (Subfunctor.range j).ι = j := Subfunctor.toRange_ι j
  have hV' : IsOpenSubspace B S hS (Subfunctor.range j) :=
    isOpenSubspace_subfunctorRange B S hS hU₁ hj
  have hte : IsEtale B S hS (t.inv ≫ f) := isEtale_comp B S hS (isEtale_of_isIso B S hS _) hf
  have hts := isSeparated_comp B S hS _ _ (isSeparated_of_isIso B S hS t.inv) hfsep
  obtain ⟨W, Uw, e, fW, hsq, hP⟩ := exists_pushout_isElementaryDistinguishedSquare B S hS U N
    (Subfunctor.range j) hV' (t.inv ≫ f) hte hts
  have hpb : IsPullback j f fW.hom (e.hom ≫ Uw.ι) :=
    (isPullback_of_isPushout_of_isEtale_of_isSeparated B S hS _ hV' _ hte hts hP).of_iso t.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [← ht]) (by simp) (by simp) (by simp)
  let T : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ≅ ⟨(Subfunctor.range j).toFunctor, hV'.1⟩ :=
    ObjectProperty.isoMk _ t
  have hP' : IsPushout (ObjectProperty.homMk j : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ⟶ N)
      (ObjectProperty.homMk f : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ⟶ U) fW
      (ObjectProperty.homMk (e.hom ≫ Uw.ι) : U ⟶ W) :=
    hP.of_iso T.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by ext1; simp [T, ← ht]) (by ext1; simp [T]) (by simp) (by simp)
  have hc : (ObjectProperty.homMk j : (⟨U₁, hU₁⟩ : AlgebraicSpaces B S hS) ⟶ N) ≫
      (ObjectProperty.homMk qN : N ⟶ Y) = ObjectProperty.homMk f ≫ ObjectProperty.homMk qU :=
    ObjectProperty.hom_ext _ hcomm.symm
  let gW : W ⟶ Y := hP'.desc _ _ hc
  have hgN : fW.hom ≫ gW.hom = qN := congrArg InducedCategory.Hom.hom (hP'.inl_desc _ _ hc)
  have hgU : e.hom ≫ Uw.ι ≫ gW.hom = qU := by
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc] using congrArg InducedCategory.Hom.hom (hP'.inr_desc _ _ hc)
  exact ⟨W, Uw, e, fW, gW.hom, hsq, hpb, hP', hgU, hgN,
    isSeparated_of_isPullback_of_isClosedMap_offDiagonal Y.2 W.2 N.2 hU₁ U.2 hsq hpb hf gW.hom
      hgU hgN hqU hqN hcomm hUV hO⟩

/-! ### The two conditions on an open subspace of points -/

section Bridge

variable {X Y V U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Nset : Set (points B S hS X)}

/-- A morphism to the open subspace on a set `N` of points sends points into `N`. -/
private theorem pointsMap_comp_ι_openSubspaceOfPoints_mem {P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (g : P ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor) (z : points B S hS P) :
    pointsMap B S hS P (g ≫ (openSubspaceOfPoints B S hS X Nset).ι) z ∈ Nset := by
  rw [pointsMap_comp_apply]
  exact (range_pointsMap_ι_openSubspaceOfPoints B S hS Nset).subset ⟨_, rfl⟩

/-- Let `i ∘ k = Γ ∘ j` with `Γ` closed, `j` inducing and `i` an embedding, such that every `v` with
`Γ v` in the image of `i` lies in the image of `j`.  Then `k` is closed. -/
private theorem isClosedMap_of_comp_eq {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ] {Γ : β → δ} {j : α → β} {k : α → γ} {i : γ → δ}
    (hΓ : IsClosedMap Γ) (hj : IsInducing j) (hi : IsEmbedding i) (h : ∀ x, i (k x) = Γ (j x))
    (hr : ∀ v z, Γ v = i z → v ∈ Set.range j) : IsClosedMap k := by
  intro C hC
  rw [hi.isInducing.isClosed_iff]
  refine ⟨Γ '' closure (j '' C), hΓ _ isClosed_closure, Set.ext fun z ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, hvz⟩
    obtain ⟨x, rfl⟩ := hr v z hvz
    refine ⟨x, ?_, hi.injective ((h x).trans hvz)⟩
    rwa [← hC.closure_eq, hj.closure_eq_preimage_closure_image]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨j x, subset_closure ⟨x, hx, rfl⟩, (h x).symm⟩

/-- Let `ι` be an open embedding and `s` an open set.  The complement of the closure of `ι '' sᶜ`
meets the image of `ι` in `ι '' s`. -/
private theorem compl_closure_image_compl_inter_range {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {ι : α → β} (hι : IsOpenEmbedding ι) {s : Set α} (hs : IsOpen s) :
    (closure (ι '' sᶜ))ᶜ ∩ Set.range ι = ι '' s := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨hx, v, rfl⟩
    by_contra hv
    exact hx (subset_closure ⟨v, fun hvs ↦ hv ⟨v, hvs, rfl⟩, rfl⟩)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨fun hy ↦ ?_, v, rfl⟩
    obtain ⟨w, hw, hwv⟩ := (hι.closure_image_inter_range hs.isClosed_compl).subset ⟨hy, v, rfl⟩
    exact hw (hι.injective hwv ▸ hv)

/-- An open immersion into `X` whose points lie in `N` factors through an open immersion into the
open subspace on `N`. -/
private theorem exists_openImmersion_lift_openSubspaceOfPoints {e : U₁ ⟶ X}
    (he : IsOpenImmersion B S hS e) (hN : Set.range (pointsMap B S hS U₁ e) ⊆ Nset) :
    ∃ jN : U₁ ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor,
      jN ≫ (openSubspaceOfPoints B S hS X Nset).ι = e ∧ IsOpenImmersion B S hS jN := by
  have hle : Subfunctor.range e ≤ openSubspaceOfPoints B S hS X Nset :=
    (range_le_openSubspaceOfPoints_range_pointsMap e).trans (openSubspaceOfPoints_mono B S hS hN)
  refine ⟨Subfunctor.lift e hle, Subfunctor.lift_ι _ _, ?_⟩
  exact isOpenImmersion_of_comp_mono B S hS _ (openSubspaceOfPoints B S hS X Nset).ι
    (by rwa [Subfunctor.lift_ι])

/-- Let `ψ : V ⟶ U` be proper, `ι : V ⟶ X` an open immersion over `Y` with `X` separated over `Y`,
and `j : U₁ ⟶ V` an open immersion.  Let `N` be the open subspace on a set of points of `X` which
meets `V` only in `U₁`.  Then `U₁ ⟶ U ×_Y N` is a closed morphism. -/
theorem isClosedMorphism_pullbackLift_openSubspaceOfPoints (hV : IsAlgebraicSpace B S hS V)
    (hU : IsAlgebraicSpace B S hS U) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) {ψ : V ⟶ U} {ι : V ⟶ X} {q : U ⟶ Y} {π : X ⟶ Y}
    (hψ : IsProper B S hS ψ) (hπ : IsSeparated B S hS π) (hι : IsOpenImmersion B S hS ι)
    (h : ψ ≫ q = ι ≫ π) {j : U₁ ⟶ V} (hj : IsOpenImmersion B S hS j) (hNo : IsOpen Nset)
    (hN : Nset ∩ Set.range (pointsMap B S hS V ι) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι)))
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X Nset).ι = j ≫ ι)
    (hcomm : (j ≫ ψ) ≫ q = jN ≫ (openSubspaceOfPoints B S hS X Nset).ι ≫ π) :
    IsClosedMorphism B S hS (pullback.lift (j ≫ ψ) jN hcomm :
      U₁ ⟶ pullback q ((openSubspaceOfPoints B S hS X Nset).ι ≫ π)) := by
  have : Mono ι := mono_of_presheaf_isOpenImmersion hι
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  have hΓ := isProper_pullbackLift_of_isProper B S hS hV hU hX hY hψ hπ h
  have hΓcl : IsClosedMap (pointsMap B S hS V (pullback.lift ψ ι h)) :=
    isClosedMap_pointsMap_of_pullback_fst_id B S hS _
      (hΓ.2.2 _ (isAlgebraicSpace_pullback B S hS q π hU hX hY) (𝟙 _))
  let ιN := pullback.map q ((openSubspaceOfPoints B S hS X Nset).ι ≫ π) q π (𝟙 U)
    (openSubspaceOfPoints B S hS X Nset).ι (𝟙 Y) (by simp) (by simp)
  have hιN : IsOpenImmersion B S hS ιN := isOpenImmersion_snd_of_isPullback
    (isPullback_pullbackMap_snd (openSubspaceOfPoints B S hS X Nset).ι π q).flip
    (isOpenSubspace_openSubspaceOfPoints B S hS hX Nset hNo).2
  have hfac : pullback.lift (j ≫ ψ) jN hcomm ≫ ιN = j ≫ pullback.lift ψ ι h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.lift_fst,
        pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, hjN,
        Category.assoc, pullback.lift_snd]
  refine isClosedMap_of_comp_eq hΓcl (isOpenEmbedding_pointsMap B S hS _ hj).isInducing
    (isOpenEmbedding_pointsMap B S hS _ hιN).isEmbedding
    (fun x ↦ by rw [← pointsMap_comp_apply, hfac, pointsMap_comp_apply]) fun v z hvz ↦ ?_
  have hsnd : pointsMap B S hS _ (pullback.snd q π) (pointsMap B S hS _ ιN z) ∈ Nset := by
    rw [← pointsMap_comp_apply, pullback.lift_snd]
    exact pointsMap_comp_ι_openSubspaceOfPoints_mem _ z
  rw [← hvz, ← pointsMap_comp_apply, pullback.lift_snd] at hsnd
  obtain ⟨x, hx⟩ := hN ⟨hsnd, v, rfl⟩
  exact ⟨x, pointsMap_injective_of_mono B S hS ι (by rw [← pointsMap_comp_apply, hx])⟩

/-- Let `N` be the open subspace on an open set of points of `X`, and `j_N : U₁ ⟶ N` a factorization
of `e : U₁ ⟶ X`.  If the image of a set `K` of points of `U₁ ×_U U₁` in `X ×_Y X` is closed among
the points with both coordinates in `N`, then its image in `N ×_Y N` is closed. -/
theorem isClosed_image_pullbackMap_openSubspaceOfPoints (hX : IsAlgebraicSpace B S hS X)
    (hNo : IsOpen Nset) {π : X ⟶ Y} {f : U₁ ⟶ U} {e : U₁ ⟶ X} {q : U ⟶ Y}
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X Nset).ι = e)
    (hcomm : f ≫ q = jN ≫ (openSubspaceOfPoints B S hS X Nset).ι ≫ π)
    {K : Set (points B S hS (pullback f f))}
    (hK : ∀ ρ : pullback f f ⟶ pullback π π, ρ ≫ pullback.fst π π = pullback.fst f f ≫ e →
      ρ ≫ pullback.snd π π = pullback.snd f f ≫ e →
      closure (pointsMap B S hS _ ρ '' K) ∩
          (pointsMap B S hS _ (pullback.fst π π) ⁻¹' Nset ∩
            pointsMap B S hS _ (pullback.snd π π) ⁻¹' Nset) ⊆
        pointsMap B S hS _ ρ '' K) :
    IsClosed (pointsMap B S hS _ (pullback.map f f ((openSubspaceOfPoints B S hS X Nset).ι ≫ π)
      ((openSubspaceOfPoints B S hS X Nset).ι ≫ π) jN jN q hcomm hcomm) '' K) := by
  let ιNN := pullback.map ((openSubspaceOfPoints B S hS X Nset).ι ≫ π)
    ((openSubspaceOfPoints B S hS X Nset).ι ≫ π) π π (openSubspaceOfPoints B S hS X Nset).ι
    (openSubspaceOfPoints B S hS X Nset).ι (𝟙 Y) (by simp) (by simp)
  have hιNN : IsOpenImmersion B S hS ιNN :=
    isOpenImmersion_pullbackMap_of_isOpenImmersion _ π
      (isOpenSubspace_openSubspaceOfPoints B S hS hX Nset hNo).2
  have hemb := isOpenEmbedding_pointsMap B S hS _ hιNN
  let m := pullback.map f f ((openSubspaceOfPoints B S hS X Nset).ι ≫ π)
      ((openSubspaceOfPoints B S hS X Nset).ι ≫ π) jN jN q hcomm hcomm
  have h₁ : (m ≫ ιNN) ≫ pullback.fst π π = pullback.fst f f ≫ e := by simp [m, ιNN, ← hjN]
  have h₂ : (m ≫ ιNN) ≫ pullback.snd π π = pullback.snd f f ≫ e := by simp [m, ιNN, ← hjN]
  rw [hemb.isInducing.isClosed_iff]
  refine ⟨closure (pointsMap B S hS _ (m ≫ ιNN) '' K), isClosed_closure, ?_⟩
  ext z
  constructor
  · intro hz
    have hmem := hK (m ≫ ιNN) h₁ h₂ ⟨hz, ?_, ?_⟩
    · obtain ⟨k, hk, hkz⟩ := hmem
      exact ⟨k, hk, hemb.injective (by rw [← pointsMap_comp_apply, hkz])⟩
    · rw [Set.mem_preimage, ← pointsMap_comp_apply, pullback.lift_fst]
      exact pointsMap_comp_ι_openSubspaceOfPoints_mem _ z
    · rw [Set.mem_preimage, ← pointsMap_comp_apply, pullback.lift_snd]
      exact pointsMap_comp_ι_openSubspaceOfPoints_mem _ z
  · rintro ⟨k, hk, rfl⟩
    exact subset_closure ⟨k, hk, by rw [pointsMap_comp_apply]⟩

end Bridge

/-! ### The space `W₁` -/

section Gluing

variable {X Y : AlgebraicSpaces B S hS} {π : X ⟶ Y} {V U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {ι : V ⟶ X.1} {ψ : V ⟶ U} {q : U ⟶ Y.1} {j : U₁ ⟶ V}

/-- Let `X` be proper over a Noetherian `Y`, `ι : V ⟶ X` an open immersion, `ψ : V ⟶ U` proper over
`Y` with `U` separated over `Y`, and `j : U₁ ⟶ V` an open immersion such that `f = j ≫ ψ` is
separated, étale, and an isomorphism over the reduced closed subspace on a closed `Z ⊆ |U|`.  Then
there are a proper `b : X' ⟶ X` with a lift of `ι`, an open subspace `N` of `X'` which contains `U₁`
and the closure of `f⁻¹ Z` and meets `V` only in `U₁`, and a pushout `W = U ⊔_{U₁} N` which is
separated over `Y`. -/
theorem exists_isSeparated_pushout_offDiagonal_chart
    (hπ : IsProper B S hS π.hom) (hYN : IsNoetherian B S hS Y.1)
    (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hψ : IsProper B S hS ψ) (hq : IsSeparated B S hS q)
    (hι : IsOpenImmersion B S hS ι) (hj : IsOpenImmersion B S hS j) (h : ψ ≫ q = ι ≫ π.hom)
    (hf : IsEtale B S hS (j ≫ ψ)) (hfsep : IsSeparated B S hS (j ≫ ψ))
    (Zs : Set (points B S hS U)) (hZs : IsClosed Zs)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage (j ≫ ψ))) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (ι' : V ⟶ X'.1)
      (Nset : Set (points B S hS X'.1)) (_ : IsOpen Nset)
      (jN : U₁ ⟶ (openSubspaceOfPoints B S hS X'.1 Nset).toFunctor)
      (W : AlgebraicSpaces B S hS) (Uw : Subfunctor W.obj) (e : U ≅ Uw.toFunctor)
      (fW : (openSubspaceOfPoints B S hS X'.1 Nset).toFunctor ⟶ W.obj) (g : W.obj ⟶ Y.obj),
      IsProper B S hS b.hom ∧ ι' ≫ b.hom = ι ∧ IsOpenImmersion B S hS ι' ∧
      pointsMap B S hS _ b.hom ⁻¹' Set.range (pointsMap B S hS V ι) =
        Set.range (pointsMap B S hS V ι') ∧
      jN ≫ (openSubspaceOfPoints B S hS X'.1 Nset).ι = j ≫ ι' ∧
      Nset ∩ Set.range (pointsMap B S hS V ι') ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι')) ∧
      closure (pointsMap B S hS U₁ (j ≫ ι') '' (pointsMap B S hS U₁ (j ≫ ψ) ⁻¹' Zs)) ⊆ Nset ∧
      IsElementaryDistinguishedSquare B S hS W.property Uw fW ∧
      IsPullback jN (j ≫ ψ) fW (e.hom ≫ Uw.ι) ∧
      e.hom ≫ Uw.ι ≫ g = q ∧
      fW ≫ g = (openSubspaceOfPoints B S hS X'.1 Nset).ι ≫ (b ≫ π).hom ∧
      IsSeparated B S hS g := by
  obtain ⟨X', b, ι', Nset, hb, hι', hι'o, hpre, hNo, hN₁, hN₂, hN₃, hN₄⟩ :=
    exists_isProper_offDiagonal_chart hπ hYN hV hU hU₁ hψ hι hj h hf Zs hZs hiso
  have hπ' : IsProper B S hS (b ≫ π).hom := isProper_comp B S hS X'.2 X.2 Y.2 _ _ hb hπ
  have hNs := isOpenSubspace_openSubspaceOfPoints B S hS X'.2 Nset hNo
  obtain ⟨jN, hjN, hjNo⟩ := exists_openImmersion_lift_openSubspaceOfPoints
    (isOpenImmersion_comp B S hS _ _ hj hι'o) hN₁
  have h' : ψ ≫ q = ι' ≫ (b ≫ π).hom := by
    rw [h, ← hι', ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  have hcomm : (j ≫ ψ) ≫ q = jN ≫ (openSubspaceOfPoints B S hS X'.1 Nset).ι ≫ (b ≫ π).hom := by
    rw [reassoc_of% hjN, Category.assoc, h']
  obtain ⟨W, Uw, e, fW, g, hsq, hpb, -, hgU, hgN, hg⟩ :=
    exists_isSeparated_isPushout_of_isClosedMap_offDiagonal (Y := Y) (U := ⟨U, hU⟩)
      (N := ⟨_, hNs.1⟩) hU₁ hjNo hf hfsep hq
      (isSeparated_comp B S hS _ _ (isSeparated_of_mono B S hS _ inferInstance) hπ'.1) hcomm
      (isClosedMorphism_pullbackLift_openSubspaceOfPoints hV hU X'.2 Y.2 hψ hπ'.1 hι'o h' hj hNo
        hN₂ hjN hcomm)
      (fun K hK hKΔ ↦ isClosed_image_pullbackMap_openSubspaceOfPoints X'.2 hNo hjN hcomm
        (hN₄ (b ≫ π) rfl · · · K hK hKΔ))
  exact ⟨X', b, ι', Nset, hNo, jN, W, Uw, e, fW.hom, g, hb, hι', hι'o, hpre, hjN, hN₂, hN₃, hsq,
    hpb, hgU, hgN, hg⟩

/-- Let `X` be separated over `Y`, `ι : V ⟶ X` an open immersion, `ψ : V ⟶ U` proper over `Y` with
`U` separated over `Y`, and `j : U₁ ⟶ V` an open immersion such that `j ≫ ψ` is one.  Let `N` be the
open subspace of `X` off the closure of `V ∖ U₁`.  Then there is a pushout `W = U ⊔_{U₁} N` which is
separated over `Y`. -/
theorem exists_isSeparated_pushout_of_isOpenImmersion (hπ : IsSeparated B S hS π.hom)
    (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hψ : IsProper B S hS ψ) (hq : IsSeparated B S hS q)
    (hι : IsOpenImmersion B S hS ι) (hj : IsOpenImmersion B S hS j) (h : ψ ≫ q = ι ≫ π.hom)
    (hf : IsOpenImmersion B S hS (j ≫ ψ)) :
    ∃ (jN : U₁ ⟶ (openSubspaceOfPoints B S hS X.1
        (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ))ᶜ).toFunctor)
      (W : AlgebraicSpaces B S hS) (Uw : Subfunctor W.obj) (e : U ≅ Uw.toFunctor)
      (fW : (openSubspaceOfPoints B S hS X.1
        (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ))ᶜ).toFunctor ⟶
          W.obj) (g : W.obj ⟶ Y.obj),
      jN ≫ (openSubspaceOfPoints B S hS X.1
        (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ))ᶜ).ι = j ≫ ι ∧
      IsElementaryDistinguishedSquare B S hS W.property Uw fW ∧
      IsPullback jN (j ≫ ψ) fW (e.hom ≫ Uw.ι) ∧
      e.hom ≫ Uw.ι ≫ g = q ∧
      fW ≫ g = (openSubspaceOfPoints B S hS X.1
        (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ))ᶜ).ι ≫ π.hom ∧
      IsSeparated B S hS g := by
  have : Mono ι := mono_of_presheaf_isOpenImmersion hι
  have : Mono (j ≫ ψ) := mono_of_presheaf_isOpenImmersion hf
  set Nset := (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ))ᶜ
  have hNo : IsOpen Nset := isClosed_closure.isOpen_compl
  have hNs := isOpenSubspace_openSubspaceOfPoints B S hS X.2 Nset hNo
  have hN : Nset ∩ Set.range (pointsMap B S hS V ι) = Set.range (pointsMap B S hS U₁ (j ≫ ι)) := by
    rw [pointsMap_comp, Set.range_comp]
    exact compl_closure_image_compl_inter_range (isOpenEmbedding_pointsMap B S hS _ hι)
      (isOpenEmbedding_pointsMap B S hS _ hj).isOpen_range
  obtain ⟨jN, hjN, hjNo⟩ := exists_openImmersion_lift_openSubspaceOfPoints
    (isOpenImmersion_comp B S hS _ _ hj hι) (hN.ge.trans Set.inter_subset_left)
  have hcomm : (j ≫ ψ) ≫ q = jN ≫ (openSubspaceOfPoints B S hS X.1 Nset).ι ≫ π.hom := by
    rw [reassoc_of% hjN, Category.assoc, h]
  have : IsIso (pullback.diagonal (j ≫ ψ)) := (pullback.isIso_diagonal_iff _).2 inferInstance
  obtain ⟨W, Uw, e, fW, g, hsq, hpb, -, hgU, hgN, hg⟩ :=
    exists_isSeparated_isPushout_of_isClosedMap_offDiagonal (Y := Y) (U := ⟨U, hU⟩)
      (N := ⟨_, hNs.1⟩) hU₁ hjNo (isEtale_of_isOpenImmersion B S hS hf)
      (isSeparated_of_mono B S hS _ inferInstance) hq
      (isSeparated_comp B S hS _ _ (isSeparated_of_mono B S hS _ inferInstance) hπ) hcomm
      (isClosedMorphism_pullbackLift_openSubspaceOfPoints hV hU X.2 Y.2 hψ hπ hι h hj hNo
        hN.subset hjN hcomm)
      (fun K _ hKΔ ↦ by
        rw [show K = ∅ from Set.eq_empty_of_forall_notMem fun k hk ↦ Set.disjoint_left.1 hKΔ hk
          ((pointsMap_surjective_of_isIso B S hS _) k), Set.image_empty]
        exact isClosed_empty)
  exact ⟨jN, W, Uw, e, fW.hom, g, hjN, hsq, hpb, hgU, hgN, hg⟩

end Gluing

end AlgebraicGeometry.Space
