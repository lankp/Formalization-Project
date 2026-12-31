/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/EtaleLocalizationQuasiFinite/Decomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.CompositeFibre
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.FiniteNeighborhood
public import SchemeTheory.MorphismsOfSchemes.FiniteCoproduct

/-!
# Splitting off the quasi-finite part by an elementary étale base change

Let `f : X ⟶ S` be separated and locally of finite type. Finitely many isolated points of one fibre
of `f` lie, after an elementary étale base change of `S`, in disjoint open and closed subschemes
finite over the base. If the fibre has only finitely many isolated points, the base change is the
disjoint union of a scheme finite over the base that contains all of them and a scheme whose fibre
over the distinguished point has no isolated points; the latter fibre is empty if the original fibre
is finite.

## Main results

* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_decomposition`
* `AlgebraicGeometry.exists_elementaryEtaleNeighborhood_isCompl`

## References

* [Stacks Project, Lemma 37.41.4 (Tag 02LN)](https://stacks.math.columbia.edu/tag/02LN)
* [Stacks Project, Lemma 37.41.6 (Tag 02LP)](https://stacks.math.columbia.edu/tag/02LP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-! ### Disjoint closed open subschemes -/

/-- Finitely many closed open sets shrink to pairwise disjoint closed open sets, the `i`-th keeping
every point of the `i`-th set lying in none of the others. -/
theorem _root_.TopologicalSpace.Opens.exists_pairwise_disjoint_isClosed_le
    {α ι : Type*} [TopologicalSpace α] [Finite ι] (V : ι → TopologicalSpace.Opens α)
    (hV : ∀ i, IsClosed (V i : Set α)) :
    ∃ Q : ι → TopologicalSpace.Opens α, (∀ i, IsClosed (Q i : Set α)) ∧ (∀ i, Q i ≤ V i) ∧
      Pairwise (fun i k ↦ Disjoint (Q i : Set α) (Q k)) ∧
      ∀ i, ∀ y ∈ V i, (∀ k ≠ i, y ∉ V k) → y ∈ Q i := by
  have hU (i : ι) : IsClosed (⋃ k : {k // k ≠ i}, (V k : Set α)) :=
    isClosed_iUnion_of_finite fun k ↦ hV k
  refine ⟨fun i ↦ ⟨V i \ ⋃ k : {k // k ≠ i}, (V k : Set α), (V i).2.sdiff (hU i)⟩,
    fun i ↦ (hV i).sdiff (isOpen_iUnion fun k ↦ (V k).2), fun i ↦ Set.sdiff_subset,
    fun i k hik ↦ Set.disjoint_left.2 fun y hi hk ↦
      hi.2 (Set.mem_iUnion.2 ⟨⟨k, hik.symm⟩, hk.1⟩), fun i y hy h ↦ ⟨hy, fun hm ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hm
  exact h k k.2 hk

/-- Pairwise disjoint sets and the complement of their union are pairwise disjoint. -/
theorem _root_.Set.pairwise_disjoint_of_none_eq_compl_iUnion {α ι : Type*} {T : Option ι → Set α}
    (hT : T none = (⋃ i, T (some i))ᶜ) (h : Pairwise fun i k ↦ Disjoint (T (some i)) (T (some k))) :
    Pairwise fun a b ↦ Disjoint (T a) (T b) := by
  have h₀ (i : ι) : Disjoint (T none) (T (some i)) :=
    hT ▸ disjoint_compl_left.mono_right (Set.subset_iUnion (fun i ↦ T (some i)) i)
  rintro (_ | i) (_ | k) hik
  · exact absurd rfl hik
  · exact h₀ k
  · exact (h₀ i).symm
  · exact h fun e ↦ hik (congrArg some e)

/-- A family of sets and the complement of its union cover. -/
theorem _root_.Set.iUnion_eq_univ_of_none_eq_compl_iUnion {α ι : Type*} {T : Option ι → Set α}
    (hT : T none = (⋃ i, T (some i))ᶜ) : ⋃ a, T a = Set.univ := by
  rw [Set.iUnion_option, hT, Set.compl_union_self]

/-- Pairwise disjoint opens which cover a scheme decompose it as the coproduct of the corresponding
open subschemes. -/
private theorem isIso_sigmaDesc_ι {Y : Scheme.{u}} {ι : Type} (T : ι → Y.Opens)
    (hcover : ⋃ a, (T a : Set Y) = Set.univ)
    (hdisj : Pairwise fun a b ↦ Disjoint (T a : Set Y) (T b)) :
    IsIso (Sigma.desc fun a ↦ (T a).ι) := by
  refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc (Cofan.mk Y fun a ↦ (T a).ι)).1
    (nonempty_isColimit_cofanMk_of _ ?_ fun a b hab ↦ ?_)
  · simp only [Scheme.Opens.opensRange_ι]
    exact TopologicalSpace.Opens.ext (by simpa using hcover)
  · simpa only [Function.onFun, Scheme.Opens.opensRange_ι, ← TopologicalSpace.Opens.coe_disjoint]
      using hdisj hab

/-- If the restrictions of `g` to finitely many pairwise disjoint opens are finite, so is its
restriction to their union. -/
private theorem isFinite_iSup_ι_comp {Y Z : Scheme.{u}} {ι : Type} [Finite ι] (T : ι → Y.Opens)
    (hdisj : Pairwise fun a b ↦ Disjoint (T a : Set Y) (T b)) (g : Y ⟶ Z)
    [∀ i, IsFinite ((T i).ι ≫ g)] : IsFinite ((⨆ i, T i).ι ≫ g) := by
  let φ := Sigma.desc fun i ↦ Y.homOfLE (le_iSup T i)
  have : IsIso φ := by
    refine (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
      (Cofan.mk _ fun i ↦ Y.homOfLE (le_iSup T i))).1
      (nonempty_isColimit_cofanMk_of _ ?_ fun a b hab ↦ ?_)
    · simp only [Scheme.opensRange_homOfLE]
      rw [← Scheme.Hom.preimage_iSup, Scheme.Opens.ι_preimage_self]
    · simp only [Function.onFun, Scheme.opensRange_homOfLE, ← TopologicalSpace.Opens.coe_disjoint]
      exact (hdisj hab).preimage _
  have h : φ ≫ (⨆ i, T i).ι ≫ g = Sigma.desc fun i ↦ (T i).ι ≫ g :=
    Sigma.hom_ext _ _ fun i ↦ by simp [φ]
  rw [← IsIso.inv_hom_id_assoc φ ((⨆ i, T i).ι ≫ g), h]
  infer_instance

/-- If the restriction of `g` to an open `V` is finite, so is its restriction to a closed open
contained in `V`. -/
theorem isFinite_ι_comp_of_le_of_isClosed {Y Z : Scheme.{u}} {Q V : Y.Opens}
    (hle : Q ≤ V) (hQ : IsClosed (Q : Set Y)) (g : Y ⟶ Z) [IsFinite (V.ι ≫ g)] :
    IsFinite (Q.ι ≫ g) := by
  have : IsClosedImmersion (Y.homOfLE hle) := .of_isPreimmersion _ (by
    rw [← Scheme.Hom.coe_opensRange, Scheme.opensRange_homOfLE]
    exact hQ.preimage V.ι.continuous)
  rw [← Y.homOfLE_ι hle, Category.assoc]
  infer_instance

/-- An open containing the only point over `z` of a larger open has it as its only point over
`z`. -/
theorem fiber_ι_comp_eq_singleton_of_le {Y Z : Scheme.{u}} {Q V : Y.Opens}
    (hle : Q ≤ V) (g : Y ⟶ Z) (z : Z) {v : V} (hv : {y : V | (V.ι ≫ g) y = z} = {v})
    (hvQ : (v : Y) ∈ Q) : {y : Q | (Q.ι ≫ g) y = z} = {⟨v, hvQ⟩} :=
  Set.ext fun y ↦ (Set.ext_iff.1 hv ⟨y.1, hle y.2⟩).trans
    (Subtype.ext_iff.trans (Subtype.ext_iff (a1 := y) (a2 := ⟨v, hvQ⟩)).symm)

/-- An open of `Y` over which `g` is separated is closed if it is finite over the target. -/
theorem isClosed_of_isFinite_ι_comp {Y Z : Scheme.{u}} (V : Y.Opens) (g : Y ⟶ Z) [IsSeparated g]
    [IsFinite (V.ι ≫ g)] : IsClosed (V : Set Y) := by
  have := IsFinite.of_comp V.ι g
  simpa only [Scheme.Opens.range_ι] using V.ι.isClosedMap.isClosed_range

/-! ### Separating finitely many isolated fibre points -/

/-- Finitely many distinct isolated points of a fibre of a separated morphism locally of finite type
lie, after an elementary étale base change, in disjoint closed opens `T (some i)` finite over the
base, with one point over the distinguished point. The complement `T none` of their union has no
point over the distinguished point and one of the given points. -/
private theorem exists_elementaryEtaleNeighborhood_opens_decomposition
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] (s : S) (n : ℕ) (x : Fin n → X)
    (hx : ∀ i, f (x i) = s) (hx_injective : Function.Injective x)
    (hx_isolated : ∀ i, IsIsolatedPoint (f.asFiber (x i))) :
    ∃ (U : EtaleNeighborhood S s) (_ : U.IsElementary)
      (T : Option (Fin n) → (pullback f U.toBase).Opens) (v : ∀ i, T (some i)),
      (T none : Set ↑(pullback f U.toBase)) =
        (⋃ i, (T (some i) : Set ↑(pullback f U.toBase)))ᶜ ∧
      (∀ i, IsClosed (T (some i) : Set ↑(pullback f U.toBase))) ∧
      Pairwise (fun i k ↦ Disjoint (T (some i) : Set ↑(pullback f U.toBase)) (T (some k))) ∧
      (∀ i, IsFinite ((T (some i)).ι ≫ pullback.snd f U.toBase)) ∧
      (∀ i, ((T (some i)).ι ≫ pullback.fst f U.toBase) (v i) = x i) ∧
      (∀ i, {y | ((T (some i)).ι ≫ pullback.snd f U.toBase) y = U.point} = {v i}) ∧
      (∀ i, IsIso (((T (some i)).ι ≫ pullback.fst f U.toBase).residueFieldMap (v i))) ∧
      ∀ y ∈ T none, pullback.snd f U.toBase y = U.point →
        ∀ i, pullback.fst f U.toBase y ≠ x i := by
  obtain ⟨U, hU, V, v, hfinite, hfiber, hpoint, hres⟩ :=
    exists_elementaryEtaleNeighborhood_finite_opens_of_isolated_fiber_points f s n x hx hx_isolated
  obtain ⟨(Q : Fin n → (pullback f U.toBase).Opens), hQclosed, hQV, hQdisj, hQmem⟩ :=
    TopologicalSpace.Opens.exists_pairwise_disjoint_isClosed_le V
      fun i ↦ isClosed_of_isFinite_ι_comp (V i) (pullback.snd f U.toBase)
  have hv (i) : pullback.snd f U.toBase (v i).1 = U.point := (Set.ext_iff.1 (hfiber i) (v i)).2 rfl
  have hvQ (i) : (v i).1 ∈ Q i := hQmem i _ (v i).2 fun k hk hmk ↦ hk <| hx_injective <| by
    have hz : (⟨(v i).1, hmk⟩ : V k) = v k := (Set.ext_iff.1 (hfiber k) _).1 (hv i)
    exact (hpoint k).symm.trans <| (congrArg _ hz.symm).trans (hpoint i)
  let T (a : Option (Fin n)) : (pullback f U.toBase).Opens :=
    a.elim ⟨(⋃ i, (Q i : Set _))ᶜ, (isClosed_iUnion_of_finite hQclosed).isOpen_compl⟩ Q
  refine ⟨U, hU, T, fun i ↦ ⟨(v i).1, hvQ i⟩, rfl, hQclosed, hQdisj,
    fun i ↦ isFinite_ι_comp_of_le_of_isClosed (hQV i) (hQclosed i) _, hpoint,
    fun i ↦ fiber_ι_comp_eq_singleton_of_le (hQV i) _ U.point (hfiber i) (hvQ i), fun i ↦ ?_,
    fun y hyT hy i hyx ↦ hyT (Set.mem_iUnion.2 ⟨i, ?_⟩)⟩
  · have hcomp : (Q i).ι ≫ pullback.fst f U.toBase =
        (pullback f U.toBase).homOfLE (hQV i) ≫ (V i).ι ≫ pullback.fst f U.toBase := by
      rw [Scheme.homOfLE_ι_assoc]
    let w : (Q i).toScheme := ⟨(v i).1, hvQ i⟩
    change IsIso (((Q i).ι ≫ pullback.fst f U.toBase).residueFieldMap w)
    rw [hcomp]
    have hw : (pullback f U.toBase).homOfLE (hQV i) w = v i :=
      Subtype.ext ((pullback f U.toBase).homOfLE_apply (hQV i) w)
    exact isIso_residueFieldMap_comp _ _ w inferInstance (hw ▸ hres i)
  · have : IsIso (U.toBase.residueFieldMap U.point) := U.isElementary_iff.1 hU
    rw [injOn_pullback_fst_preimage_snd f U.toBase U.point hy (hv i) (hyx.trans (hpoint i).symm)]
    exact hvQ i

/-- Finitely many distinct isolated points of a fibre of a separated morphism locally of finite type
split into separate finite open-and-closed pieces after an elementary étale base change. -/
@[stacks 02LN, ega "IV 18.12.1" "separated case", ega "IV 18.12.3" "more general"]
theorem exists_elementaryEtaleNeighborhood_decomposition
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f]
    (s : S) (n : ℕ) (x : Fin n → X) (hx : ∀ i, f (x i) = s)
    (hx_injective : Function.Injective x)
    (hx_isolated : ∀ i, IsOpen {f.asFiber (x i)}) :
    ∃ (U : EtaleNeighborhood S s) (_ : U.IsElementary)
      (P : Option (Fin n) → Scheme.{u})
      (j : ∀ a, P a ⟶ pullback f U.toBase)
      (_ : ∀ a, IsOpenImmersion (j a))
      (_ : ∀ a, IsClosedImmersion (j a))
      (_ : IsIso (Sigma.desc j))
      (v : ∀ i, P (some i))
      (_ : ∀ i, IsFinite (j (some i) ≫ pullback.snd f U.toBase)),
      (∀ i, (j (some i) ≫ pullback.fst f U.toBase) (v i) = x i) ∧
      (∀ i, {y : P (some i) |
          (j (some i) ≫ pullback.snd f U.toBase) y = U.point} = {v i}) ∧
      (∀ i, IsIso ((j (some i) ≫ pullback.fst f U.toBase).residueFieldMap (v i))) ∧
      (∀ y : P none,
        (j none ≫ pullback.snd f U.toBase) y = U.point →
          ∀ i, (j none ≫ pullback.fst f U.toBase) y ≠ x i) := by
  obtain ⟨U, hU, T, v, hT, hclosed, hdisj, hfinite, hpoint, hfiber, hres, hnone⟩ :=
    exists_elementaryEtaleNeighborhood_opens_decomposition f s n x hx hx_injective hx_isolated
  refine ⟨U, hU, fun a ↦ T a, fun a ↦ (T a).ι, fun _ ↦ inferInstance, fun a ↦ ?_,
    isIso_sigmaDesc_ι T (Set.iUnion_eq_univ_of_none_eq_compl_iUnion hT)
      (Set.pairwise_disjoint_of_none_eq_compl_iUnion
        (T := fun a ↦ (T a : Set ↑(pullback f U.toBase))) hT hdisj),
    v, hfinite, hpoint, hfiber, hres, fun y ↦ hnone y.1 y.2⟩
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [Scheme.Opens.range_ι]
  rcases a with _ | i
  · exact hT ▸ (isOpen_iUnion fun i ↦ (T (some i)).2).isClosed_compl
  · exact hclosed i

/-! ### Splitting off the quasi-finite part -/

/-- Over an elementary étale neighbourhood, the fibre over the distinguished point of an open
subscheme of the base change embeds openly into the original fibre, over the source. -/
private theorem exists_isOpenImmersion_fiber_ι_comp_snd (f : X ⟶ S) (s : S)
    (U : EtaleNeighborhood S s) (hU : U.IsElementary) (W : (pullback f U.toBase).Opens) :
    ∃ J : (W.ι ≫ pullback.snd f U.toBase).fiber U.point ⟶ f.fiber s, IsOpenImmersion J ∧
      ∀ z, f.fiberι s (J z) = pullback.fst f U.toBase
        (W.ι ((W.ι ≫ pullback.snd f U.toBase).fiberι U.point z)) := by
  let m := fiberMapOfSourceHom W.ι (pullback.snd f U.toBase) U.point
  have : IsOpenImmersion m :=
    MorphismProperty.of_isPullback
      (fiberMapOfSourceHom_isPullback W.ι (pullback.snd f U.toBase) U.point).flip inferInstance
  refine ⟨m ≫ (ConnectedComponentSection.elementaryFiberIso f U).hom, inferInstance, fun z ↦ ?_⟩
  have hproj : (m ≫ (ConnectedComponentSection.elementaryFiberIso f U).hom) ≫ f.fiberι s =
      (W.ι ≫ pullback.snd f U.toBase).fiberι U.point ≫ W.ι ≫ pullback.fst f U.toBase := by
    rw [Category.assoc, ConnectedComponentSection.elementaryFiberIso_hom_fiberι, ← Category.assoc,
      fiberMapOfSourceHom_fiberι]
    simp only [Category.assoc]
  simpa only [Scheme.Hom.comp_apply] using congrArg (fun k ↦ k z) hproj

/-- A space without isolated points admitting a continuous injection into a discrete space is
empty. -/
private theorem isEmpty_of_forall_not_isIsolatedPoint {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [DiscreteTopology β] {g : α → β} (hg : Continuous g)
    (hinj : Function.Injective g) (h : ∀ z : α, ¬ IsIsolatedPoint z) : IsEmpty α := by
  have := DiscreteTopology.of_continuous_injective hg hinj
  exact ⟨fun z ↦ h z (isOpen_discrete _)⟩

/-- After an elementary étale base change, the isolated part of a fibre of a separated morphism
locally of finite type splits off as a finite open-and-closed subscheme. The complementary fibre has
no isolated points and is empty when the original set-theoretic fibre is finite. -/
@[stacks 02LP, ega "IV 18.12.1" "separated case", ega "IV 18.12.3"]
theorem exists_elementaryEtaleNeighborhood_isCompl
    (f : X ⟶ S) [LocallyOfFiniteType f] [IsSeparated f] (s : S)
    (hfinite : {x : f.fiber s | IsIsolatedPoint x}.Finite) :
    ∃ (U : EtaleNeighborhood S s),
      U.IsElementary ∧
      ∃ (W V : (pullback f U.toBase).Opens),
        IsCompl W V ∧
        IsFinite (V.ι ≫ pullback.snd f U.toBase) ∧
        (∀ x : (W.ι ≫ pullback.snd f U.toBase).fiber U.point,
          ¬ IsIsolatedPoint x) ∧
        ((f ⁻¹' {s}).Finite →
          IsEmpty ((W.ι ≫ pullback.snd f U.toBase).fiber U.point)) := by
  have := hfinite.to_subtype
  let e : Fin (Nat.card {x : f.fiber s | IsIsolatedPoint x}) ≃ _ := (Finite.equivFin _).symm
  obtain ⟨U, hU, T, -, hT, -, hdisj, hTfinite, -, -, -, hnone⟩ :=
    exists_elementaryEtaleNeighborhood_opens_decomposition f s _ (fun i ↦ f.fiberι s (e i).1)
      (fun i ↦ f.apply_fiberι s _)
      ((f.fiberι s).isEmbedding.injective.comp (Subtype.val_injective.comp e.injective))
      fun i ↦ (DCAG.Flatness.isIsolatedPoint_asFiber_fiberι_iff f _).2 (e i).2
  let h := (T none).ι ≫ pullback.snd f U.toBase
  obtain ⟨J, hJ, hJproj⟩ := exists_isOpenImmersion_fiber_ι_comp_snd f s U hU (T none)
  have hW (z : h.fiber U.point) : ¬ IsIsolatedPoint z := fun hz ↦ by
    have hJz : IsIsolatedPoint (J z) := by
      simpa only [IsIsolatedPoint, Set.image_singleton] using J.isOpenEmbedding.isOpenMap _ hz
    obtain ⟨i, hi⟩ := e.surjective ⟨J z, hJz⟩
    exact hnone _ (h.fiberι U.point z).2 (h.apply_fiberι _ z) i
      ((hJproj z).symm.trans (congrArg (fun a ↦ f.fiberι s a.1) hi.symm))
  have hcompl : IsCompl (T none) (⨆ i, T (some i)) := by
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← TopologicalSpace.Opens.coe_inj,
      TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_sup,
      TopologicalSpace.Opens.coe_iSup, hT, TopologicalSpace.Opens.coe_bot,
      TopologicalSpace.Opens.coe_top, Set.compl_inter_self, Set.compl_union_self, and_self]
  refine ⟨U, hU, T none, _, hcompl, isFinite_iSup_ι_comp _ hdisj _, hW, fun hfiber ↦ ?_⟩
  have := hfiber.to_subtype
  have : Finite (f.fiber s) := Finite.of_injective (f.fiberHomeo s) (f.fiberHomeo s).injective
  exact isEmpty_of_forall_not_isIsolatedPoint J.isOpenEmbedding.continuous
    J.isOpenEmbedding.injective hW

end AlgebraicGeometry
