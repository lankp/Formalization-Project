/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/OffDiagonalChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.OffDiagonalSeparation

/-!
# A neighbourhood of a closed set on which the off-diagonal is closed

Let `π : X ⟶ Y` be proper with `Y` Noetherian, `ι : V ⟶ X` an open immersion, `ψ : V ⟶ U` proper
over `Y`, and `j : U₁ ⟶ V` an open immersion such that `f = j ≫ ψ` is étale, and an isomorphism over
a closed subset `Z` of `|U|`.

## Main results

* `AlgebraicGeometry.Space.exists_isProper_offDiagonal_chart`: there are a proper `X' ⟶ X`, an
  isomorphism over `V`, and an open subset `N` of `|X'|` that contains the closure of `f⁻¹ Z`, meets
  `V` in `U₁`, and over which the closed subsets of `U₁ ×_U U₁` off the diagonal have closed image

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Topology

universe u

/-! ### The point-set part -/

section PointSet

variable {α X₀ X₁ X₂ : Type*} [TopologicalSpace α] [TopologicalSpace X₀] [TopologicalSpace X₁]
  [TopologicalSpace X₂] {ι₀ : α → X₀} {ι₁ : α → X₁} {ι₂ : α → X₂} {c : X₂ → X₀} {b : X₂ → X₁}
  {A₁ A₂ : Set α} {R C : Set X₁}

omit [TopologicalSpace X₁] in
/-- Let `ι₂` be an open embedding with `b⁻¹ (range ι₁) = range ι₂`, and `A₂` closed.  The complement
of `closure (ι₂ '' A₂) ∪ closure (b⁻¹ ((range ι₁)ᶜ \ R))` meets `range ι₂` in `ι₂ '' A₂ᶜ`. -/
theorem inter_range_compl_closure_union_closure_eq (hι₂ : IsOpenEmbedding ι₂)
    (hb : b ⁻¹' Set.range ι₁ = Set.range ι₂) (hA₂ : IsClosed A₂) :
    (closure (ι₂ '' A₂) ∪ closure (b ⁻¹' ((Set.range ι₁)ᶜ \ R)))ᶜ ∩ Set.range ι₂ =
      ι₂ '' A₂ᶜ := by
  have hcl : closure (b ⁻¹' ((Set.range ι₁)ᶜ \ R)) ⊆ (Set.range ι₂)ᶜ := by
    refine closure_minimal (fun x hx ↦ ?_) hι₂.isOpen_range.isClosed_compl
    rw [← hb]
    exact hx.1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨hN, a, rfl⟩
    exact ⟨a, fun ha ↦ hN (Or.inl (subset_closure ⟨a, ha, rfl⟩)), rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, a, rfl⟩
    rintro (h | h)
    · obtain ⟨a', ha', he⟩ := (hι₂.closure_image_inter_range hA₂).subset ⟨h, a, rfl⟩
      exact ha (hι₂.injective he ▸ ha')
    · exact hcl h ⟨a, rfl⟩

omit [TopologicalSpace α] [TopologicalSpace X₁] in
/-- Let `c ∘ ι₂ = ι₀` and `b ∘ ι₂ = ι₁`.  Suppose that `ι₀ '' A₁` and `ι₀ '' A₂` have disjoint
closures, that `ι₁ '' A₁ ⊆ C`, and that `b⁻¹ (C ∩ range ι₁)` and `b⁻¹ ((range ι₁)ᶜ \ R)` have
disjoint closures.  Then `closure (ι₂ '' A₁)` does not meet `closure (ι₂ '' A₂) ∪ closure (b⁻¹
((range ι₁)ᶜ \ R))`. -/
theorem closure_image_subset_compl_closure_union_closure (hc : Continuous c)
    (hcι : ∀ a, c (ι₂ a) = ι₀ a) (hbι : ∀ a, b (ι₂ a) = ι₁ a)
    (h₀ : Disjoint (closure (ι₀ '' A₁)) (closure (ι₀ '' A₂))) (hA₁C : ι₁ '' A₁ ⊆ C)
    (h₂ : Disjoint (closure (b ⁻¹' (C ∩ Set.range ι₁))) (closure (b ⁻¹' ((Set.range ι₁)ᶜ \ R)))) :
    closure (ι₂ '' A₁) ⊆ (closure (ι₂ '' A₂) ∪ closure (b ⁻¹' ((Set.range ι₁)ᶜ \ R)))ᶜ := by
  have himage : ∀ A : Set α, c '' (ι₂ '' A) = ι₀ '' A := fun A ↦ by
    rw [Set.image_image]; simp_rw [hcι]
  intro y hy hy'
  rcases hy' with hy' | hy'
  · have h₁ : c y ∈ closure (ι₀ '' A₁) := by
      rw [← himage A₁]; exact image_closure_subset_closure_image hc ⟨y, hy, rfl⟩
    have h₂' : c y ∈ closure (ι₀ '' A₂) := by
      rw [← himage A₂]; exact image_closure_subset_closure_image hc ⟨y, hy', rfl⟩
    exact Set.disjoint_left.1 h₀ h₁ h₂'
  · refine Set.disjoint_left.1 h₂ (closure_mono ?_ hy) hy'
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hbι a ▸ hA₁C ⟨a, ha, rfl⟩, a, (hbι a).symm⟩

omit [TopologicalSpace α] [TopologicalSpace X₁] in
/-- Let `b⁻¹ (range ι₁) = range ι₂`.  A point outside `closure (ι₂ '' A₂) ∪ closure (b⁻¹ ((range
ι₁)ᶜ \ R))` and `range ι₂` goes to `R` under `b`. -/
theorem mem_of_mem_compl_closure_union_closure (hb : b ⁻¹' Set.range ι₁ = Set.range ι₂)
    {x : X₂} (hx : x ∈ (closure (ι₂ '' A₂) ∪ closure (b ⁻¹' ((Set.range ι₁)ᶜ \ R)))ᶜ)
    (hx₂ : x ∉ Set.range ι₂) : b x ∈ R := by
  by_contra hR
  refine hx (Or.inr (subset_closure ⟨fun h ↦ hx₂ ?_, hR⟩))
  rw [← hb]
  exact h

end PointSet

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Let `b : X₂ ⟶ X₁` be a morphism over `Y`, and `e₂ : U₁ ⟶ X₂` with `e₂ ≫ b = e₁`.  Suppose that
no point of the closure of the image of the off-diagonal points of `U₁ ×_U U₁` in `X₁ ×_Y X₁` has
both coordinates in `R`.  Then no point of the closure of their image in `X₂ ×_Y X₂` has both
coordinates over `R`. -/
theorem false_of_mem_closure_offDiagonal_of_comp {Y X₁ X₂ U₁ U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : U₁ ⟶ U} {π₁ : X₁ ⟶ Y} {π₂ : X₂ ⟶ Y} {b : X₂ ⟶ X₁} (hb : b ≫ π₁ = π₂)
    {e₁ : U₁ ⟶ X₁} {e₂ : U₁ ⟶ X₂} (he : e₂ ≫ b = e₁) {R : Set (points B S hS X₁)}
    (hR : ∀ ρ₁ : pullback f f ⟶ pullback π₁ π₁,
      ρ₁ ≫ pullback.fst π₁ π₁ = pullback.fst f f ≫ e₁ →
      ρ₁ ≫ pullback.snd π₁ π₁ = pullback.snd f f ≫ e₁ →
      ∀ w ∈ closure (pointsMap B S hS _ ρ₁ ''
          (Set.range (pointsMap B S hS U₁ (pullback.diagonal f)))ᶜ),
        pointsMap B S hS (pullback π₁ π₁) (pullback.fst π₁ π₁) w ∈ R →
        pointsMap B S hS (pullback π₁ π₁) (pullback.snd π₁ π₁) w ∈ R → False)
    {ρ₂ : pullback f f ⟶ pullback π₂ π₂}
    (h₁ : ρ₂ ≫ pullback.fst π₂ π₂ = pullback.fst f f ≫ e₂)
    (h₂ : ρ₂ ≫ pullback.snd π₂ π₂ = pullback.snd f f ≫ e₂)
    {w : points B S hS (pullback π₂ π₂)}
    (hw : w ∈ closure (pointsMap B S hS _ ρ₂ ''
      (Set.range (pointsMap B S hS U₁ (pullback.diagonal f)))ᶜ))
    (hw₁ : pointsMap B S hS _ b (pointsMap B S hS _ (pullback.fst π₂ π₂) w) ∈ R)
    (hw₂ : pointsMap B S hS _ b (pointsMap B S hS _ (pullback.snd π₂ π₂) w) ∈ R) : False := by
  subst hb he
  let ρ₀ := pullback.map (b ≫ π₁) (b ≫ π₁) π₁ π₁ b b (𝟙 Y) (by simp) (by simp)
  have hmaps : Set.MapsTo (pointsMap B S hS _ ρ₀)
      (pointsMap B S hS _ ρ₂ '' (Set.range (pointsMap B S hS U₁ (pullback.diagonal f)))ᶜ)
      (pointsMap B S hS _ (ρ₂ ≫ ρ₀) ''
        (Set.range (pointsMap B S hS U₁ (pullback.diagonal f)))ᶜ) := by
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, hk, by rw [pointsMap_comp_apply]⟩
  refine hR (ρ₂ ≫ ρ₀) (by simp [ρ₀, reassoc_of% h₁]) (by simp [ρ₀, reassoc_of% h₂])
    (pointsMap B S hS _ ρ₀ w) (map_mem_closure (continuous_pointsMap B S hS _) hw hmaps) ?_ ?_
  · rwa [← pointsMap_comp_apply, show ρ₀ ≫ pullback.fst π₁ π₁ = pullback.fst _ _ ≫ b by simp [ρ₀],
      pointsMap_comp_apply]
  · rwa [← pointsMap_comp_apply, show ρ₀ ≫ pullback.snd π₁ π₁ = pullback.snd _ _ ≫ b by simp [ρ₀],
      pointsMap_comp_apply]

section Chart

variable {X Y : AlgebraicSpaces B S hS} {π : X ⟶ Y} {V U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {ι : V ⟶ X.1} {ψ : V ⟶ U} {q : U ⟶ Y.1} {j : U₁ ⟶ V}
  {ρ : pullback (j ≫ ψ) (j ≫ ψ) ⟶ pullback π.hom π.hom}
  (hρ₁ : ρ ≫ pullback.fst π.hom π.hom = pullback.fst (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι)
  (hρ₂ : ρ ≫ pullback.snd π.hom π.hom = pullback.snd (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι)
  (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
  (hψ : IsProper B S hS ψ) (hπ : IsSeparated B S hS π.hom) (hι : IsOpenImmersion B S hS ι)
  (h : ψ ≫ q = ι ≫ π.hom)

include hρ₁ hρ₂ hV hU hψ hπ hι h in
/-- A point of the closure of the image of the off-diagonal points of `U₁ ×_U U₁` in `X ×_Y X` with
a coordinate in `V` comes from `V ×_U V`. -/
theorem mem_range_of_mem_closure_offDiagonal_of_mem_range
    {w : points B S hS (pullback π.hom π.hom)}
    (hw : w ∈ closure (pointsMap B S hS _ ρ ''
      (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ))))ᶜ))
    (hwV : pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈ Set.range (pointsMap B S hS V ι) ∨
      pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ Set.range (pointsMap B S hS V ι)) :
    w ∈ Set.range (pointsMap B S hS _
      (pullback.map ψ ψ (ι ≫ π.hom) π.hom (𝟙 V) ι q (by simp [h]) h ≫
        pullback.map (ι ≫ π.hom) π.hom π.hom π.hom ι (𝟙 X.1) (𝟙 Y.1) (by simp) (by simp))) :=
  hwV.elim (mem_range_of_mem_closure_offDiagonal_of_fst_mem hρ₁ hρ₂ hV hU hψ hπ hι h hw)
    (mem_range_of_mem_closure_offDiagonal_of_snd_mem hρ₁ hρ₂ hV hU hψ hπ hι h hw)

/-- Let `N` be a set of points of `X` that meets `V` only in `U₁`, and `e : Q ⟶ W`, `p : W ⟶ X` and
`c : Q ⟶ V` such that `e ≫ p = c ≫ ι`.  A point of `Q` with image in `N` has its image under `c` in
`U₁`. -/
private theorem mem_range_of_comp_eq [Mono ι] {N : Set (points B S hS X.1)}
    (hN : N ∩ Set.range (pointsMap B S hS V ι) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι)))
    {Q W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {e : Q ⟶ W} {p : W ⟶ X.1} {c : Q ⟶ V}
    (he : e ≫ p = c ≫ ι) {v : points B S hS Q}
    (hv : pointsMap B S hS _ p (pointsMap B S hS _ e v) ∈ N) :
    pointsMap B S hS _ c v ∈ Set.range (pointsMap B S hS U₁ j) := by
  have hc : pointsMap B S hS _ p (pointsMap B S hS _ e v) =
      pointsMap B S hS _ ι (pointsMap B S hS _ c v) := by
    rw [← pointsMap_comp_apply, he, pointsMap_comp_apply]
  obtain ⟨x, hx⟩ := hN ⟨hv, _, hc.symm⟩
  exact ⟨x, pointsMap_injective_of_mono B S hS ι (by rw [← pointsMap_comp_apply, hx, hc])⟩

include hρ₁ hρ₂ hV hU hψ hπ hι h in
/-- Let `N` be a set of points of `X` that meets `V` only in `U₁`, and `K` a closed set of points of
`U₁ ×_U U₁` off the diagonal.  A point of the closure of the image of `K` in `X ×_Y X` with both
coordinates in `N`, and one in `V`, lies in the image of `K`. -/
theorem mem_image_of_mem_closure_image_of_mem_range (hj : IsOpenImmersion B S hS j)
    {N : Set (points B S hS X.1)}
    (hN : N ∩ Set.range (pointsMap B S hS V ι) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι)))
    {K : Set (points B S hS (pullback (j ≫ ψ) (j ≫ ψ)))} (hK : IsClosed K)
    (hKΔ : Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ)))))
    {w : points B S hS (pullback π.hom π.hom)} (hw : w ∈ closure (pointsMap B S hS _ ρ '' K))
    (hw₁ : pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈ N)
    (hw₂ : pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ N)
    (hwV : pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈ Set.range (pointsMap B S hS V ι) ∨
      pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ Set.range (pointsMap B S hS V ι)) :
    w ∈ pointsMap B S hS _ ρ '' K := by
  have : Mono ι := mono_of_presheaf_isOpenImmersion hι
  have : Mono j := mono_of_presheaf_isOpenImmersion hj
  let a := pullback.map ψ ψ (ι ≫ π.hom) π.hom (𝟙 V) ι q (by simp [h]) h
  let j₁ := pullback.map (ι ≫ π.hom) π.hom π.hom π.hom ι (𝟙 X.1) (𝟙 Y.1) (by simp) (by simp)
  let m := pullback.map (j ≫ ψ) (j ≫ ψ) ψ ψ j j (𝟙 U) (by simp) (by simp)
  have hρ : ρ = m ≫ a ≫ j₁ := eq_pullbackMap_comp_of_fst_snd hρ₁ hρ₂ h
  have : Mono m := mono_pullbackMap (j ≫ ψ) (j ≫ ψ) ψ ψ j j (𝟙 U) _ _
  have hemb := isEmbedding_pointsMap_pullbackMap_comp B S hS hV hU X.2 Y.2 hψ hπ hι h
  have hmemb := isOpenEmbedding_pointsMap B S hS _
    (isOpenImmersion_pullbackMap_of_isOpenImmersion j ψ hj)
  have hwO : w ∈ closure (pointsMap B S hS _ ρ ''
      (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ))))ᶜ) :=
    closure_mono (Set.image_mono fun k hk hkΔ ↦ Set.disjoint_left.1 hKΔ hk hkΔ) hw
  obtain ⟨v, rfl⟩ :=
    mem_range_of_mem_closure_offDiagonal_of_mem_range hρ₁ hρ₂ hV hU hψ hπ hι h hwO hwV
  have he₁ : (a ≫ j₁) ≫ pullback.fst π.hom π.hom = pullback.fst ψ ψ ≫ ι := by simp [a, j₁]
  have he₂ : (a ≫ j₁) ≫ pullback.snd π.hom π.hom = pullback.snd ψ ψ ≫ ι := by simp [a, j₁]
  obtain ⟨k, rfl⟩ := mem_range_pullbackMap_of_mem_range j ψ v (mem_range_of_comp_eq hN he₁ hw₁)
    (mem_range_of_comp_eq hN he₂ hw₂)
  have hk : k ∈ closure K := by
    rw [hmemb.isInducing.closure_eq_preimage_closure_image,
      hemb.isInducing.closure_eq_preimage_closure_image, ← Set.image_comp, ← pointsMap_comp,
      ← hρ]
    exact hw
  rw [hK.closure_eq] at hk
  exact ⟨k, hk, by rw [hρ, pointsMap_comp_apply]⟩

include hρ₁ hρ₂ hV hU hψ hπ hι h in
/-- Let `b : X ⟶ X₁` be a morphism over `Y` with `ι ≫ b = ι₁`, and suppose that no point of the
closure of the image of the off-diagonal points in `X₁ ×_Y X₁` has both coordinates in `R`.  Let `N`
be a set of points of `X` that meets `V` only in `U₁` and whose other points go to `R`.  The image
in `X ×_Y X` of a closed set `K` of points of `U₁ ×_U U₁` off the diagonal is closed among the
points with both coordinates in `N`. -/
theorem closure_image_inter_subset_image_of_comp (hj : IsOpenImmersion B S hS j)
    {X₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {π₁ : X₁ ⟶ Y.1} {b : X.1 ⟶ X₁}
    (hb : b ≫ π₁ = π.hom) {ι₁ : V ⟶ X₁} (hιb : ι ≫ b = ι₁) {R : Set (points B S hS X₁)}
    (hR : ∀ ρ₁ : pullback (j ≫ ψ) (j ≫ ψ) ⟶ pullback π₁ π₁,
      ρ₁ ≫ pullback.fst π₁ π₁ = pullback.fst (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι₁ →
      ρ₁ ≫ pullback.snd π₁ π₁ = pullback.snd (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι₁ →
      ∀ w ∈ closure (pointsMap B S hS _ ρ₁ ''
          (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ))))ᶜ),
        pointsMap B S hS (pullback π₁ π₁) (pullback.fst π₁ π₁) w ∈ R →
        pointsMap B S hS (pullback π₁ π₁) (pullback.snd π₁ π₁) w ∈ R → False)
    {N : Set (points B S hS X.1)}
    (hN : N ∩ Set.range (pointsMap B S hS V ι) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι)))
    (hNR : ∀ x ∈ N, x ∉ Set.range (pointsMap B S hS V ι) → pointsMap B S hS _ b x ∈ R)
    {K : Set (points B S hS (pullback (j ≫ ψ) (j ≫ ψ)))} (hK : IsClosed K)
    (hKΔ : Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ))))) :
    closure (pointsMap B S hS _ ρ '' K) ∩
        (pointsMap B S hS _ (pullback.fst π.hom π.hom) ⁻¹' N ∩
          pointsMap B S hS _ (pullback.snd π.hom π.hom) ⁻¹' N) ⊆
      pointsMap B S hS _ ρ '' K := by
  rintro w ⟨hw, hw₁, hw₂⟩
  by_cases hwV : pointsMap B S hS _ (pullback.fst π.hom π.hom) w ∈
      Set.range (pointsMap B S hS V ι) ∨
    pointsMap B S hS _ (pullback.snd π.hom π.hom) w ∈ Set.range (pointsMap B S hS V ι)
  · exact mem_image_of_mem_closure_image_of_mem_range hρ₁ hρ₂ hV hU hψ hπ hι h hj hN hK hKΔ hw
      hw₁ hw₂ hwV
  · push Not at hwV
    exact (false_of_mem_closure_offDiagonal_of_comp hb (e₂ := j ≫ ι) (by rw [Category.assoc, hιb])
      hR hρ₁ hρ₂ (closure_mono (Set.image_mono fun k hk hkΔ ↦ Set.disjoint_left.1 hKΔ hk hkΔ) hw)
      (hNR _ hw₁ hwV.1) (hNR _ hw₂ hwV.2)).elim

end Chart

section Package

variable {X Y : AlgebraicSpaces B S hS} {π : X ⟶ Y} {V U U₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {ι : V ⟶ X.1} {ψ : V ⟶ U} {q : U ⟶ Y.1} {j : U₁ ⟶ V}

/-- If every set of points of `V` has the same preimage under `c` as image under `ιa`, for lifts
`ιa` and `ιb` of one another, then so has `V`. -/
private theorem preimage_range_eq_of_forall_preimage_image_eq {α β γ : Type*} {c : β → γ}
    {a : α → β}
    {b : α → γ} (hc : ∀ A : Set α, c ⁻¹' (b '' A) = a '' A) : c ⁻¹' Set.range b = Set.range a := by
  simpa only [Set.image_univ] using hc Set.univ

/-- If `a` lifts `b` along the continuous map `c`, then the closure of `a '' A` lies over that of
`b '' A`. -/
private theorem closure_image_subset_preimage_closure_image {α β γ : Type*} [TopologicalSpace β]
    [TopologicalSpace γ] {c : β → γ} (hc : Continuous c) {a : α → β} {b : α → γ}
    (h : ∀ x, c (a x) = b x) (A : Set α) : closure (a '' A) ⊆ c ⁻¹' closure (b '' A) := by
  refine closure_minimal ?_ (isClosed_closure.preimage hc)
  rintro _ ⟨x, hx, rfl⟩
  exact subset_closure ⟨x, hx, (h x).symm⟩

/-- Let `X` be proper over a Noetherian `Y`, `ι : V ⟶ X` an open immersion, `ψ : V ⟶ U` proper over
`Y`, and `j : U₁ ⟶ V` an open immersion such that `f = j ≫ ψ` is étale and an isomorphism over the
reduced closed subspace on a closed `Z ⊆ |U|`.  There are a proper `b : X' ⟶ X`, an isomorphism over
`V`, and a closed set `R` of points of `X'` which contains the closure of `f⁻¹ Z`, such that the
closures of `f⁻¹ Z` and of `V ∖ U₁` in `X'` are disjoint, and no point in the closure of the
off-diagonal points of `U₁ ×_U U₁` in `X' ×_Y X'` has both coordinates in `R`. -/
private theorem exists_isProper_disjoint_closure_offDiagonal
    (hπ : IsProper B S hS π.hom) (hYN : IsNoetherian B S hS Y.1)
    (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hψ : IsProper B S hS ψ) (hι : IsOpenImmersion B S hS ι)
    (hj : IsOpenImmersion B S hS j) (h : ψ ≫ q = ι ≫ π.hom) (hf : IsEtale B S hS (j ≫ ψ))
    (Zs : Set (points B S hS U)) (hZs : IsClosed Zs)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage (j ≫ ψ))) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (ι' : V ⟶ X'.1) (R : Set (points B S hS X'.1)),
      IsProper B S hS b.hom ∧ ι' ≫ b.hom = ι ∧ IsOpenImmersion B S hS ι' ∧
      pointsMap B S hS _ b.hom ⁻¹' Set.range (pointsMap B S hS V ι) =
        Set.range (pointsMap B S hS V ι') ∧
      Disjoint (closure (pointsMap B S hS V ι' ''
          (pointsMap B S hS U₁ j '' (pointsMap B S hS U₁ (j ≫ ψ) ⁻¹' Zs))))
        (closure (pointsMap B S hS V ι' '' (Set.range (pointsMap B S hS U₁ j))ᶜ)) ∧
      IsClosed R ∧
      closure (pointsMap B S hS U₁ (j ≫ ι') '' (pointsMap B S hS U₁ (j ≫ ψ) ⁻¹' Zs)) ⊆ R ∧
      ∀ (π' : X'.1 ⟶ Y.1), b.hom ≫ π.hom = π' →
      ∀ ρ' : pullback (j ≫ ψ) (j ≫ ψ) ⟶ pullback π' π',
        ρ' ≫ pullback.fst π' π' = pullback.fst (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι' →
        ρ' ≫ pullback.snd π' π' = pullback.snd (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι' →
        ∀ w ∈ closure (pointsMap B S hS _ ρ' ''
            (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ))))ᶜ),
          pointsMap B S hS (pullback π' π') (pullback.fst π' π') w ∈ R →
          pointsMap B S hS (pullback π' π') (pullback.snd π' π') w ∈ R → False := by
  obtain ⟨X₀, b₀, ι₀, hb₀, hι₀, hι₀o, hpre₀, hdisj₀⟩ :=
    exists_isAdmissibleBlowup_disjoint_closure_image
      (isNoetherian_of_isProper X.2 Y.2 hYN _ hπ) hV hι
      (isClosed_image_preimage_of_isIso_fromPreimage hV hU hU₁ hψ j Zs hZs hiso)
      (isOpenEmbedding_pointsMap B S hS _ hj).isOpen_range.isClosed_compl
      (Set.disjoint_left.2 fun _ ⟨y, _, hy⟩ h' ↦ h' ⟨y, hy⟩)
  have hπ₀ : IsProper B S hS (b₀ ≫ π).hom :=
    isProper_comp B S hS X₀.2 X.2 Y.2 _ _ hb₀.isProper hπ
  have h₀ : ψ ≫ q = ι₀ ≫ (b₀ ≫ π).hom := by
    rw [h, ← hι₀, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  obtain ⟨X₁, b₁, ι₁, R, hb₁, hι₁, hι₁o, hpre₁, hRc, hTR, hR⟩ :=
    exists_isAdmissibleBlowup_offDiagonal_separated hπ₀ hYN hV hU hU₁ hψ hι₀o hj h₀ hf Zs hZs
      hiso
  have hcl := closure_image_subset_preimage_closure_image (continuous_pointsMap B S hS b₁.hom)
    (a := pointsMap B S hS V ι₁) (b := pointsMap B S hS V ι₀)
    (fun a ↦ by rw [← pointsMap_comp_apply, hι₁])
  refine ⟨X₁, b₁ ≫ b₀, ι₁, R, isProper_comp B S hS X₁.2 X₀.2 X.2 _ _ hb₁.isProper hb₀.isProper,
    ?_, hι₁o, ?_, (hdisj₀.preimage _).mono (hcl _) (hcl _), hRc, hTR,
    fun π' hπ' ↦ hR π' (by simpa only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      using hπ')⟩
  · rw [ObjectProperty.FullSubcategory.comp_hom, reassoc_of% hι₁, hι₀]
  · rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Set.preimage_comp,
      preimage_range_eq_of_forall_preimage_image_eq hpre₀,
      preimage_range_eq_of_forall_preimage_image_eq hpre₁]

/-- Let `X` be Noetherian, `ι : V ⟶ X` an open immersion, `j : U₁ ⟶ V` an open immersion, `T` a set
of points of `U₁` such that the closures of `T` and of `V ∖ U₁` in `X` are disjoint, and `R` a
closed set which contains the closure of `T`.  There are a proper `b : X' ⟶ X`, an isomorphism over
`V`, and an open set `N` of points of `X'` which contains `U₁` and the closure of `T`, meets `V`
only in `U₁`, and maps to `R` off `V`. -/
private theorem exists_isProper_isOpen_chart
    (hXN : IsNoetherian B S hS X.1) (hV : IsAlgebraicSpace B S hS V)
    (hι : IsOpenImmersion B S hS ι) (hj : IsOpenImmersion B S hS j) {T : Set (points B S hS U₁)}
    (hdisj : Disjoint (closure (pointsMap B S hS V ι '' (pointsMap B S hS U₁ j '' T)))
      (closure (pointsMap B S hS V ι '' (Set.range (pointsMap B S hS U₁ j))ᶜ)))
    {R : Set (points B S hS X.1)} (hR : IsClosed R)
    (hTR : closure (pointsMap B S hS U₁ (j ≫ ι) '' T) ⊆ R) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (ι' : V ⟶ X'.1) (N : Set (points B S hS X'.1)),
      IsProper B S hS b.hom ∧ ι' ≫ b.hom = ι ∧ IsOpenImmersion B S hS ι' ∧
      pointsMap B S hS _ b.hom ⁻¹' Set.range (pointsMap B S hS V ι) =
        Set.range (pointsMap B S hS V ι') ∧
      IsOpen N ∧ Set.range (pointsMap B S hS U₁ (j ≫ ι')) ⊆ N ∧
      N ∩ Set.range (pointsMap B S hS V ι') ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι')) ∧
      closure (pointsMap B S hS U₁ (j ≫ ι') '' T) ⊆ N ∧
      ∀ x ∈ N, x ∉ Set.range (pointsMap B S hS V ι') → pointsMap B S hS _ b.hom x ∈ R := by
  obtain ⟨X', b, ι', hb, hι', hι'o, hpre, hdisj'⟩ :=
    exists_isAdmissibleBlowup_disjoint_closure_boundary hXN hV hι isClosed_closure hR hTR
  have hpre' := preimage_range_eq_of_forall_preimage_image_eq hpre
  have hN := inter_range_compl_closure_union_closure_eq (R := R)
    (isOpenEmbedding_pointsMap B S hS _ hι'o) hpre'
    (isOpenEmbedding_pointsMap B S hS _ hj).isOpen_range.isClosed_compl
  rw [compl_compl, ← Set.range_comp, ← pointsMap_comp] at hN
  refine ⟨X', b, ι', _, hb.isProper, hι', hι'o, hpre',
    (isClosed_closure.union isClosed_closure).isOpen_compl, hN.ge.trans Set.inter_subset_left,
    hN.subset, ?_, fun x hx hx' ↦ mem_of_mem_compl_closure_union_closure hpre' hx hx'⟩
  rw [pointsMap_comp, Set.image_comp]
  refine closure_image_subset_compl_closure_union_closure (c := pointsMap B S hS _ b.hom)
    (ι₀ := pointsMap B S hS V ι) (continuous_pointsMap B S hS _)
    (fun a ↦ by rw [← pointsMap_comp_apply, hι']) (fun a ↦ by rw [← pointsMap_comp_apply, hι'])
    hdisj ?_ hdisj'
  rw [← Set.image_comp, ← pointsMap_comp]
  exact subset_closure

/-- Let `π : X ⟶ Y` be proper with `Y` Noetherian, `ι : V ⟶ X` an open immersion, `ψ : V ⟶ U` proper
with `ψ ≫ q = ι ≫ π`, and `j : U₁ ⟶ V` an open immersion such that `f = j ≫ ψ` is étale, and an
isomorphism over the reduced closed subspace on a closed set `Z ⊆ |U|`.  There are a proper `b : X'
⟶ X`, a lift `ι'` of `ι` with `b⁻¹ V = V`, and an open set `N` of points of `X'` such that

* `N` contains `U₁` and meets `V` only in `U₁`;
* `N` contains the closure of `f⁻¹ Z`;
* for every closed set `K` of points of `U₁ ×_U U₁` off the diagonal, the image of `K` in `X' ×_Y
  X'` is closed among the points with both coordinates in `N`. -/
theorem exists_isProper_offDiagonal_chart
    (hπ : IsProper B S hS π.hom) (hYN : IsNoetherian B S hS Y.1)
    (hV : IsAlgebraicSpace B S hS V) (hU : IsAlgebraicSpace B S hS U)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hψ : IsProper B S hS ψ) (hι : IsOpenImmersion B S hS ι)
    (hj : IsOpenImmersion B S hS j) (h : ψ ≫ q = ι ≫ π.hom) (hf : IsEtale B S hS (j ≫ ψ))
    (Zs : Set (points B S hS U)) (hZs : IsClosed Zs)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage (j ≫ ψ))) :
    ∃ (X' : AlgebraicSpaces B S hS) (b : X' ⟶ X) (ι' : V ⟶ X'.1) (N : Set (points B S hS X'.1)),
      IsProper B S hS b.hom ∧ ι' ≫ b.hom = ι ∧ IsOpenImmersion B S hS ι' ∧
      pointsMap B S hS _ b.hom ⁻¹' Set.range (pointsMap B S hS V ι) =
        Set.range (pointsMap B S hS V ι') ∧
      IsOpen N ∧ Set.range (pointsMap B S hS U₁ (j ≫ ι')) ⊆ N ∧
      N ∩ Set.range (pointsMap B S hS V ι') ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι')) ∧
      closure (pointsMap B S hS U₁ (j ≫ ι') '' (pointsMap B S hS U₁ (j ≫ ψ) ⁻¹' Zs)) ⊆ N ∧
      ∀ (π' : X' ⟶ Y), b ≫ π = π' →
      ∀ ρ' : pullback (j ≫ ψ) (j ≫ ψ) ⟶ pullback π'.hom π'.hom,
        ρ' ≫ pullback.fst π'.hom π'.hom = pullback.fst (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι' →
        ρ' ≫ pullback.snd π'.hom π'.hom = pullback.snd (j ≫ ψ) (j ≫ ψ) ≫ j ≫ ι' →
        ∀ K : Set (points B S hS (pullback (j ≫ ψ) (j ≫ ψ))), IsClosed K →
          Disjoint K (Set.range (pointsMap B S hS U₁ (pullback.diagonal (j ≫ ψ)))) →
          closure (pointsMap B S hS _ ρ' '' K) ∩
              (pointsMap B S hS _ (pullback.fst π'.hom π'.hom) ⁻¹' N ∩
                pointsMap B S hS _ (pullback.snd π'.hom π'.hom) ⁻¹' N) ⊆
            pointsMap B S hS _ ρ' '' K := by
  obtain ⟨X₁, b₁, ι₁, R, hb₁, hι₁, hι₁o, hpre₁, hdisj₁, hRc, hTR, hR⟩ :=
    exists_isProper_disjoint_closure_offDiagonal hπ hYN hV hU hU₁ hψ hι hj h hf Zs hZs hiso
  have hπ₁ : IsProper B S hS (b₁.hom ≫ π.hom) := isProper_comp B S hS X₁.2 X.2 Y.2 _ _ hb₁ hπ
  obtain ⟨X₂, b₂, ι₂, N, hb₂, hι₂, hι₂o, hpre₂, hNo, hUN, hNV, hTN, hNR⟩ :=
    exists_isProper_isOpen_chart (isNoetherian_of_isProper X₁.2 Y.2 hYN _ hπ₁) hV hι₁o hj
      hdisj₁ hRc hTR
  refine ⟨X₂, b₂ ≫ b₁, ι₂, N, isProper_comp B S hS X₂.2 X₁.2 X.2 _ _ hb₂ hb₁, ?_, hι₂o, ?_, hNo,
    hUN, hNV, hTN, ?_⟩
  · rw [ObjectProperty.FullSubcategory.comp_hom, reassoc_of% hι₂, hι₁]
  · rw [ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp, Set.preimage_comp, hpre₁, hpre₂]
  · rintro _ rfl ρ' h₁ h₂ K hK hKΔ
    have hq : ψ ≫ q = ι₂ ≫ ((b₂ ≫ b₁) ≫ π).hom := by
      simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
      rw [h, reassoc_of% hι₂, reassoc_of% hι₁]
    have hπ₂ : IsSeparated B S hS ((b₂ ≫ b₁) ≫ π).hom := by
      simpa only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc] using
        isSeparated_comp B S hS _ _ hb₂.1 hπ₁.1
    exact closure_image_inter_subset_image_of_comp h₁ h₂ hV hU hψ hπ₂ hι₂o hq hj (b := b₂.hom)
      (π₁ := b₁.hom ≫ π.hom)
      (by simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]) hι₂ (hR _ rfl)
      hNV hNR hK hKΔ

end Package

end AlgebraicGeometry.Space
