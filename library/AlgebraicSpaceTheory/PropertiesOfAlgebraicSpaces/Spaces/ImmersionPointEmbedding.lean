/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ImmersionPointEmbedding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented

/-!
# An immersion of algebraic spaces is an embedding on points

## Main results

* `AlgebraicGeometry.Space.isEmbedding_pointsMap_of_isImmersion`: the map on points of an immersion
  of algebraic spaces over `S` is a topological embedding.
* `AlgebraicGeometry.Space.isLocallyClosed_range_pointsMap_of_isImmersion`: its image is locally
  closed.

## References

* [Stacks Project, Tag 02YB](https://stacks.math.columbia.edu/tag/02YB)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Local closedness along a continuous open surjection -/

/-- A set whose preimage under a continuous open surjection is locally closed is locally closed. -/
theorem isLocallyClosed_of_isLocallyClosed_preimage {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {q : α → β} (hc : Continuous q) (ho : IsOpenMap q)
    (hsurj : Function.Surjective q) {s : Set β} (h : IsLocallyClosed (q ⁻¹' s)) :
    IsLocallyClosed s := by
  rw [isLocallyClosed_iff_isOpen_coborder] at h ⊢
  rw [← (ho.isQuotientMap hc hsurj).isCoinducing.isOpen_preimage]
  have hcob : q ⁻¹' coborder s = coborder (q ⁻¹' s) := by
    change q ⁻¹' (closure s \ s)ᶜ = (closure (q ⁻¹' s) \ q ⁻¹' s)ᶜ
    rw [Set.preimage_compl, Set.preimage_sdiff, ho.preimage_closure_eq_closure_preimage hc]
  rwa [hcob]

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Morphisms of the site -/

/-- The map on points of a morphism of the site is the map of schemes, under the homeomorphisms
`schemePointsHomeomorph`. -/
theorem pointsMap_yoneda_eq_conj {U V : BigFppfOver B S hS} (h : U ⟶ V) :
    pointsMap B S hS (yoneda.obj U) (yoneda.map h) =
      (schemePointsHomeomorph B S hS V).symm ∘
        ⇑((BigFppfOver.toScheme B S hS).map h) ∘ (schemePointsHomeomorph B S hS U) := by
  funext w
  apply (schemePointsHomeomorph B S hS V).injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  exact pointsToScheme_pointsMap_yoneda B S hS h w

/-- A morphism of the site whose map of schemes is a topological embedding is an embedding on
points. -/
theorem isEmbedding_pointsMap_yoneda {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : Topology.IsEmbedding ⇑((BigFppfOver.toScheme B S hS).map h)) :
    Topology.IsEmbedding (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) := by
  rw [pointsMap_yoneda_eq_conj]
  exact (schemePointsHomeomorph B S hS V).symm.isEmbedding.comp
    (hh.comp (schemePointsHomeomorph B S hS U).isEmbedding)

/-- The image on points of a morphism of the site is the preimage of the image of the map of
schemes. -/
theorem range_pointsMap_yoneda_eq_preimage {U V : BigFppfOver B S hS} (h : U ⟶ V) :
    Set.range (pointsMap B S hS (yoneda.obj U) (yoneda.map h)) =
      pointsToScheme B S hS V ⁻¹' Set.range ⇑((BigFppfOver.toScheme B S hS).map h) := by
  ext w
  rw [Set.mem_preimage]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨pointsToScheme B S hS U v, (pointsToScheme_pointsMap_yoneda B S hS h v).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨v, rfl⟩ := surjective_pointsToScheme B S hS U y
    refine ⟨v, (injective_pointsToScheme B S hS V) ?_⟩
    rwa [pointsToScheme_pointsMap_yoneda B S hS h v]

/-- A morphism of the site whose map of schemes has locally closed image has locally closed image on
points. -/
theorem isLocallyClosed_range_pointsMap_yoneda {U V : BigFppfOver B S hS} (h : U ⟶ V)
    (hh : IsLocallyClosed (Set.range ⇑((BigFppfOver.toScheme B S hS).map h))) :
    IsLocallyClosed (Set.range (pointsMap B S hS (yoneda.obj U) (yoneda.map h))) := by
  rw [range_pointsMap_yoneda_eq_preimage]
  exact hh.preimage (schemePointsHomeomorph B S hS V).continuous

/-! ### Immersions of algebraic spaces -/

variable {Z X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The base change of an immersion along a morphism from a scheme is an embedding on points. -/
private theorem isEmbedding_pointsMap_snd {U : BigFppfOver B S hS} {i : Z ⟶ X}
    (hi : IsImmersion B S hS i)
    (a : yoneda.obj U ⟶ X) :
    Topology.IsEmbedding
      (pointsMap B S hS (yoneda.obj (hi.rep.pullback a)) (yoneda.map (hi.rep.snd a))) := by
  have : _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd a)) := hi.property_snd a
  exact isEmbedding_pointsMap_yoneda B S hS _
    ((BigFppfOver.toScheme B S hS).map (hi.rep.snd a)).isEmbedding

/-- An immersion of algebraic spaces over `S` is injective on points. -/
theorem injective_pointsMap_of_isImmersion (hX : IsAlgebraicSpace B S hS X) (i : Z ⟶ X)
    (hi : IsImmersion B S hS i) :
    Function.Injective (pointsMap B S hS Z i) := by
  obtain ⟨U, a, haSurj, -⟩ := hX.exists_atlas
  intro z₁ z₂ hz
  obtain ⟨u, hu⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj
    (pointsMap B S hS Z i z₁)
  obtain ⟨p₁, hp₁f, hp₁j⟩ :=
    exists_points_of_isPullback B S hS (hi.rep.isPullback a) z₁ u hu.symm
  obtain ⟨p₂, hp₂f, hp₂j⟩ :=
    exists_points_of_isPullback B S hS (hi.rep.isPullback a) z₂ u (hu.trans hz).symm
  rw [← hp₁f, ← hp₂f, (isEmbedding_pointsMap_snd B S hS hi a).injective
    (hp₁j.trans hp₂j.symm)]

/-- An immersion of algebraic spaces over `S` is inducing on points. -/
theorem isInducing_pointsMap_of_isImmersion (hX : IsAlgebraicSpace B S hS X) (i : Z ⟶ X)
    (hi : IsImmersion B S hS i) :
    Topology.IsInducing (pointsMap B S hS Z i) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  refine (Topology.isInducing_iff _).mpr (le_antisymm
    (continuous_iff_le_induced.mp (continuous_pointsMap B S hS i))
    (TopologicalSpace.le_def.mpr fun W hW ↦ isOpen_induced_iff.mpr ?_))
  obtain ⟨O, hO, hOeq⟩ := (isEmbedding_pointsMap_snd B S hS hi a).isInducing.isOpen_iff.mp
    (hW.preimage (continuous_pointsMap B S hS (hi.rep.fst a)))
  refine ⟨pointsMap B S hS (yoneda.obj U) a '' O,
    isOpenMap_pointsMap_of_presheafEtale B S hS a haEtale O hO, ?_⟩
  apply Set.eq_of_subset_of_subset
  · rintro z ⟨o, hoO, hoz⟩
    obtain ⟨p, hpf, hpj⟩ :=
      exists_points_of_isPullback B S hS (hi.rep.isPullback a) z o hoz.symm
    have hpW : p ∈ pointsMap B S hS (yoneda.obj (hi.rep.pullback a)) (hi.rep.fst a) ⁻¹' W := by
      rwa [← hOeq, Set.mem_preimage, hpj]
    rwa [← hpf]
  · intro z hz
    obtain ⟨p, hpf⟩ := surjective_pointsMap_of_isPullback B S hS (hi.rep.isPullback a).flip
      ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj) z
    have hpO : pointsMap B S hS (yoneda.obj (hi.rep.pullback a))
        (yoneda.map (hi.rep.snd a)) p ∈ O := by
      rwa [← Set.mem_preimage, hOeq, Set.mem_preimage, hpf]
    refine ⟨_, hpO, ?_⟩
    rw [← hpf]
    exact (pointsMap_apply_comm B S hS (hi.rep.isPullback a).w p).symm

/-- An immersion of algebraic spaces over `S` is a topological embedding on points. -/
@[stacks 0ABJ "homeomorphism onto the image"]
theorem isEmbedding_pointsMap_of_isImmersion (hX : IsAlgebraicSpace B S hS X) (i : Z ⟶ X)
    (hi : IsImmersion B S hS i) :
    Topology.IsEmbedding (pointsMap B S hS Z i) :=
  ⟨isInducing_pointsMap_of_isImmersion B S hS hX i hi,
    injective_pointsMap_of_isImmersion B S hS hX i hi⟩

/-- The image on points of an immersion of algebraic spaces over `S` is locally closed. -/
@[stacks 0ABJ "locally closed image"]
theorem isLocallyClosed_range_pointsMap_of_isImmersion (hX : IsAlgebraicSpace B S hS X)
    (i : Z ⟶ X) (hi : IsImmersion B S hS i) :
    IsLocallyClosed (Set.range (pointsMap B S hS Z i)) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  have : _root_.AlgebraicGeometry.IsImmersion
      ((BigFppfOver.toScheme B S hS).map (hi.rep.snd a)) := hi.property_snd a
  refine isLocallyClosed_of_isLocallyClosed_preimage (continuous_pointsMap B S hS a)
    (isOpenMap_pointsMap_of_presheafEtale B S hS a haEtale)
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj) ?_
  rw [preimage_range_pointsMap_eq_range_pointsMap_snd B S hS hi.rep a]
  exact isLocallyClosed_range_pointsMap_yoneda B S hS (hi.rep.snd a)
    _root_.AlgebraicGeometry.IsImmersion.isLocallyClosed_range

add_to_stacks 04CD AlgebraicGeometry.Space.isEmbedding_pointsMap_of_isImmersion
add_to_stacks 04CD AlgebraicGeometry.Space.isLocallyClosed_range_pointsMap_of_isImmersion

end AlgebraicGeometry.Space

end
