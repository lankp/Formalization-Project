/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Birational/GenericBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Birational.StalkIso

/-!
# Birational morphisms over a generic point

## Main results

* `AlgebraicGeometry.isIso_pullback_snd_fromSpecStalk_of_isBirational`: the base change of a
  birational morphism to the spectrum of the local ring at a generic point of the target is an
  isomorphism.

## References

* [Stacks Project, Tag 0BAB](https://stacks.math.columbia.edu/tag/0BAB)
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry

/-- The image of `Spec 𝒪_{X,x} ⟶ X` for a generic point `x` is `x`. -/
private lemma range_fromSpecStalk_eq_singleton {X : Scheme.{u}} (x : X)
    (hx : x ∈ genericPoints X) :
    Set.range (X.fromSpecStalk x) = {x} := by
  rw [Scheme.range_fromSpecStalk]
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hz ↦ (hz.antisymm ?_).eq, by rintro rfl; exact specializes_rfl⟩
  exact specializes_iff_mem_closure.mpr (hx.2 isIrreducible_singleton.closure hz.closure_subset
    (subset_closure (Set.mem_singleton z)))

/-- The spectrum of the local ring at a generic point has only one point. -/
private lemma subsingleton_spec_stalk_of_mem_genericPoints {X : Scheme.{u}} (x : X)
    (hx : x ∈ genericPoints X) : Subsingleton (Spec (X.presheaf.stalk x)) :=
  have hc := Set.range_subset_singleton.mp (range_fromSpecStalk_eq_singleton x hx).subset
  ⟨fun a b ↦ (X.fromSpecStalk x).isEmbedding.injective
    ((congrFun hc a).trans (congrFun hc b).symm)⟩

/-- A point over a generic point `y` is a specialization of a generic point over `y`. -/
private lemma exists_generic_preimage_specializes {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (hy : y ∈ genericPoints Y) (hxy : f x = y) :
    ∃ g : X, g ∈ genericPoints X ∧ f g = y ∧ g ⤳ x := by
  obtain ⟨Z, hZ, hxZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible (closure {x})
      isIrreducible_singleton.closure
  let g : genericPoints X := genericPoints.ofComponent ⟨Z, hZ⟩
  have hgx : g.1 ⤳ x := by
    rw [specializes_iff_mem_closure, (genericPoints.isGenericPoint_ofComponent ⟨Z, hZ⟩).def]
    exact hxZ (subset_closure (Set.mem_singleton x))
  have hmem : f g.1 ∈ ({y} : Set Y) := by
    rw [← range_fromSpecStalk_eq_singleton y hy, Scheme.range_fromSpecStalk]
    simpa only [hxy, Set.mem_ofPred_eq] using hgx.map f.continuous
  exact ⟨g.1, g.2, hmem, hgx⟩

/-- If `𝒪_{Y,y} ⟶ 𝒪_{X,x}` is an isomorphism, then `f` has a section through `x` over
`Spec 𝒪_{Y,y}`. -/
private lemma exists_generic_section {X Y : Scheme.{u}} (f : X ⟶ Y)
    (x : X) (y : Y) (hxy : f x = y) [IsIso (f.stalkMap x)] :
    ∃ s : Spec (Y.presheaf.stalk y) ⟶ X,
      s ≫ f = Y.fromSpecStalk y ∧ s (closedPoint _) = x := by
  subst y
  refine ⟨Spec.map (inv (f.stalkMap x)) ≫ X.fromSpecStalk x, ?_, ?_⟩
  · rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk f (x := x), Spec.map_inv,
      IsIso.inv_hom_id_assoc]
  · change X.fromSpecStalk x ((Spec.map (inv (f.stalkMap x))) (closedPoint _)) = x
    rw [Spec_closedPoint, Scheme.fromSpecStalk_closedPoint]

/-- Let `f` be birational, `x₀` the generic point over a generic point `y`, and `p₀` a point of
`X ×_Y Spec 𝒪_{Y,y}` over `x₀`. Every point of this fibre product is a specialization of `p₀`. -/
private lemma generic_lift_point_specializes_all {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hf : IsBirational f) (y : Y) (hy : y ∈ genericPoints Y)
    (x₀ : X) (hx₀ : x₀ ∈ genericPoints X) (hx₀y : f x₀ = y)
    (p₀ z : ↑(pullback f (Y.fromSpecStalk y)))
    (hp₀ : pullback.fst f (Y.fromSpecStalk y) p₀ = x₀) : p₀ ⤳ z := by
  have hfz : f (pullback.fst f (Y.fromSpecStalk y) z) = y := by
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply,
      ← Set.mem_singleton_iff, ← range_fromSpecStalk_eq_singleton y hy]
    exact Set.mem_range_self _
  obtain ⟨x, hx, hxy, hxz⟩ := exists_generic_preimage_specializes f _ y hy hfz
  apply ((pullback.fst f _).isEmbedding.isInducing.specializes_iff).mp
  rw [hp₀, ← hf.bijOn.injOn hx hx₀ (hxy.trans hx₀y.symm)]
  exact hxz

/-- Let `P` be a scheme with one point and `𝒪_{Y,f x} ⟶ 𝒪_{X,x}` an isomorphism. A morphism `P ⟶ X`
with image `x` is determined by its composite with `f`. -/
private lemma hom_ext_of_isIso_stalkMap {X Y P : Scheme.{u}} (f : X ⟶ Y) {x : X}
    [IsIso (f.stalkMap x)] [Nonempty P] [Subsingleton P] {φ ψ : P ⟶ X} (h : φ ≫ f = ψ ≫ f)
    (hφ : ∀ z, φ z = x) (hψ : ∀ z, ψ z = x) : φ = ψ := by
  have : Subsingleton (PrimeSpectrum Γ(P, ⊤)) := P.isoSpec.inv.homeomorph.injective.subsingleton
  have : Nonempty (PrimeSpectrum Γ(P, ⊤)) := .map P.isoSpec.hom ‹_›
  have : Nontrivial Γ(P, ⊤) := PrimeSpectrum.nonempty_iff_nontrivial.mp this
  have : IsLocalRing Γ(P, ⊤) := .of_unique_max_ideal ⟨_, (Ideal.exists_maximal Γ(P, ⊤)).choose_spec,
    fun I hI ↦ congrArg PrimeSpectrum.asIdeal (Subsingleton.elim (α := PrimeSpectrum Γ(P, ⊤))
      ⟨I, hI.isPrime⟩ ⟨_, (Ideal.exists_maximal Γ(P, ⊤)).choose_spec.isPrime⟩)⟩
  rw [← cancel_epi P.isoSpec.inv]
  exact eq_of_comp_eq_of_isIso_stalkMap f (by simp only [Category.assoc, h])
    ((Scheme.Hom.comp_apply _ _ _).trans (hφ _)) ((Scheme.Hom.comp_apply _ _ _).trans (hψ _))

/-- The base change of a birational morphism to the spectrum of the local ring at a generic point of
the target is an isomorphism ([Stacks, Tag 0BAB]). -/
@[stacks 0BAB]
lemma isIso_pullback_snd_fromSpecStalk_of_isBirational
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Finite (irreducibleComponents X)] [Finite (irreducibleComponents Y)]
    (hf : IsBirational f) (y : Y) (hy : y ∈ genericPoints Y) :
    IsIso (pullback.snd f (Y.fromSpecStalk y)) := by
  let g := Y.fromSpecStalk y
  let : Subsingleton (Spec (Y.presheaf.stalk y)) :=
    subsingleton_spec_stalk_of_mem_genericPoints y hy
  obtain ⟨x₀, hx₀, hx₀y⟩ := hf.bijOn.surjOn hy
  let : IsIso (f.stalkMap x₀) := hf.isIso_stalkMap x₀ hx₀
  obtain ⟨s, hs, hsx⟩ := exists_generic_section f x₀ y hx₀y
  let p : Spec (Y.presheaf.stalk y) ⟶ pullback f g :=
    pullback.lift s (𝟙 _) (by simpa only [Category.id_comp] using hs)
  have hp : p ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd _ _ _
  have hp_fst : p ≫ pullback.fst f g = s := pullback.lift_fst _ _ _
  have hp₀ : pullback.fst f g (p (closedPoint _)) = x₀ := by
    change (p ≫ pullback.fst f g) (closedPoint _) = x₀
    rw [hp_fst, hsx]
  let : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (pullback.snd f g) p hp
  have hpoint (z : ↑(pullback f g)) : z = p (closedPoint _) := by
    obtain ⟨t, rfl⟩ : z ∈ Set.range p :=
      p.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr ⟨closedPoint _, rfl⟩)
        (specializes_iff_mem_closure.mp
          (generic_lift_point_specializes_all f hf y hy x₀ hx₀ hx₀y _ z hp₀))
    rw [Subsingleton.elim t (closedPoint _)]
  have : Subsingleton ↑(pullback f g) :=
    ⟨fun a b ↦ (hpoint a).trans (hpoint b).symm⟩
  refine ⟨p, ?_, hp⟩
  rw [← cancel_mono (pullback.fst f g), Category.assoc, hp_fst, Category.id_comp]
  have : Nonempty ↑(pullback f g) := ⟨p (closedPoint _)⟩
  refine hom_ext_of_isIso_stalkMap f (x := x₀) ?_ (fun z ↦ ?_) fun z ↦ ?_
  · rw [Category.assoc, hs, pullback.condition]
  · rw [Scheme.Hom.comp_apply, Subsingleton.elim (pullback.snd f g z) (closedPoint _), hsx]
  · rw [hpoint z, hp₀]

end AlgebraicGeometry
