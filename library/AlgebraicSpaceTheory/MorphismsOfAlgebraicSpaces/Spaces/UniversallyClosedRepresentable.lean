/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UniversallyClosedRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import SchemeTheory.TopologiesOnSchemes.Size.UniversallyClosedCutoff

/-!
# Universally closed representable morphisms

A representable morphism of algebraic spaces is universally closed if and only if its represented
base changes are universally closed morphisms of schemes.

## Main results

* `AlgebraicGeometry.Space.presheaf_universallyClosed_iff`: a representable morphism is universally
  closed if and only if its base changes to schemes are ([Stacks, Tag 03XD]).
* `AlgebraicGeometry.Space.isClosedMap_of_isOpenMap_family_cartesian`: a map is closed if it is
  closed after base change to a jointly surjective family of open maps.

## References

* [Stacks Project, Tag 03HI](https://stacks.math.columbia.edu/tag/03HI)
* [Stacks Project, Tag 03XD](https://stacks.math.columbia.edu/tag/03XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- Let `v i : V i → C` be open maps whose images cover `C`, and let `q (p i d) = v i (r i d)` be
commutative squares with `D i → A ×_C V i` surjective. If every `r i : D i → V i` is closed, then `q
: A → C` is closed. -/
theorem isClosedMap_of_isOpenMap_family_cartesian
    {A C : Type*} [TopologicalSpace A] [TopologicalSpace C] {I : Type*}
    {D : I → Type*} {V : I → Type*} [∀ i, TopologicalSpace (D i)]
    [∀ i, TopologicalSpace (V i)] (q : A → C) (p : ∀ i, D i → A) (r : ∀ i, D i → V i)
    (v : ∀ i, V i → C) (hcomm : ∀ i d, q (p i d) = v i (r i d))
    (hcart : ∀ i (a : A) (w : V i), q a = v i w → ∃ d, p i d = a ∧ r i d = w)
    (hp : ∀ i, Continuous (p i)) (hv : ∀ i, IsOpenMap (v i))
    (hcover : ∀ c, ∃ i w, v i w = c) (hr : ∀ i, IsClosedMap (r i)) :
    IsClosedMap q := by
  intro s hs
  rw [← isOpen_compl_iff]
  have hcompl : (q '' s)ᶜ = ⋃ i, v i '' (r i '' (p i ⁻¹' s))ᶜ := by
    refine Set.eq_of_subset_of_subset (fun c hc ↦ ?_) (fun c hc ↦ ?_)
    · obtain ⟨i, w, hwc⟩ := hcover c
      refine Set.mem_iUnion.2 ⟨i, w, ?_, hwc⟩
      rintro ⟨d, hd, hrd⟩
      exact hc ⟨p i d, hd, by rw [hcomm i d, hrd, hwc]⟩
    · obtain ⟨i, w, hw, hwc⟩ := Set.mem_iUnion.1 hc
      rintro ⟨a, ha, hqa⟩
      obtain ⟨d, hpd, hrd⟩ := hcart i a w (hqa.trans hwc.symm)
      exact hw ⟨d, by rwa [Set.mem_preimage, hpd], hrd⟩
  rw [hcompl]
  exact isOpen_iUnion fun i ↦ hv i _ (hr i _ (hs.preimage (hp i))).isOpen_compl

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `f` be representable and universally closed. The base change of a represented base change of
`f` along a morphism `k` of the site is a closed map. -/
private theorem isClosedMap_pullback_snd_map {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f)
    (h : UniversallyClosed B S hS f) {U V W : BigFppfOver B S hS} {g : yoneda.obj U ⟶ Y}
    {fst : yoneda.obj V ⟶ X} {snd : V ⟶ U} (sq : IsPullback fst (yoneda.map snd) f g)
    (k : W ⟶ U) :
    IsClosedMap (pullback.snd ((BigFppfOver.toScheme B S hS).map snd)
      ((BigFppfOver.toScheme B S hS).map k)) := by
  let g' := yoneda.map k ≫ g
  let l : yoneda.obj (hf.pullback g') ⟶ yoneda.obj V :=
    sq.lift (hf.fst g') (yoneda.map (hf.snd g') ≫ yoneda.map k) (by
      rw [(hf.isPullback g').w, Category.assoc])
  have hl : IsPullback l (yoneda.map (hf.snd g')) (yoneda.map snd) (yoneda.map k) :=
    IsPullback.of_right (by rw [sq.lift_fst]; exact hf.isPullback g') (sq.lift_snd _ _ _) sq
  have hl' : IsPullback (yoneda.preimage l) (hf.snd g') snd k :=
    IsPullback.of_map_of_faithful yoneda (by rwa [yoneda.map_preimage])
  rw [← (hl'.map (BigFppfOver.toScheme B S hS)).isoIsPullback_inv_snd _ _
    (IsPullback.of_hasPullback _ _)]
  exact (isClosedMap_map_relativelyRepresentable_snd B S hS hf g'
    (h _ (isAlgebraicSpace_yoneda B S hS W) _)).comp (Scheme.Hom.isClosedMap _)

/-- **Stacks 03XD**, one implication. The represented base changes of a universally closed
representable morphism are universally closed morphisms of schemes. -/
theorem presheaf_universallyClosed_of_universallyClosed {f : X ⟶ Y}
    (hf : yoneda.relativelyRepresentable f) (h : UniversallyClosed B S hS f) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.UniversallyClosed.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f := by
  refine ⟨hf, fun U V g fst snd sq ↦ ?_⟩
  refine universallyClosed_of_bounded_closed_baseChanges B _ V.left.property U.left.property
    fun W hW k ↦ ?_
  let m : B.obj hW ⟶ U.left := B.inclusion.preimage k
  have hm : (BigFppfOver.toScheme B S hS).map (Over.homMk m : Over.mk (m ≫ U.hom) ⟶ U) = k :=
    B.inclusion.map_preimage (X := B.obj hW) (Y := U.left) k
  rw [← hm]
  exact isClosedMap_pullback_snd_map B S hS hf h sq _

/-- **Stacks 03XD**, the other implication. A morphism whose represented base changes are
universally closed morphisms of schemes is universally closed. -/
theorem universallyClosed_of_presheaf_universallyClosed {f : X ⟶ Y}
    (h : (MorphismProperty.inverseImage
      (@AlgebraicGeometry.UniversallyClosed.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f) :
    UniversallyClosed B S hS f :=
  fun _ _ g ↦ isClosedMap_pointsMap_pullback_fst_of_presheafIsClosedMap B S hS f
    (MorphismProperty.relative_monotone (MorphismProperty.monotone_inverseImage _
      fun _ _ p (_ : AlgebraicGeometry.UniversallyClosed p) ↦ p.isClosedMap) _ h) g

/-- **Stacks 03XD.** A representable morphism is universally closed if and only if its represented
base changes are universally closed morphisms of schemes. -/
@[stacks 03XD]
theorem presheaf_universallyClosed_iff {f : X ⟶ Y} (hf : yoneda.relativelyRepresentable f) :
    (MorphismProperty.inverseImage
      (@AlgebraicGeometry.UniversallyClosed.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf f ↔ UniversallyClosed B S hS f :=
  ⟨universallyClosed_of_presheaf_universallyClosed B S hS,
    presheaf_universallyClosed_of_universallyClosed B S hS hf⟩

end AlgebraicGeometry.Space

end
