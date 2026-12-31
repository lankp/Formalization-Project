/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Abelian

/-!
# Direct images of abelian sheaves along a closed immersion

## Main definitions

* `DCAG.AbelianSheaf.support`: the support of a sheaf of abelian groups: the points at which its
  stalk is not zero.
* `DCAG.ClosedImmersion.stalkPushforwardNatIso`: the stalk of `i_* F` at `i z` is that of `F` at
  `z`, if `i` induces the topology.

## Main results

* `DCAG.AbelianSheaf.support_subset_iff`: the support of `G` is contained in `S` if and only if the
  stalks outside `S` are zero.
* `DCAG.ClosedImmersion.exactFunctor_closedInclusionPushforward`: the direct image along a closed
  immersion is exact.
* `DCAG.ClosedImmersion.stalkFunctor_map_unit_comp_stalkPushforward`: the stalk at `i z` of the
  canonical morphism `G ⟶ i_* ℱ` built from the unit of `i^{-1} ⊣ i_*` followed by `i_*` of a
  morphism `α : i^{-1} G ⟶ ℱ`, composed with the comparison `(i_* ℱ)_{i z} ⟶ ℱ_z`, is the
  stalk-pullback isomorphism followed by the stalk of `α`.
* `DCAG.ClosedImmersion.essImage_closedInclusionPushforward_iff_forall_stalk_isZero`: a sheaf is a
  direct image along a closed immersion `i` if and only if its stalks outside the image of `i` are
  zero.
* `DCAG.ClosedImmersion.essImage_closedInclusionPushforward_iff_support_subset`: a sheaf is a direct
  image along a closed immersion `i` if and only if its support is contained in the image of `i`.

## References

* [Stacks Project, Tag 01AX](https://stacks.math.columbia.edu/tag/01AX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology TopCat.Presheaf

universe u

namespace DCAG.AbelianSheaf

/-- The support of a sheaf of abelian groups: the points at which its stalk is not zero. -/
def support {X : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} X) : Set X :=
  {x | ¬ IsZero (G.presheaf.stalk x)}

/-- The support of `G` is contained in `S` if and only if the stalks outside `S` are zero. -/
lemma support_subset_iff {X : TopCat.{u}} (G : TopCat.Sheaf AddCommGrpCat.{u} X) (S : Set X) :
    support G ⊆ S ↔ ∀ x : X, x ∉ S → IsZero (G.presheaf.stalk x) := by
  constructor
  · exact fun h x hx ↦ not_not.mp fun hz ↦ hx (h hz)
  · intro h x hx
    by_contra hxS
    exact hx (h x hxS)

end DCAG.AbelianSheaf

namespace DCAG.ClosedImmersion

variable {Z X : TopCat.{u}} (i : Z ⟶ X)

/-! ### Stalks of `i_*` over the image -/

/-- The stalk of `i_* F` at `i z` is that of `F` at `z`, if `i` induces the topology. -/
noncomputable def stalkPushforwardNatIso (hi : IsInducing i.hom) (z : Z) :
    closedInclusionPushforward Z X i ⋙
        TopCat.Sheaf.forget AddCommGrpCat.{u} X ⋙ stalkFunctor AddCommGrpCat.{u} (i.hom z) ≅
      TopCat.Sheaf.forget AddCommGrpCat.{u} Z ⋙ stalkFunctor AddCommGrpCat.{u} z :=
  NatIso.ofComponents
    (fun 𝒜 ↦ @asIso _ _ _ _ (stalkPushforward AddCommGrpCat.{u} i 𝒜.1 z)
      (stalkPushforward.stalkPushforward_iso_of_isInducing (C := AddCommGrpCat.{u}) hi 𝒜.1 z))
    (fun {_ _} φ ↦ DCAG.ClosedImmersion.stalkPushforward_naturality i φ.hom z)

/-! ### Exactness -/

/-- The direct image is an additive functor. -/
instance additive_closedInclusionPushforward :
    (closedInclusionPushforward Z X i).Additive where
  map_add := by intros; rfl

/-- The direct image along a closed immersion is exact. -/
@[stacks 01AX "exactness"]
theorem exactFunctor_closedInclusionPushforward (hi : IsClosedEmbedding i.hom) :
    exactFunctor (TopCat.Sheaf AddCommGrpCat.{u} Z) (TopCat.Sheaf AddCommGrpCat.{u} X)
      (closedInclusionPushforward Z X i) := by
  refine ((Functor.exact_tfae (closedInclusionPushforward Z X i)).out 2 4).mp ?_
  intro S hS
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x
  by_cases hx : x ∈ Set.range i.hom
  · obtain ⟨z, rfl⟩ := hx
    exact ShortComplex.exact_of_iso
      (ShortComplex.mapNatIso S (stalkPushforwardNatIso i hi.isInducing z)).symm
      ((TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS z)
  · exact ShortComplex.exact_of_isZero_X₂ _
      (closedInclusion_pushforward_stalk_isZero_of_not_mem_range Z X i hi S.X₂ x hx)

/-! ### The essential image -/

attribute [local implicit_reducible] TopCat.Presheaf.stalk TopCat.Presheaf.stalkFunctor in
/-- On stalks at `i z`, the morphism `G ⟶ i_* ℱ` of `α : i⁻¹ G ⟶ ℱ` is `α` at `z`. -/
theorem stalkFunctor_map_unit_comp_stalkPushforward (G : X.Presheaf AddCommGrpCat.{u})
    {ℱ : Z.Presheaf AddCommGrpCat.{u}}
    (α : (TopCat.Presheaf.pullback AddCommGrpCat.{u} i).obj G ⟶ ℱ) (z : Z) :
    (stalkFunctor AddCommGrpCat.{u} (i.hom z)).map
        ((TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G ≫
          (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map α) ≫
        ℱ.stalkPushforward AddCommGrpCat.{u} i z =
      (TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} i G z).hom ≫
        (stalkFunctor AddCommGrpCat.{u} z).map α := by
  rw [Functor.map_comp_assoc, DCAG.ClosedImmersion.stalkPushforward_naturality,
    ← Category.assoc]
  rfl

/-- A sheaf is a direct image along a closed immersion `i` if and only if its stalks outside the
image of `i` are zero. -/
@[stacks 01AX "essential image", ega "0 4.2.5" "Ψ_*M is zero outside X"]
theorem essImage_closedInclusionPushforward_iff_forall_stalk_isZero
    (hi : IsClosedEmbedding i.hom) (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (closedInclusionPushforward Z X i).essImage G ↔
      ∀ x : X, x ∉ Set.range i.hom → IsZero (G.presheaf.stalk x) := by
  refine ⟨closedInclusion_pushforward_essImage_stalk_isZero Z X i hi G, fun hG ↦ ?_⟩
  set P := (TopCat.Presheaf.pullback AddCommGrpCat.{u} i).obj G.presheaf with hP
  set ℱ : TopCat.Sheaf AddCommGrpCat.{u} Z :=
    (presheafToSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{u}).obj P with hℱ
  set α := CategoryTheory.toSheafify (Opens.grothendieckTopology Z) P with hα
  set η : G ⟶ (closedInclusionPushforward Z X i).obj ℱ :=
    ⟨(TopCat.Presheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} i).unit.app G.presheaf ≫
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).map α⟩ with hη
  have hiso : IsIso η := by
    rw [TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso]
    intro x
    by_cases hx : x ∈ Set.range i.hom
    · obtain ⟨z, rfl⟩ := hx
      have hs : IsIso (ℱ.presheaf.stalkPushforward AddCommGrpCat.{u} i z) :=
        inferInstanceAs (IsIso ((stalkPushforwardNatIso i hi.isInducing z).hom.app ℱ))
      have hα' : IsIso ((stalkFunctor AddCommGrpCat.{u} z).map α) :=
        TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso z AddCommGrpCat.{u} P
      refine @IsIso.of_isIso_comp_right _ _ _ _ _
        ((stalkFunctor AddCommGrpCat.{u} (i.hom z)).map η.hom)
        (ℱ.presheaf.stalkPushforward AddCommGrpCat.{u} i z) hs ?_
      have : IsIso ((TopCat.Presheaf.stalkPullbackIso AddCommGrpCat.{u} i G.presheaf z).hom ≫
          (stalkFunctor AddCommGrpCat.{u} z).map α) := IsIso.comp_isIso' inferInstance hα'
      exact (stalkFunctor_map_unit_comp_stalkPushforward i G.presheaf α z).symm ▸ this
    · exact (hG x hx).isIso
        (closedInclusion_pushforward_stalk_isZero_of_not_mem_range Z X i hi ℱ x hx) _
  exact ⟨ℱ, ⟨(asIso η).symm⟩⟩

/-- A sheaf is a direct image along a closed immersion `i` if and only if its support is contained
in the image of `i`. -/
@[stacks 01AX "essential image, in terms of the support", ega "0 4.2.5" "Ψ_*M is zero outside X"]
theorem essImage_closedInclusionPushforward_iff_support_subset
    (hi : IsClosedEmbedding i.hom) (G : TopCat.Sheaf AddCommGrpCat.{u} X) :
    (closedInclusionPushforward Z X i).essImage G ↔
      DCAG.AbelianSheaf.support G ⊆ Set.range i.hom :=
  (essImage_closedInclusionPushforward_iff_forall_stalk_isZero i hi G).trans
    (DCAG.AbelianSheaf.support_subset_iff G _).symm

/-! ### The remaining clauses of the tag

Full faithfulness of `i_*` and the fact that `i^{-1}` is a left inverse to it are already in
the library, proved for an arbitrary *inducing* map and an arbitrary value category; a closed
embedding is inducing, so they cover this tag. They are registered against it here. -/

add_to_stacks 01AX "fully faithful: faithfulness" closedInclusion_pushforward_faithful
add_to_stacks 01AX "fully faithful: fullness" closedInclusion_pushforward_full
end DCAG.ClosedImmersion

end
