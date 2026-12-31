/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/Abelian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Zero
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward

/-!
# The pushforward of abelian sheaves along a closed embedding

Let `i : Z ⟶ X` be a closed embedding of topological spaces.

## Main definitions

* `closedInclusionPushforward`: the functor `i_*` on sheaves of abelian groups.

## Main results

* `closedInclusion_pushforward_faithful`, `closedInclusion_pushforward_full`: `i_*` is fully
  faithful.
* `closedInclusion_pushforward_essImage_stalk_isZero`: the stalks of a sheaf in its essential
  image are zero outside the image of `i`.

## References

* [Stacks Project, Tag 00AG](https://stacks.math.columbia.edu/tag/00AG)
-/

@[expose] public section

open TopologicalSpace CategoryTheory TopCat Opposite Limits

universe u

/-- The pushforward of sheaves of abelian groups along a map `i : Z ⟶ X`. -/
def closedInclusionPushforward (Z X : TopCat.{u}) (i : Z ⟶ X) :
    TopCat.Sheaf AddCommGrpCat.{u} Z ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  TopCat.Sheaf.pushforward AddCommGrpCat i

/-- The pushforward of sheaves of abelian groups along a closed embedding is fully faithful. -/
noncomputable def closedInclusionPushforwardFullyFaithful
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom) :
    (closedInclusionPushforward Z X i).FullyFaithful :=
  ClosedImmersionSheaves.sheafPushforwardFullyFaithful (C := AddCommGrpCat.{u}) hi.isInducing

/-- The pushforward of sheaves of abelian groups along a closed embedding is faithful. -/
@[stacks 00AG]
theorem closedInclusion_pushforward_faithful
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom) :
    (closedInclusionPushforward Z X i).Faithful :=
  (closedInclusionPushforwardFullyFaithful Z X i hi).faithful

/-- The pushforward of sheaves of abelian groups along a closed embedding is full. -/
@[stacks 00AG]
theorem closedInclusion_pushforward_full
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom) :
    (closedInclusionPushforward Z X i).Full :=
  (closedInclusionPushforwardFullyFaithful Z X i hi).full

/-- Let `i : Z ⟶ X` be a closed embedding. For `x` outside the image of `i` the stalk `(i_* 𝒜)_x` is
zero. -/
@[ega "0 3.4.6" "(F)",
  ega "0 4.2.5" "Ψ_*M is zero outside X",
  ega "IV 21.9.1" "special case",
  sga "6 IX 1.1" "Support clause"]
lemma closedInclusion_pushforward_stalk_isZero_of_not_mem_range
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom)
    (𝒜 : TopCat.Sheaf AddCommGrpCat.{u} Z) (x : X)
    (hx : x ∉ Set.range i.hom) :
    IsZero (Presheaf.stalk ((closedInclusionPushforward Z X i).obj 𝒜).1 x) :=
  IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange i 𝒜.property hi x
      hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-- The isomorphism of the stalks at `x` given by an isomorphism of sheaves of abelian groups. -/
noncomputable def stalkIsoOfSheafIso
    (X : TopCat.{u}) {F G : TopCat.Sheaf AddCommGrpCat.{u} X}
    (e : F ≅ G) (x : X) :
    Presheaf.stalk F.obj x ≅ Presheaf.stalk G.obj x :=
  (Presheaf.stalkFunctor _ x).mapIso
    ((TopCat.Sheaf.forget AddCommGrpCat.{u} X).mapIso e)

/-- Let `i : Z ⟶ X` be a closed embedding. The stalks of a sheaf in the essential image of `i_*` are
zero outside the image of `i`. -/
@[stacks 00AG,
  ega "0 3.4.6" "(F)",
  ega "0 4.2.5" "Ψ_*M is zero outside X",
  ega "IV 21.9.1" "special case", sga "6 IX 1.1" "Support clause"]
theorem closedInclusion_pushforward_essImage_stalk_isZero
    (Z X : TopCat.{u}) (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i.hom)
    (G : TopCat.Sheaf AddCommGrpCat.{u} X)
    (hG : (closedInclusionPushforward Z X i).essImage G) :
    ∀ x : X, x ∉ Set.range i.hom → IsZero (Presheaf.stalk G.obj x) := by
  obtain ⟨𝒜, ⟨e⟩⟩ := hG
  intro x hx
  have h := closedInclusion_pushforward_stalk_isZero_of_not_mem_range Z X i hi 𝒜 x hx
  exact h.of_iso (stalkIsoOfSheafIso X e x).symm
