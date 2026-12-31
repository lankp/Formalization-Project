/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IntegralSchemeCoverGraphSplitting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RangeOfMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.SmoothMonomorphismOpenImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# The graph of an étale morphism splits off the fibre product

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of algebraic spaces over a scheme `S` with `f` and
`f ≫ g` étale and `g` separated. Then the graph `Γ : X ⟶ X ×_Z Y` of `f` over `g` is an open and
closed immersion, so `X ×_Z Y` is the union of its image and an open and closed complement.

## Main results

* `AlgebraicGeometry.Space.isEtale_graph`: the graph of an étale morphism over a morphism whose
  composite with it is étale is étale.
* `AlgebraicGeometry.Space.isOpenImmersion_graph`: that graph is an open immersion.
* `AlgebraicGeometry.Space.isClopen_range_pointsMap_graph`: its point set is open and closed when
  the morphism it is taken over is separated.
* `AlgebraicGeometry.Space.exists_graphComplement_decomposition`: the splitting of `X ×_Z Y` into
  the range of the graph and a complementary open-and-closed subspace, with the range of the graph
  identified with `X`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The image of an étale morphism from an arbitrary algebraic space -/

section EtaleImage

variable {A G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The range of an open immersion of algebraic spaces over `S` is the open subspace of its set of
points (Stacks 03BZ, part (1)). -/
theorem range_eq_openSubspaceOfPoints_of_isOpenImmersion_of_isAlgebraicSpace
    (hA : IsAlgebraicSpace B S hS A) {k : A ⟶ G} (hk : IsOpenImmersion B S hS k) :
    Subfunctor.range k =
      openSubspaceOfPoints B S hS G (Set.range (pointsMap B S hS A k)) := by
  have hmono : Mono k := mono_of_isOpenImmersion B S hS k hk
  have hopen : IsOpenSubspace B S hS (Subfunctor.range k) :=
    ⟨isAlgebraicSpace_range_of_mono B S hS k hA, prop_range_ι_of_mono B S hS _ k hk⟩
  refine le_antisymm (range_le_openSubspaceOfPoints_range_pointsMap k) ?_
  refine le_of_range_pointsMap_ι_subset B S hS hopen ?_
  rw [range_pointsMap_ι_openSubspaceOfPoints, range_pointsMap_ι_range]

end EtaleImage

/-! ### The graph -/

section Graph

variable {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- For `f : X ⟶ Y` and `g : Y ⟶ Z` with `f` and `f ≫ g` étale, the graph `X ⟶ X ×_Z Y` of `f` over
`g` is étale. -/
theorem isEtale_graph (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsEtale B S hS f)
    (hfg : IsEtale B S hS (f ≫ g)) :
    IsEtale B S hS (graph B S hS f g) :=
  have hP : IsAlgebraicSpace B S hS (pullback (f ≫ g) g) :=
    isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ
  isEtale_of_isEtale_over B S hS hX hP hY (graph B S hS f g) f
    (pullback.snd (f ≫ g) g) hf
    (isEtale_pullback_snd B S hS hY hZ hX (f ≫ g) g hfg)
    (graph_comp_snd B S hS f g)

/-- For `f : X ⟶ Y` and `g : Y ⟶ Z` with `f` and `f ≫ g` étale, the graph `X ⟶ X ×_Z Y` of `f` over
`g` is an open immersion. -/
theorem isOpenImmersion_graph (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsEtale B S hS f)
    (hfg : IsEtale B S hS (f ≫ g)) :
    IsOpenImmersion B S hS (graph B S hS f g) :=
  isOpenImmersion_of_isEtale_of_mono B S hS (graph B S hS f g) hX
    (isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ)
    (isEtale_graph B S hS hX hY hZ f g hf hfg) (mono_graph B S hS f g)

/-- For `f` and `f ≫ g` étale and `g` separated, the image of the graph of `f` in the space of
points of `X ×_Z Y` is open and closed. -/
theorem isClopen_range_pointsMap_graph (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f) (hfg : IsEtale B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsClopen (Set.range (pointsMap B S hS X (graph B S hS f g))) :=
  ⟨isClosed_range_pointsMap_of_isClosedImmersion B S hS
      (isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ) (graph B S hS f g)
      (isClosedImmersion_graph_of_isSeparated B S hS f g hg),
    isOpen_range_pointsMap_of_isEtale B S hS (graph B S hS f g) hX
      (isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ)
      (isEtale_graph B S hS hX hY hZ f g hf hfg)⟩

/-- The range of the graph of an étale morphism is the open subspace cut out by its point set. -/
private theorem range_graph_eq_openSubspaceOfPoints (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f) (hfg : IsEtale B S hS (f ≫ g)) :
    Subfunctor.range (graph B S hS f g) =
      openSubspaceOfPoints B S hS (pullback (f ≫ g) g)
        (Set.range (pointsMap B S hS X (graph B S hS f g))) :=
  range_eq_openSubspaceOfPoints_of_isOpenImmersion_of_isAlgebraicSpace B S hS hX
    (isOpenImmersion_graph B S hS hX hY hZ f g hf hfg)

/-- The range of the graph of an étale morphism is an open-and-closed subspace. -/
theorem isOpenSubspace_isClosedSubspace_range_graph (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f) (hfg : IsEtale B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    IsOpenSubspace B S hS (Subfunctor.range (graph B S hS f g)) ∧
      IsClosedSubspace B S hS (Subfunctor.range (graph B S hS f g)) := by
  have hclopen := isClopen_range_pointsMap_graph B S hS hX hY hZ f g hf hfg hg
  have hP : IsAlgebraicSpace B S hS (pullback (f ≫ g) g) :=
    isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ
  have hrange := range_graph_eq_openSubspaceOfPoints B S hS hX hY hZ f g hf hfg
  rw [hrange]
  exact ⟨isOpenSubspace_openSubspaceOfPoints B S hS hP _ hclopen.2,
    isClosedSubspace_openSubspaceOfPoints B S hS hP _ hclopen.2 hclopen.1⟩

/-- For `f` and `f ≫ g` étale and `g` separated, the range of the graph of `f` in `X ×_Z Y` has a
complement `C` that is, like the range, an open and closed subspace: the two cover `X ×_Z Y`, their
intersection is empty, and their point sets are complementary. -/
theorem exists_graphComplement_decomposition (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z) (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f) (hfg : IsEtale B S hS (f ≫ g)) (hg : IsSeparated B S hS g) :
    ∃ C : Subfunctor (pullback (f ≫ g) g),
      IsOpenSubspace B S hS C ∧ IsClosedSubspace B S hS C ∧
      IsOpenSubspace B S hS (Subfunctor.range (graph B S hS f g)) ∧
      IsClosedSubspace B S hS (Subfunctor.range (graph B S hS f g)) ∧
      (C ⊔ Subfunctor.range (graph B S hS f g)).sheafify
        (BigFppfOver.topology B S hS) = ⊤ ∧
      C ⊓ Subfunctor.range (graph B S hS f g) =
        (⊥ : Subfunctor (pullback (f ≫ g) g)).sheafify (BigFppfOver.topology B S hS) ∧
      Set.range (pointsMap B S hS C.toFunctor C.ι) =
        (Set.range (pointsMap B S hS X (graph B S hS f g)))ᶜ := by
  have hclopen := isClopen_range_pointsMap_graph B S hS hX hY hZ f g hf hfg hg
  have hP : IsAlgebraicSpace B S hS (pullback (f ≫ g) g) :=
    isAlgebraicSpace_pullback B S hS (f ≫ g) g hX hY hZ
  have hrange := range_graph_eq_openSubspaceOfPoints B S hS hX hY hZ f g hf hfg
  refine ⟨openSubspaceOfPoints B S hS (pullback (f ≫ g) g)
      (Set.range (pointsMap B S hS X (graph B S hS f g)))ᶜ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpenSubspace_openSubspaceOfPoints B S hS hP _ hclopen.1.isOpen_compl
  · exact isClosedSubspace_openSubspaceOfPoints B S hS hP _ hclopen.1.isOpen_compl
      hclopen.2.isClosed_compl
  · exact (isOpenSubspace_isClosedSubspace_range_graph B S hS hX hY hZ f g hf hfg hg).1
  · exact (isOpenSubspace_isClosedSubspace_range_graph B S hS hX hY hZ f g hf hfg hg).2
  · rw [hrange]
    exact sheafify_sup_openSubspaceOfPoints_eq_top B S hS _ hclopen.2 hclopen.1
  · rw [hrange]
    exact inf_openSubspaceOfPoints_eq_sheafify_bot B S hS _
  · exact range_pointsMap_ι_openSubspaceOfPoints B S hS _

end Graph

end AlgebraicGeometry.Space
