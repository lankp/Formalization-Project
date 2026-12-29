/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedSubspaceApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FactorThroughClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# A closed subspace as the inverse limit of a directed family of closed subspaces

Let `Y` be an algebraic space over a scheme `S` contained in a big fppf site `B`, and let
`X ⊆ Y` be a closed subspace.  Stacks 0A0U writes `X` as a directed inverse limit of closed
subspaces of `Y` which are of finite presentation over `Y`.  This file proves the geometric
assertion that statement rests on — **a directed family of closed subspaces of `Y` whose
chartwise ideal sheaves have supremum the chartwise ideal sheaf of `X` has `X` as its inverse
limit**, with closed immersions for the transition morphisms of the system and for the
projections out of `X` — and then produces the family itself from a monotone family of invariant
sheaves of ideals on one surjective étale scheme chart of `Y`, which is Stacks 0829 for the
ideal sheaf of `X` read on that chart.

The *chartwise ideal sheaf* `AlgebraicGeometry.Space.etaleChartKer` of a closed subspace `Z ⊆ Y`
at an étale scheme chart `U` of `Y` is the ideal sheaf on the scheme `U` of the closed
immersion of schemes `Z ×_Y U ⟶ U`.  A sheaf of ideals on a chart is *invariant* when its two
inverse images along the two legs of the relation `R = U ×_Y U` agree; that is the condition
under which it cuts out a closed subspace of `Y` rather than merely of the chart.

## Main definitions

* `AlgebraicGeometry.Space.etaleChartKer` is the ideal sheaf cut out on an étale scheme chart of
  `Y` by a closed subspace of `Y`.
* `AlgebraicGeometry.Space.closedSubspaceDiagram` is the inverse system of an antitone family
  of subfunctors, and `AlgebraicGeometry.Space.closedSubspaceCone` the cone over it whose
  vertex is a subfunctor contained in every member.
* `AlgebraicGeometry.Space.ClosedSubspaceApproximation` is the conclusion of Stacks 0A0U as
  data — a directed family of closed subspaces of `Y`, each of finite presentation over `Y`,
  with `X` as its inverse limit — and
  `AlgebraicGeometry.Space.HasClosedSubspaceApproximation` the corresponding proposition.
* `AlgebraicGeometry.Space.chartOfSurjectiveEtale` is a surjective étale morphism out of a
  representable object, read as an object of the small étale site of `Y`.
* `AlgebraicGeometry.Space.invariantStage` is the closed subspace of `Y` cut out by one member
  of a family of invariant sheaves of ideals on such a chart, and
  `AlgebraicGeometry.Space.closedSubspaceApproximationOfInvariantIdeals` the approximation of
  `X` those subspaces form.

## Main results

* `AlgebraicGeometry.Space.isLimitClosedSubspaceCone`: the cone over an antitone family of
  subfunctors with vertex their intersection is a limiting cone, for a directed index with a
  chosen element.
* `AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceDiagram_map` and
  `AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceCone_π`: the transition morphisms of
  the system and the projections out of its limit are closed immersions, because the inclusion
  of a closed subspace of `Y` into a larger subfunctor of `Y` is one.
* `AlgebraicGeometry.Space.le_of_etaleChartKer_le_of_chart`,
  `AlgebraicGeometry.Space.iInf_le_of_etaleChartKer_le_iSup_of_chart` and
  `AlgebraicGeometry.Space.subfunctor_eq_iInf_of_etaleChartKer_eq_iSup_of_chart`: the same
  comparisons of closed subspaces, tested at a single *surjective* étale chart instead of at
  every chart.

## Implementation notes

The index is an arbitrary directed preorder together with a *chosen element*, exactly as in
Situation 084R, `AlgebraicGeometry.Space.LimitSituation`.  The chosen element is what the
limiting cone is built from — the mediating morphism out of an arbitrary cone is the morphism
to `Y` that its leg at that index induces — and taking it as an argument rather than as a
`Nonempty` instance keeps the construction choice-free.  Directedness is used only to know
that all the legs of a cone induce the *same* morphism to `Y`; the identification of `X` with
the intersection of the family needs neither directedness nor a chosen index.

`AlgebraicGeometry.Space.closedSubspaceDiagram` and
`AlgebraicGeometry.Space.closedSubspaceCone` are reducible, so that the structure projections
of the diagram and of the cone agree syntactically with `CategoryTheory.Subfunctor.homOfLe`;
the rewriting in the proofs of the limit properties is by `CategoryTheory.Subfunctor.homOfLe_ι`
and goes through only at that transparency.

The approximating family is the hypothesis of
`AlgebraicGeometry.Space.hasClosedSubspaceApproximation_of_invariantIdeals`, and it is the one
step of the source's proof that this tree cannot yet take.  The source produces it from the
ideal sheaf `𝓘 ⊆ 𝒪_Y` cutting out `X`: Stacks 0829 writes `𝓘` as the filtered colimit of its
finite type quasi-coherent submodules `𝓘_i`, Stacks 03MB turns each `𝓘_i` into a closed subspace
`V(𝓘_i)`, and Stacks 084Q makes each `V(𝓘_i) ⟶ Y` of finite presentation.  Of those three the
second is available — `AlgebraicGeometry.Space.isClosedSubspace_invariantSubspace_subschemeι`
cuts out a closed subspace from an invariant sheaf of ideals on a chart, and
`AlgebraicGeometry.Space.exists_definingIdealSheaf_eq_of_isCartesianOnAffineCharts` does it for
a sheaf of ideals on the small étale site which is cartesian on affine charts — and it is what
the hypothesis is phrased through.  The other two are not: Stacks 0829, in
`LimitsOfAlgebraicSpaces/Spaces/FiniteTypeQuasicoherentSubobjects.lean`, carries the
forward implication of Descent, Proposition 03DX(2) at the small étale site, the cokernel clause
of Stacks 03M1 and Stacks 07V9 as named hypotheses, and Stacks 084Q, in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/ClosedImmersionFinitePresentation.lean`,
reads
finite presentation of a closed immersion off one surjective étale chart.

Phrasing the hypothesis in sheaves of ideals on a *scheme* chart, rather than as a filtered
colimit of modules on the small étale site of `Y`, is also what keeps the derivation
unconditional.  The two statements of Stacks 03MB it consumes,
`AlgebraicGeometry.Space.mem_obj_iff_ker_le` and
`AlgebraicGeometry.Space.etaleChartKer_invariantSubspace_subschemeι`, are both about ideal sheaves
of schemes, so no comparison of quasi-coherence on the small étale site with quasi-coherence on
a chart enters; identifying a supremum of ideal sheaves on charts with a colimit of modules on
the small étale site is exactly that comparison, and is where the forward implication of
Descent, Proposition 03DX(2) would be needed again.

## References

* [Stacks Project, Tag 0A0U](https://stacks.math.columbia.edu/tag/0A0U)
* [Stacks Project, Tag 0829](https://stacks.math.columbia.edu/tag/0829)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
* [Stacks Project, Tag 084R](https://stacks.math.columbia.edu/tag/084R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

namespace Space

universe u v

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Chartwise ideal sheaves -/

/-- The ideal sheaf cut out on an étale scheme chart `U` of `Y` by a closed subspace `Z` of
`Y`: the ideal sheaf of the closed immersion of schemes `Z ×_Y U ⟶ U`.  This is
`AlgebraicGeometry.Space.chartKer` at the structure morphism of the chart. -/
noncomputable abbrev etaleChartKer (Y : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS Y.1) (U : SmallEtale B S hS Y.1) :
    Scheme.IdealSheafData ((BigFppfOver.toScheme B S hS).obj U.1.left) :=
  chartKer B S hS Y Z U.1.hom

/-- **Membership in a closed subspace is detected on a single surjective étale chart.** A point
`x` of `Y` lies in `X` as soon as, after every pullback to the chart `U`, the chart ideal of `X`
is contained in the ideal of the resulting point. -/
private theorem mem_obj_of_chartKer_le (Y : AlgebraicSpaces B S hS)
    (X : ClosedSubspaces B S hS Y.1) (U : SmallEtale B S hS Y.1)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) U.1.hom)
    {T : (BigFppfOver B S hS)ᵒᵖ} (x : Y.1.obj T)
    (h : ∀ {T' : BigFppfOver B S hS} (q : T' ⟶ T.unop) (k : T' ⟶ U.1.left),
      Y.1.map q.op x = U.1.hom.app (op T') k →
        ((BigFppfOver.toScheme B S hS).map (X.2.2.rep.snd U.1.hom)).ker ≤
          ((BigFppfOver.toScheme B S hS).map k).ker) :
    x ∈ X.1.obj T := by
  set τ : yoneda.obj T.unop ⟶ Y.1 := yonedaEquiv.symm x with hτ
  refine mem_obj_of_surjective_etale B S hS Y.2.isSheaf X.1 X.2.1.isSheaf
    (U.2.rep.snd τ) (hsurj.property_snd τ) (U.2.property_snd τ) _ ?_
  have hw : yoneda.map (U.2.rep.fst' τ) ≫ U.1.hom = yoneda.map (U.2.rep.snd τ) ≫ τ := by
    rw [U.2.rep.map_fst' τ]
    exact U.2.rep.w τ
  have hval : Y.1.map (U.2.rep.snd τ).op x =
      U.1.hom.app (op (U.2.rep.pullback τ)) (U.2.rep.fst' τ) := by
    rw [← yonedaEquiv_yoneda_map_comp B S hS U.1.hom (U.2.rep.fst' τ), hw,
      ← yonedaEquiv_naturality, hτ, Equiv.apply_symm_apply]
  rw [hval, mem_obj_iff_ker_le]
  exact h _ _ hval

/-! ### The inverse system of an antitone family of subfunctors -/

variable {ι : Type v} [Preorder ι] {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The inverse system of an antitone family of subfunctors of `Y`, indexed by the opposite of
the index preorder, with the inclusions as its transition morphisms. -/
abbrev closedSubspaceDiagram (Z : ι → Subfunctor Y) (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i) :
    ιᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  obj i := (Z i.unop).toFunctor
  map f := Subfunctor.homOfLe (hZ (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cone over the inverse system of an antitone family of subfunctors whose vertex is a
subfunctor contained in every member, with the inclusions as its projections. -/
abbrev closedSubspaceCone (Z : ι → Subfunctor Y) (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i)
    (X : Subfunctor Y) (hle : ∀ i, X ≤ Z i) :
    Cone (closedSubspaceDiagram B S hS Z hZ) where
  pt := X.toFunctor
  π :=
    { app := fun i => Subfunctor.homOfLe (hle i.unop)
      naturality := fun _ _ _ => (cancel_mono (Z _).ι).1 (by simp) }

/-- The transition morphisms of the inverse system of an antitone family of closed subspaces of
`Y` are closed immersions. -/
theorem isClosedImmersion_closedSubspaceDiagram_map (Z : ι → ClosedSubspaces B S hS Y)
    (hZ : ∀ ⦃i j : ι⦄, i ≤ j → (Z j).1 ≤ (Z i).1) {i j : ιᵒᵖ} (f : i ⟶ j) :
    IsClosedImmersion B S hS
      ((closedSubspaceDiagram B S hS (fun i => (Z i).1) hZ).map f) :=
  isClosedImmersion_homOfLe B S hS (Z i.unop) (hZ (leOfHom f.unop))

/-- **All legs of a cone over an antitone family of subfunctors induce the same morphism to the
ambient presheaf**, because the index is directed and the transition morphisms are inclusions. -/
theorem cone_π_comp_ι_eq [IsDirected ι (· ≤ ·)] (Z : ι → Subfunctor Y)
    (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i) (c : Cone (closedSubspaceDiagram B S hS Z hZ))
    (i j : ι) :
    c.π.app (op i) ≫ (Z i).ι = c.π.app (op j) ≫ (Z j).ι := by
  have key : ∀ a b : ι, a ≤ b →
      c.π.app (op a) ≫ (Z a).ι = c.π.app (op b) ≫ (Z b).ι := fun a b hab => by
    rw [← c.w (homOfLE hab).op, Category.assoc, Subfunctor.homOfLe_ι]
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  rw [key i k hik, key j k hjk]

/-- **The intersection of an antitone family of subfunctors is its inverse limit.** For a
directed index with a chosen element `i₀`, the cone of inclusions with vertex a subfunctor `X`
which is contained in every member and contains their intersection is a limiting cone. -/
def isLimitClosedSubspaceCone [IsDirected ι (· ≤ ·)] (i₀ : ι) (Z : ι → Subfunctor Y)
    (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i) (X : Subfunctor Y) (hle : ∀ i, X ≤ Z i)
    (hge : (⨅ i, Z i) ≤ X) :
    IsLimit (closedSubspaceCone B S hS Z hZ X hle) where
  lift c := Subfunctor.lift (c.π.app (op i₀) ≫ (Z i₀).ι) (by
    intro T _ hx
    obtain ⟨p, rfl⟩ := hx
    refine hge T ?_
    rw [Subfunctor.iInf_obj, Set.mem_iInter]
    intro i
    rw [cone_π_comp_ι_eq B S hS Z hZ c i₀ i]
    exact ((c.π.app (op i)).app T p).2)
  fac c i := by
    refine (cancel_mono (Z i.unop).ι).1 ?_
    rw [Category.assoc, Subfunctor.homOfLe_ι]
    exact cone_π_comp_ι_eq B S hS Z hZ c i₀ i.unop
  uniq c m hm := by
    refine (cancel_mono X.ι).1 ?_
    change m ≫ X.ι = c.π.app (op i₀) ≫ (Z i₀).ι
    rw [← hm (op i₀), Category.assoc, Subfunctor.homOfLe_ι]

/-! ### The conclusion of Stacks 0A0U as an interface -/

/-- **The conclusion of Stacks 0A0U as data.** A directed index with a chosen element, an
antitone family of closed subspaces of `Y` each of finite presentation over `Y`, and a limiting
cone exhibiting the given closed subspace `X` as their inverse limit. -/
structure ClosedSubspaceApproximation (Y : AlgebraicSpaces B S hS)
    (X : ClosedSubspaces B S hS Y.1) where
  /-- The index of the inverse system. -/
  index : Type u
  [indexPreorder : Preorder index]
  /-- A chosen index, as in Situation 084R. -/
  point : index
  [indexDirected : IsDirected index (· ≤ ·)]
  /-- The stages of the system: closed subspaces of `Y`. -/
  stage : index → ClosedSubspaces B S hS Y.1
  /-- The stages shrink as the index grows, so they form an inverse system. -/
  stage_antitone : ∀ ⦃i j : index⦄, i ≤ j → (stage j).1 ≤ (stage i).1
  /-- Every stage contains `X`. -/
  le_stage : ∀ i, X.1 ≤ (stage i).1
  /-- Every stage is a closed immersion of finite presentation into `Y`. -/
  stage_isFinitePresentation : ∀ i, IsFinitePresentation B S hS (stage i).1.ι
  /-- `X` is the inverse limit of the stages, along the inclusions. -/
  isLimit : IsLimit (closedSubspaceCone B S hS (fun i => (stage i).1) stage_antitone X.1 le_stage)

/-- **The conclusion of Stacks 0A0U as a proposition.** A closed subspace of an algebraic space
is the directed inverse limit of closed subspaces of finite presentation.  This is the
hypothesis a consumer of the unproved tag should carry. -/
abbrev HasClosedSubspaceApproximation (Y : AlgebraicSpaces B S hS)
    (X : ClosedSubspaces B S hS Y.1) : Prop :=
  Nonempty (ClosedSubspaceApproximation B S hS Y X)

/-! ### The same, tested on a single surjective étale chart -/

omit [Preorder ι] in
/-- **The intersection of a family of closed subspaces is contained in any closed subspace whose
chart ideal at a single surjective étale chart is dominated by the supremum of theirs.** This is
`AlgebraicGeometry.Space.iInf_le_of_etaleChartKer_le_iSup` with the chart given rather than taken
from `AlgebraicGeometry.IsAlgebraicSpace.exists_atlas`. -/
theorem iInf_le_of_etaleChartKer_le_iSup_of_chart (Y : AlgebraicSpaces B S hS)
    (Z : ι → ClosedSubspaces B S hS Y.1) (X : ClosedSubspaces B S hS Y.1)
    (U : SmallEtale B S hS Y.1)
    (hsurj : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) U.1.hom)
    (h : etaleChartKer B S hS Y X U ≤ ⨆ i, etaleChartKer B S hS Y (Z i) U) :
    (⨅ i, (Z i).1) ≤ X.1 := by
  intro T x hx
  rw [Subfunctor.iInf_obj, Set.mem_iInter] at hx
  exact mem_obj_of_chartKer_le B S hS Y X U hsurj x fun q k hk =>
    h.trans (iSup_le fun i => (mem_obj_iff_ker_le B S hS Y (Z i) U k).1
      (hk ▸ (Z i).1.map q.op (hx i)))

/-! ### The closed subspace cut out by an invariant ideal sheaf on a chart -/

section Invariant

variable (Y : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS} {φ : yoneda.obj V ⟶ Y.1}
  (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) φ)
  (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)

/-- The surjective étale chart of `Y` given by a surjective étale morphism out of a
representable object of the big fppf category over `S`. -/
abbrev chartOfSurjectiveEtale : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk φ, he⟩

end Invariant

end Space

end AlgebraicGeometry

end
