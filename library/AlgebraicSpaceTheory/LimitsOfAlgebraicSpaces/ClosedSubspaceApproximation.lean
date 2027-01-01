/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ClosedSubspaceApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSum
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.Schemes.IdealSheafComapMul

/-!
# A closed subspace as the inverse limit of a directed family of closed subspaces

Let `Y` be an algebraic space over `S`, contained in a big fppf site. The *chartwise ideal sheaf* of
a closed subspace `Z ⊆ Y` at an étale scheme chart `U` of `Y` is the ideal sheaf on `U` of the
closed immersion `Z ×_Y U ⟶ U`. A directed family of closed subspaces of `Y` whose chartwise ideal
sheaves have the chartwise ideal sheaf of `X` as supremum has `X` as its limit.

## Main definitions

* `AlgebraicGeometry.Space.etaleChartKer`: the ideal sheaf on an étale scheme chart `U` of `Y` of
  the closed immersion `Z ×_Y U ⟶ U`, for a closed subspace `Z` of `Y`.
* `AlgebraicGeometry.Space.closedSubspaceDiagram`: the inverse system of an antitone family of
  subfunctors of `Y`, with the inclusions as transition morphisms.
* `AlgebraicGeometry.Space.ClosedSubspaceApproximation`: an approximation of a closed subspace `X`
  of `Y`: a directed antitone family of closed subspaces of finite presentation over `Y` that
  contain `X` and have it as their limit.
* `AlgebraicGeometry.Space.chartOfSurjectiveEtale`: the étale chart of `Y` given by a surjective
  étale morphism from an object of the big fppf site.
* `AlgebraicGeometry.Space.isLimitClosedSubspaceCone`: let `Z` be a directed antitone family of
  subfunctors and `X` a subfunctor that is contained in every member and contains their
  intersection. Then the cone of inclusions with vertex `X` is a limit.

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_closedSubspaceDiagram_map`: the transition morphisms of
  the inverse system of an antitone family of closed subspaces of `Y` are closed immersions.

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

/-- The ideal sheaf on an étale scheme chart `U` of `Y` of the closed immersion `Z ×_Y U ⟶ U`, for a
closed subspace `Z` of `Y`. -/
noncomputable abbrev etaleChartKer (Y : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS Y.1) (U : SmallEtale B S hS Y.1) :
    Scheme.IdealSheafData ((BigFppfOver.toScheme B S hS).obj U.1.left) :=
  chartKer B S hS Y Z U.1.hom

/-- Let `U ⟶ Y` be a surjective étale chart. A point `x` of `Y` lies in a closed subspace `X` if the
ideal of `X` on `U` is contained in the kernel of every morphism to `U` that agrees with a pullback
of `x` in `Y`. -/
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

/-- The inverse system of an antitone family of subfunctors of `Y`, with the inclusions as
transition morphisms. -/
abbrev closedSubspaceDiagram (Z : ι → Subfunctor Y) (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i) :
    ιᵒᵖ ⥤ ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  obj i := (Z i.unop).toFunctor
  map f := Subfunctor.homOfLe (hZ (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cone of inclusions over the inverse system of an antitone family of subfunctors with vertex
a subfunctor contained in every member. -/
abbrev closedSubspaceCone (Z : ι → Subfunctor Y) (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i)
    (X : Subfunctor Y) (hle : ∀ i, X ≤ Z i) :
    Cone (closedSubspaceDiagram B S hS Z hZ) where
  pt := X.toFunctor
  π :=
    { app := fun i ↦ Subfunctor.homOfLe (hle i.unop)
      naturality := fun _ _ _ ↦ (cancel_mono (Z _).ι).1 (by simp) }

/-- The transition morphisms of the inverse system of an antitone family of closed subspaces of `Y`
are closed immersions. -/
theorem isClosedImmersion_closedSubspaceDiagram_map (Z : ι → ClosedSubspaces B S hS Y)
    (hZ : ∀ ⦃i j : ι⦄, i ≤ j → (Z j).1 ≤ (Z i).1) {i j : ιᵒᵖ} (f : i ⟶ j) :
    IsClosedImmersion B S hS
      ((closedSubspaceDiagram B S hS (fun i ↦ (Z i).1) hZ).map f) :=
  isClosedImmersion_homOfLe B S hS (Z i.unop) (hZ (leOfHom f.unop))

/-- All legs of a cone over the inverse system of a directed antitone family of subfunctors of `Y`
induce the same morphism to `Y`. -/
theorem cone_π_comp_ι_eq [IsDirected ι (· ≤ ·)] (Z : ι → Subfunctor Y)
    (hZ : ∀ ⦃i j : ι⦄, i ≤ j → Z j ≤ Z i) (c : Cone (closedSubspaceDiagram B S hS Z hZ))
    (i j : ι) :
    c.π.app (op i) ≫ (Z i).ι = c.π.app (op j) ≫ (Z j).ι := by
  have key : ∀ a b : ι, a ≤ b →
      c.π.app (op a) ≫ (Z a).ι = c.π.app (op b) ≫ (Z b).ι := fun a b hab ↦ by
    rw [← c.w (homOfLE hab).op, Category.assoc, Subfunctor.homOfLe_ι]
  obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
  rw [key i k hik, key j k hjk]

/-- Let `Z` be a directed antitone family of subfunctors and `X` a subfunctor that is contained in
every member and contains their intersection. Then the cone of inclusions with vertex `X` is a
limit. -/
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

/-! ### Approximations of a closed subspace -/

/-- An approximation of a closed subspace `X` of `Y`: a directed antitone family of closed subspaces
of finite presentation over `Y` that contain `X` and have it as their limit. -/
structure ClosedSubspaceApproximation (Y : AlgebraicSpaces B S hS)
    (X : ClosedSubspaces B S hS Y.1) where
  /-- The index of the inverse system. -/
  index : Type u
  /-- The preorder on the indices; a larger index gives a smaller or equal closed subspace. -/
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
  isLimit : IsLimit (closedSubspaceCone B S hS (fun i ↦ (stage i).1) stage_antitone X.1 le_stage)

/-- The closed subspace `X` of `Y` has an approximation by closed subspaces of finite presentation.
-/
abbrev HasClosedSubspaceApproximation (Y : AlgebraicSpaces B S hS)
    (X : ClosedSubspaces B S hS Y.1) : Prop :=
  Nonempty (ClosedSubspaceApproximation B S hS Y X)

/-! ### Closed subspaces and their ideal sheaves on a chart -/

omit [Preorder ι] in
/-- Let `U` be a surjective étale chart of `Y`. The intersection of a family of closed subspaces of
`Y` is contained in a closed subspace `X` if the ideal sheaf of `X` on `U` is contained in the
supremum of theirs. -/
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
  exact mem_obj_of_chartKer_le B S hS Y X U hsurj x fun q k hk ↦
    h.trans (iSup_le fun i ↦ (mem_obj_iff_ker_le B S hS Y (Z i) U k).1
      (hk ▸ (Z i).1.map q.op (hx i)))

/-! ### The closed subspace cut out by an invariant ideal sheaf on a chart -/

section Invariant

variable (Y : AlgebraicSpaces B S hS) {V : BigFppfOver B S hS} {φ : yoneda.obj V ⟶ Y.1}
  (hs : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS))) φ)
  (he : (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) φ)

/-- The étale chart of `Y` given by a surjective étale morphism from an object of the big fppf site.
-/
abbrev chartOfSurjectiveEtale : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk φ, he⟩

end Invariant

end Space

end AlgebraicGeometry

end
