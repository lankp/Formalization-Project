/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AdmissibleBlowupDominating.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSummands
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierDivisorSumPullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFinality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImagePoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Basic
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupComposite
import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.EtalePullbackComponents
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupDivisorPullback
import SchemeTheory.MoreOnFlatness.BlowingUp.FiniteTypeIdealSheaf
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyPrincipalComplement
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# A common dominating admissible blowup of an algebraic space

Let `S` be a scheme, let `X` be a quasi-compact and quasi-separated algebraic space over `S`, let
`U ⊆ X` be a quasi-compact open subspace and let `b i : X i ⟶ X` be finitely many `U`-admissible
blowups.  Stacks 086E asserts that there is a `U`-admissible blowup `b : X' ⟶ X` such that (a) `b`
factors as `X' ⟶ X i ⟶ X` for every `i`, and (b) each factor morphism `X' ⟶ X i` is itself an
admissible blowup.

The dominating blowup is the blowup of `X` in the **sum** of the centres — the closed subspace cut
out by the product of their defining ideals, Stacks 083U,
`AlgebraicGeometry.Space.sumClosedSubspaces` — iterated over the family by
`AlgebraicGeometry.Space.sumClosedSubspacesList`.  Its existence is Stacks 085Q together with the
universal property of Stacks 085U, `AlgebraicGeometry.Space.isBlowupAlong_blowUpAlongHom'`.

## Main results

* `AlgebraicGeometry.Space.exists_isAdmissibleBlowup_factoring` is **clause (a)** of Stacks 086E.

## What this file has to supply about the sum

Three facts about `AlgebraicGeometry.Space.sumClosedSubspaces` which the development did not have
and which the admissibility of the dominating blowup needs; all three are read off the étale
scheme chart on which the sum is formed, where the sum is cut out by the product of the two chart
ideal sheaves (`AlgebraicGeometry.Space.chartKer_sumClosedSubspaces`).

* `AlgebraicGeometry.Space.isFinitePresentation_ι_sumClosedSubspaces`: the inclusion of a sum of
  two finitely presented closed subspaces is of finite presentation.  Finite presentation of a
  closed immersion is finite generation of the chart ideal over the affine opens of a surjective
  étale chart, Stacks 084Q in the unconditional form
  `AlgebraicGeometry.Space.isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart`, and a product
  of finite type ideal sheaves is of finite type.
* `AlgebraicGeometry.Space.subspacePointSet_sumClosedSubspaces`: the point set of a sum is the
  union of the point sets.  The support of a product of quasi-coherent ideal sheaves is the union
  of the supports, and the chart is surjective on points.
* `AlgebraicGeometry.Space.sumClosedSubspaces_comm` and
  `AlgebraicGeometry.Space.sumClosedSubspaces_assoc`: the sum is commutative and associative,
  because the product of chart ideal sheaves is.  With them every member of the family is a left
  summand of the sum, `AlgebraicGeometry.Space.exists_eq_sumClosedSubspaces_of_mem`, which is how
  clause (b) names the complementary centre.

## The empty family

For the empty family the dominating blowup is the identity of `X`, which is the blowup in the
**empty closed subspace** `AlgebraicGeometry.Space.emptyClosedSubspace`: a closed subspace with no
points is cut out on every chart by the unit ideal, so its inclusion is of finite presentation
(`AlgebraicGeometry.Space.isFinitePresentation_ι_emptyClosedSubspace`), it is disjoint from every
open subspace, and its inverse image along any morphism is an effective Cartier divisor, which
makes the identity final in the category of Stacks 085U.

## References

* [Stacks Project, Tag 086E](https://stacks.math.columbia.edu/tag/086E)
* [Stacks Project, Tag 086B](https://stacks.math.columbia.edu/tag/086B)
* [Stacks Project, Tag 085Y](https://stacks.math.columbia.edu/tag/085Y)
* [Stacks Project, Tag 085X](https://stacks.math.columbia.edu/tag/085X)
* [Stacks Project, Tag 085U](https://stacks.math.columbia.edu/tag/085U)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
* [Stacks Project, Tag 083W](https://stacks.math.columbia.edu/tag/083W)
* [Stacks Project, Tag 083U](https://stacks.math.columbia.edu/tag/083U)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Finite presentation of the inclusion of a closed subspace, read as finite generation of the
chart ideal sheaf on the atlas chart over the affine opens there. -/
theorem isFinitePresentation_ι_iff_fg_chartKer (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    IsFinitePresentation B S hS Z.1.ι ↔
      ∀ A : ((BigFppfOver.toScheme B S hS).obj (atlasObj B S hS X)).affineOpens,
        ((chartKer B S hS X Z (atlasHom B S hS X)).ideal A).FG :=
  isFinitePresentation_iff_fg_ker_of_surjectiveEtaleChart B S hS
    (Z := ⟨Z.1.toFunctor, Z.2.1⟩) (X := X) (ObjectProperty.homMk Z.1.ι) Z.2.2
    (atlasHom_etale B S hS X) (atlasHom_surjective B S hS X)

/-- **The inclusion of a sum of two finitely presented closed subspaces is of finite
presentation.** -/
theorem isFinitePresentation_ι_sumClosedSubspaces (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h₁ : IsFinitePresentation B S hS D₁.1.ι)
    (h₂ : IsFinitePresentation B S hS D₂.1.ι) :
    IsFinitePresentation B S hS (sumClosedSubspaces B S hS X D₁ D₂).1.ι := by
  rw [isFinitePresentation_ι_iff_fg_chartKer, chartKer_sumClosedSubspaces]
  exact Scheme.IdealSheafData.IsFiniteType.mul
    ((isFinitePresentation_ι_iff_fg_chartKer X D₁).1 h₁)
    ((isFinitePresentation_ι_iff_fg_chartKer X D₂).1 h₂)

/-- The topological range of the base change of the inclusion of a closed subspace along a
chart is the support of the chart ideal sheaf. -/
theorem range_rep_snd_eq_support_chartKer (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) {A : BigFppfOver B S hS} (q : yoneda.obj A ⟶ X.1) :
    Set.range ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd q)) =
      ((chartKer B S hS X D q).support : Set ((BigFppfOver.toScheme B S hS).obj A)) :=
  (DCAG.AffineClosedUnion.support_ker_eq_range
    ((BigFppfOver.toScheme B S hS).map (D.2.2.rep.snd q))).symm

/-- **The point set of a sum of two closed subspaces is the union of their point sets.**  On the
étale scheme chart on which the sum is formed the sum is cut out by the product of the two chart
ideal sheaves, and the support of a product of quasi-coherent ideal sheaves is the union of the
supports; the chart is surjective on points, so the identity descends to `X`. -/
theorem subspacePointSet_sumClosedSubspaces (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    subspacePointSet B S hS X.1 (sumClosedSubspaces B S hS X D₁ D₂).1 =
      subspacePointSet B S hS X.1 D₁.1 ∪ subspacePointSet B S hS X.1 D₂.1 := by
  have hsurj : Function.Surjective
      (pointsMap B S hS (yoneda.obj (atlasObj B S hS X)) (atlasHom B S hS X)) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 (atlasObj B S hS X)
      (atlasHom B S hS X)).1 (atlasHom_surjective B S hS X)
  ext p
  obtain ⟨w, rfl⟩ := hsurj p
  rw [Set.mem_union, mem_range_pointsMap_ι_iff, mem_range_pointsMap_ι_iff,
    mem_range_pointsMap_ι_iff, range_rep_snd_eq_support_chartKer,
    range_rep_snd_eq_support_chartKer, range_rep_snd_eq_support_chartKer,
    chartKer_sumClosedSubspaces, Scheme.IdealSheafData.support_mul,
    TopologicalSpace.Closeds.coe_sup, Set.mem_union]

/-- Pullback-definedness along a morphism splits off the first summand of a sum of closed
subspaces. -/
theorem isPullbackDefined_left_of_sumClosedSubspaces {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h : IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂)) :
    IsPullbackDefined B S hS f D₁ :=
  isEffectiveCartierDivisor_left_of_sumClosedSubspaces B S hS Y _ _
    (isEffectiveCartierDivisor_of_subfunctor_eq
      (congrArg Subtype.val (preimage_sumClosedSubspaces B S hS f D₁ D₂)).symm h)

/-- Pullback-definedness along a morphism splits off the second summand of a sum of closed
subspaces. -/
theorem isPullbackDefined_right_of_sumClosedSubspaces {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D₁ D₂ : ClosedSubspaces B S hS X.1)
    (h : IsPullbackDefined B S hS f (sumClosedSubspaces B S hS X D₁ D₂)) :
    IsPullbackDefined B S hS f D₂ :=
  isEffectiveCartierDivisor_right_of_sumClosedSubspaces B S hS Y _ _
    (isEffectiveCartierDivisor_of_subfunctor_eq
      (congrArg Subtype.val (preimage_sumClosedSubspaces B S hS f D₁ D₂)).symm h)

/-! ### The sum of a finite family of closed subspaces -/

/-- The sum of the closed subspaces indexed by a list, formed on top of a seed closed
subspace. -/
def sumClosedSubspacesList (X : AlgebraicSpaces B S hS) {ι : Type v}
    (Z : ι → ClosedSubspaces B S hS X.1) (Z₀ : ClosedSubspaces B S hS X.1) :
    List ι → ClosedSubspaces B S hS X.1
  | [] => Z₀
  | i :: l => sumClosedSubspaces B S hS X (Z i) (sumClosedSubspacesList X Z Z₀ l)

/-- The point set of the sum along a list is the union of the point set of the seed with those
of the listed closed subspaces; stated as the disjointness that the admissibility of a blowup in
that sum needs. -/
theorem disjoint_subspacePointSet_sumClosedSubspacesList (X : AlgebraicSpaces B S hS)
    {ι : Type v} (Z : ι → ClosedSubspaces B S hS X.1) (Z₀ : ClosedSubspaces B S hS X.1)
    (W : Set (points B S hS X.1))
    (hZ₀ : Disjoint W (subspacePointSet B S hS X.1 Z₀.1))
    (hZ : ∀ i, Disjoint W (subspacePointSet B S hS X.1 (Z i).1)) :
    ∀ l : List ι, Disjoint W (subspacePointSet B S hS X.1 (sumClosedSubspacesList X Z Z₀ l).1)
  | [] => hZ₀
  | i :: l => by
    rw [sumClosedSubspacesList, subspacePointSet_sumClosedSubspaces]
    exact (hZ i).union_right
      (disjoint_subspacePointSet_sumClosedSubspacesList X Z Z₀ W hZ₀ hZ l)

/-! ### Commutativity and associativity of the sum -/

/-- The sum of two closed subspaces is the descent of the closed subscheme cut out on the atlas
chart by the product of the two chart ideal sheaves. -/
theorem sumClosedSubspaces_val (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    (sumClosedSubspaces B S hS X D₁ D₂).1 =
      invariantSubspace B S hS (atlasHom B S hS X)
        (Subobject.mk (chartKer B S hS X D₁ (atlasHom B S hS X) *
          chartKer B S hS X D₂ (atlasHom B S hS X)).subschemeι) :=
  rfl

/-- **The sum of two closed subspaces is commutative**, Stacks 083U: it is cut out on the atlas
chart by the product of the two chart ideal sheaves, and that product is commutative. -/
theorem sumClosedSubspaces_comm (X : AlgebraicSpaces B S hS)
    (D₁ D₂ : ClosedSubspaces B S hS X.1) :
    sumClosedSubspaces B S hS X D₁ D₂ = sumClosedSubspaces B S hS X D₂ D₁ :=
  Subtype.ext (by
    rw [sumClosedSubspaces_val, sumClosedSubspaces_val,
      mul_comm (chartKer B S hS X D₂ (atlasHom B S hS X))
        (chartKer B S hS X D₁ (atlasHom B S hS X))])

/-! ### Inheritance of admissibility data along a morphism and along an isomorphism -/

/-- The inclusion of the inverse image of a finitely presented closed subspace is again of
finite presentation: it is a base change of the inclusion, Stacks 083Q. -/
theorem isFinitePresentation_ι_preimage {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (Z : ClosedSubspaces B S hS X.1) (hfp : IsFinitePresentation B S hS Z.1.ι) :
    IsFinitePresentation B S hS (Z.1.preimage f.hom).ι := by
  have hcs : IsClosedSubspace B S hS (Z.1.preimage f.hom) :=
    isClosedSubspace_preimage B S hS f.hom Z.1 X.2 Y.2 Z.2
  have hsqA : IsPullback
      (ObjectProperty.homMk (Z.1.fromPreimage f.hom) :
        (⟨(Z.1.preimage f.hom).toFunctor, hcs.1⟩ : AlgebraicSpaces B S hS) ⟶
          (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS))
      (ObjectProperty.homMk (Z.1.preimage f.hom).ι :
        (⟨(Z.1.preimage f.hom).toFunctor, hcs.1⟩ : AlgebraicSpaces B S hS) ⟶ Y)
      (ObjectProperty.homMk Z.1.ι : (⟨Z.1.toFunctor, Z.2.1⟩ : AlgebraicSpaces B S hS) ⟶ X) f :=
    IsPullback.of_map_of_faithful
      (F := ObjectProperty.ι (fun T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u =>
        IsAlgebraicSpace B S hS T)) (Subfunctor.isPullback_preimage f.hom Z.1)
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := fun ⦃F G : AlgebraicSpaces B S hS⦄ (g : F ⟶ G) ↦ IsFinitePresentation B S hS g.hom)
    hsqA hfp

/-- **Being the blowup in a closed subspace is invariant under an isomorphism of the source.**
If `f : X' ⟶ X` is the blowup of `X` in `Z` and `e : X'' ≅ X'` then `e.hom ≫ f` is too: the
inverse image of `Z` crosses the isomorphism by
`AlgebraicGeometry.Space.isPullbackDefined_of_iso_over`, and lifts through `e.hom ≫ f`
correspond to lifts through `f`. -/
theorem IsBlowupAlong.of_iso_over {X X' X'' : AlgebraicSpaces B S hS}
    {Z : ClosedSubspaces B S hS X.1} {f : X' ⟶ X} (hf : IsBlowupAlong B S hS Z f)
    (e : X'' ≅ X') : IsBlowupAlong B S hS Z (e.hom ≫ f) := by
  refine isBlowupAlong_of_existsUnique_lift
    (isPullbackDefined_of_iso_over e rfl Z hf.isPullbackDefined) fun W w hw => ?_
  obtain ⟨l, hl, hlu⟩ := hf.existsUnique_lift w hw
  refine ⟨l ≫ e.inv, ?_, fun m hm => ?_⟩
  · change (l ≫ e.inv) ≫ e.hom ≫ f = w
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact hl
  · have hm' : m ≫ e.hom ≫ f = w := hm
    have h1 : m ≫ e.hom = l := hlu (m ≫ e.hom)
      (show (m ≫ e.hom) ≫ f = w by rw [Category.assoc]; exact hm')
    rw [← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.Space

end
