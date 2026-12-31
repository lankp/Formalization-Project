/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupIsomorphismOffCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupUniversalLift
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv

/-!
# The blowup of an algebraic space away from its centre

The blowup of an algebraic space `X` in a closed subspace `Z` is an isomorphism over `X ∖ Z`.

## Main definitions

* `AlgebraicGeometry.Space.openComplementOfClosedSubspace` is the open subspace `X ∖ Z`.

## Main results

* `AlgebraicGeometry.Space.isEffectiveCartierDivisor_of_isEmpty_points`: a closed subspace without
  points is an effective Cartier divisor.
* `AlgebraicGeometry.Space.isIso_fromPreimage_openComplement`: the statement above.

## References

* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 083C](https://stacks.math.columbia.edu/tag/083C)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Closed subspaces with no points -/

/-- A closed subspace without points is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_of_isEmpty_points (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) (h : IsEmpty (points B S hS D.1.toFunctor)) :
    IsEffectiveCartierDivisor B S hS X D :=
  isEffectiveCartierDivisor_of_hasAffinePrincipalEtaleNeighborhoods B S hS X D
    fun x ↦ (h.false x).elim

/-- The inverse image of a subspace along a morphism whose image is disjoint from it has no
points. -/
theorem isEmpty_points_preimage_of_disjoint_range {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : G ⟶ F) (Z : Subfunctor F)
    (hdisj : Disjoint (Set.range (pointsMap B S hS G f))
      (Set.range (pointsMap B S hS Z.toFunctor Z.ι))) :
    IsEmpty (points B S hS (Z.preimage f).toFunctor) := by
  refine ⟨fun x ↦ ?_⟩
  have hp := congrArg (fun k ↦ pointsMap B S hS (Z.preimage f).toFunctor k x)
    (CategoryTheory.Subfunctor.isPullback_preimage f Z).w
  rw [pointsMap_comp_apply, pointsMap_comp_apply] at hp
  exact Set.disjoint_left.mp hdisj ⟨_, rfl⟩ ⟨_, hp⟩

/-- The inverse image of a subspace `Z` along a morphism that factors through a subspace disjoint
from `Z` has no points. -/
theorem isEmpty_points_preimage_of_disjoint {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Z U : Subfunctor F)
    (hdisj : Disjoint (subspacePointSet B S hS F Z) (subspacePointSet B S hS F U))
    (f : G ⟶ F) (k : G ⟶ U.toFunctor) (hk : k ≫ U.ι = f) :
    IsEmpty (points B S hS (Z.preimage f).toFunctor) := by
  refine isEmpty_points_preimage_of_disjoint_range B S hS f Z (hdisj.symm.mono_left ?_)
  rintro _ ⟨x, rfl⟩
  exact ⟨pointsMap B S hS _ k x, by rw [← hk, pointsMap_comp_apply]⟩

/-! ### The open complement of a closed subspace -/

/-- The open complement `X ∖ Z` of a closed subspace, as an open subspace. -/
def openComplementOfClosedSubspace (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1) :
    OpenSubspaces B S hS X.1 :=
  (openSubspacesOrderIso B S hS X.1 X.2).symm
    ⟨(subspacePointSet B S hS X.1 Z.1)ᶜ,
      (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.2 Z.1.ι Z.2.2).isOpen_compl⟩

/-- The points of the open complement of a closed subspace are the points outside it. -/
theorem subspacePointSet_openComplement (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    subspacePointSet B S hS X.1 (openComplementOfClosedSubspace B S hS X Z).1 =
      (subspacePointSet B S hS X.1 Z.1)ᶜ := by
  have h : openSubspacesOrderIso B S hS X.1 X.2 (openComplementOfClosedSubspace B S hS X Z) =
      ⟨(subspacePointSet B S hS X.1 Z.1)ᶜ,
        (isClosed_range_pointsMap_of_isClosedImmersion B S hS X.2 Z.1.ι Z.2.2).isOpen_compl⟩ :=
    OrderIso.apply_symm_apply _ _
  exact (openSubspacesOrderIso_apply B S hS X.1 X.2
      (openComplementOfClosedSubspace B S hS X Z)).symm.trans
    (congrArg (fun W : TopologicalSpace.Opens (points B S hS X.1) ↦ W.1) h)

/-- A closed subspace is disjoint from its open complement. -/
theorem disjoint_subspacePointSet_openComplement (X : AlgebraicSpaces B S hS)
    (Z : ClosedSubspaces B S hS X.1) :
    Disjoint (subspacePointSet B S hS X.1 Z.1)
      (subspacePointSet B S hS X.1 (openComplementOfClosedSubspace B S hS X Z).1) := by
  rw [subspacePointSet_openComplement]
  exact disjoint_compl_right

/-! ### The blowup over the complement of the centre -/

variable {B S hS}
variable {X X' : AlgebraicSpaces B S hS} {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X}

/-- The inverse image of `Z` along a morphism that factors through `X ∖ Z` is an effective Cartier
divisor. -/
private theorem isPullbackDefined_of_comp_openComplement_ι_eq {Y : AlgebraicSpaces B S hS}
    (y : Y ⟶ X) (k : Y.1 ⟶ (openComplementOfClosedSubspace B S hS X Z).1.toFunctor)
    (hk : k ≫ (openComplementOfClosedSubspace B S hS X Z).1.ι = y.hom) :
    IsPullbackDefined B S hS y Z :=
  isEffectiveCartierDivisor_of_isEmpty_points B S hS Y _
    (isEmpty_points_preimage_of_disjoint B S hS Z.1 _
      (disjoint_subspacePointSet_openComplement B S hS X Z) y.hom k hk)

/-- The restriction of a blowup to `X ∖ Z` has a section. -/
private theorem exists_comp_fromPreimage_openComplement_eq_id (hb : IsBlowupAlong B S hS Z b) :
    ∃ s : (openComplementOfClosedSubspace B S hS X Z).1.toFunctor ⟶
        ((openComplementOfClosedSubspace B S hS X Z).1.preimage b.hom).toFunctor,
      s ≫ (openComplementOfClosedSubspace B S hS X Z).1.fromPreimage b.hom = 𝟙 _ := by
  let U := openComplementOfClosedSubspace B S hS X Z
  let Y : AlgebraicSpaces B S hS := ⟨U.1.toFunctor, U.2.1⟩
  let y : Y ⟶ X := ObjectProperty.homMk U.1.ι
  obtain ⟨l, hl, -⟩ := hb.existsUnique_lift y
    (isPullbackDefined_of_comp_openComplement_ι_eq y (𝟙 _) (Category.id_comp _))
  have hl' : l.hom ≫ b.hom = U.1.ι := congrArg (fun φ : Y ⟶ X ↦ φ.hom) hl
  have hrange : Subfunctor.range l.hom ≤ U.1.preimage b.hom := by
    rintro T x ⟨v, rfl⟩
    change b.hom.app T (l.hom.app T v) ∈ U.1.obj T
    exact (congrArg (fun φ ↦ φ.app T v) hl') ▸ v.2
  refine ⟨Subfunctor.lift l.hom hrange, (cancel_mono U.1.ι).1 ?_⟩
  rw [Category.assoc, Subfunctor.fromPreimage_ι, ← Category.assoc, Subfunctor.lift_ι, hl',
    Category.id_comp]

/-- The restriction `b⁻¹(X ∖ Z) ⟶ X ∖ Z` of the blowup `b` of `X` in `Z` is an isomorphism. -/
@[stacks 085T "part (1): the blowup is an isomorphism away from the centre"]
theorem isIso_fromPreimage_openComplement (hb : IsBlowupAlong B S hS Z b) :
    IsIso ((openComplementOfClosedSubspace B S hS X Z).1.fromPreimage b.hom) := by
  let U := openComplementOfClosedSubspace B S hS X Z
  have hP : IsAlgebraicSpace B S hS (U.1.preimage b.hom).toFunctor :=
    isAlgebraicSpace_of_iso B S hS
      (Subfunctor.isPullback_preimage b.hom U.1).isoPullback.symm
      (isAlgebraicSpace_pullback B S hS U.1.ι b.hom U.2.1 X'.2 X.2)
  let P : AlgebraicSpaces B S hS := ⟨(U.1.preimage b.hom).toFunctor, hP⟩
  let p : P.1 ⟶ U.1.toFunctor := U.1.fromPreimage b.hom
  have hp : p ≫ U.1.ι = (U.1.preimage b.hom).ι ≫ b.hom := Subfunctor.fromPreimage_ι _ _
  obtain ⟨s, hs⟩ := exists_comp_fromPreimage_openComplement_eq_id hb
  have hs' : s ≫ (U.1.preimage b.hom).ι ≫ b.hom = U.1.ι := by
    rw [← hp, ← Category.assoc, hs, Category.id_comp]
  let y : P ⟶ X := ObjectProperty.homMk ((U.1.preimage b.hom).ι ≫ b.hom)
  have h : (ObjectProperty.homMk (p ≫ s ≫ (U.1.preimage b.hom).ι) : P ⟶ X') =
      ObjectProperty.homMk (U.1.preimage b.hom).ι := by
    refine (hb.existsUnique_lift y
      (isPullbackDefined_of_comp_openComplement_ι_eq y p hp)).unique ?_ ?_
    · refine ObjectProperty.hom_ext _ ?_
      change (p ≫ s ≫ (U.1.preimage b.hom).ι) ≫ b.hom = (U.1.preimage b.hom).ι ≫ b.hom
      rw [Category.assoc, Category.assoc, hs', hp]
    · exact ObjectProperty.hom_ext _ rfl
  refine ⟨s, (cancel_mono (U.1.preimage b.hom).ι).1 ?_, hs⟩
  rw [Category.assoc, Category.id_comp]
  exact congrArg (fun φ : P ⟶ X' ↦ φ.hom) h

end AlgebraicGeometry.Space

end
