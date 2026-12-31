/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPropernessAndStrictTransformImageUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPropernessReesChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComparisonOffExceptional
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import SchemeTheory.Descent.AffineOpenEtaleLocal
public import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# Strict transforms over the complement of the center

Let `b : A' ⟶ A` be the blowup of an algebraic space in a closed subspace `Zc`, and `f : Xs ⟶ A` a
morphism.

## Main results

* `AlgebraicGeometry.Space.range_le_of_definingIdealSheaf_eq_supportedSections`: a closed subspace
  whose ideal is that of the sections supported on `T` contains every étale space which misses `T`
* `AlgebraicGeometry.Space.exceptionalPreimageSet_eq_preimage_centre`: the points of `Xs ×_A A'`
  over the exceptional divisor are those over `Zc`
* `AlgebraicGeometry.Space.preimage_openComplement_le_strictTransform_of_isBlowupAlong`: the strict
  transform of `Xs` contains the part of `Xs ×_A A'` over the complement of `Zc`
* `AlgebraicGeometry.Space.exists_lift_strictTransformPullback`: a morphism `V ⟶ X ×_T Y` which
  factors through a closed subspace `Z` and maps to `X` off `Zc` lifts to `Z ×_X X'`

## References

* [Stacks Project, Tag 0F49](https://stacks.math.columbia.edu/tag/0F49)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Two general facts about closed subspaces -/

section Generic

/- The sections of `𝒪_P` are indexed by the objects of `(smallEtaleRingedSite B S hS P.1 P.2).C`,
which is `SmallEtale B S hS P.1` only after unfolding
`AlgebraicGeometry.Space.smallEtaleRingedSite`; a chart presented as an object of the latter is
therefore not type-correct at `implicit` transparency without this. -/
attribute [local implicit_reducible] smallEtaleRingedSite

/-- Let `H ⊆ P` be a closed subspace whose ideal sheaf is that of the sections of `𝒪_P` supported on
a set of points `T`, and `can : Q ⟶ P` an étale morphism whose image does not meet `T`.  Then `can`
factors through `H`. -/
theorem range_le_of_definingIdealSheaf_eq_supportedSections
    {Q P : AlgebraicSpaces B S hS} (can : Q ⟶ P) (hcan : IsEtale B S hS can.hom)
    (T : Set (points B S hS P.1)) (H : ClosedSubspaces B S hS P.1)
    (hH : definingIdealSheaf B S hS P H =
      supportedSectionsSubmodule B S hS P.1 P.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS P)))
    (hT : pointsMap B S hS Q.1 can.hom ⁻¹' T = ∅) :
    Subfunctor.range can.hom ≤ H.1 := by
  set Hp : ClosedSubspaces B S hS Q.1 :=
    ⟨H.1.preimage can.hom, isClosedSubspace_preimage B S hS can.hom H.1 P.2 Q.2 H.2⟩ with hHp
  have key : ∀ D : SmallEtale B S hS Q.1, definingIdealAt B S hS Q Hp (op D) = ⊥ := by
    intro D
    have h1 : definingIdealAt B S hS Q Hp (op D) =
        definingIdealAt B S hS P H (op ((smallEtalePostcomp B S hS can hcan).obj D)) :=
      (definingIdealAt_preimage_eq_definingIdealAt_smallEtalePostcomp B S hS can hcan H D).symm
    have h2 := (supportedSectionsUnit_obj_postcomp B S hS can hcan T
      (pointsMap B S hS Q.1 can.hom ⁻¹' T) rfl D).symm
    rw [hT] at h2
    have h4 : (supportedSectionsSubmodule B S hS Q.1 Q.2 (∅ : Set (points B S hS Q.1))
        (SheafOfModules.unit (structureRingSheaf B S hS Q))).toSubmodule.obj (op D) = ⊥ := by
      refine le_antisymm (fun s hs ↦ ?_) bot_le
      simp only [Submodule.mem_bot]
      refine eq_zero_of_supportOfSection_eq_empty
        (F := moduleAddSheaf B S hS Q.1 Q.2 (SheafOfModules.unit (structureRingSheaf B S hS Q)))
        D s ?_
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
      exact ((mem_supportedSectionsSubmodule_iff B S hS Q.1 Q.2 ∅ _ D s).1 hs) hy
    rw [h1, ← definingIdealSheaf_obj, hH]
    exact h2.trans h4
  rw [← Subfunctor.preimage_eq_top_iff]
  exact top_le_iff.1 (le_of_forall_definingIdealAt_le B S hS Q
    ⟨⊤, isClosedSubspace_top B S hS Q⟩ Hp fun D _ ↦ (key D) ▸ bot_le)

end Generic

/-! ### The part of a base change `Xs ×_A A'` over the centre of a blowup `A' ⟶ A` -/

section Ambient

variable {T X Y X' : AlgebraicSpaces B S hS}

/-- For `b : A' ⟶ A` and `f : Xs ⟶ A`, the preimage of `b⁻¹ Zc` in `Xs ×_A A'` is the preimage of
`Zc` under `Xs ×_A A' ⟶ Xs ⟶ A`. -/
theorem exceptionalPreimage_preimage_eq {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A)
    (b : A' ⟶ A) (Zc : Subfunctor A.1) :
    exceptionalPreimage B S hS f b (Zc.preimage b.hom) =
      Zc.preimage ((strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) :=
  (Subfunctor.preimage_comp _ _ _).symm.trans (congrArg Zc.preimage pullback.condition.symm)

/-- The points of `Xs ×_A A'` over `b⁻¹ Zc` are the points over `Zc`. -/
theorem exceptionalPreimageSet_eq_preimage_centre {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A)
    (b : A' ⟶ A) (Zc : ClosedSubspaces B S hS A.1) :
    exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) =
      pointsMap B S hS (strictTransformPullback B S hS f b).1
          ((strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) ⁻¹'
        subspacePointSet B S hS A.1 Zc.1 := by
  rw [show exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) =
    subspacePointSet B S hS (strictTransformPullback B S hS f b).1
      (exceptionalPreimage B S hS f b (Zc.1.preimage b.hom)) from rfl,
    exceptionalPreimage_preimage_eq B S hS f b Zc.1]
  exact range_pointsMap_preimage_ι B S hS _ Zc.1

/-- The points of `Xs ×_A A'` over the open complement of `Zc` are the points which do not lie over
`b⁻¹ Zc`. -/
theorem subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) :
    subspacePointSet B S hS (strictTransformPullback B S hS f b).1
        (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
          (strictTransformPullbackToSource B S hS f b).hom) =
      (exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom))ᶜ := by
  rw [show subspacePointSet B S hS (strictTransformPullback B S hS f b).1
      (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom) =
    Set.range (pointsMap B S hS
      ((((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom)).toFunctor
      ((((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom)).ι) from rfl,
    range_pointsMap_preimage_ι B S hS (strictTransformPullbackToSource B S hS f b).hom
      ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom),
    range_pointsMap_preimage_ι B S hS f.hom (openComplementOfClosedSubspace B S hS A Zc).1,
    show Set.range (pointsMap B S hS (openComplementOfClosedSubspace B S hS A Zc).1.toFunctor
        (openComplementOfClosedSubspace B S hS A Zc).1.ι) =
      subspacePointSet B S hS A.1 (openComplementOfClosedSubspace B S hS A Zc).1 from rfl,
    subspacePointSet_openComplement B S hS A Zc,
    exceptionalPreimageSet_eq_preimage_centre B S hS f b Zc, pointsMap_comp, Set.preimage_comp,
    Set.preimage_compl, Set.preimage_compl]

/-- The part of `Xs ×_A A'` over the complement of `Zc` is an open subspace. -/
private theorem isOpenSubspace_preimage_preimage_openComplement
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) :
    IsOpenSubspace B S hS
      (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom) :=
  isOpenSubspace_preimage B S hS (strictTransformPullbackToSource B S hS f b).hom _ Xs.2
    (strictTransformPullback B S hS f b).2
    (isOpenSubspace_preimage B S hS f.hom _ A.2 Xs.2
      (openComplementOfClosedSubspace B S hS A Zc).2)

/-- For the blowup `b : A' ⟶ A` in `Zc`, the part of `Xs ×_A A'` over the complement of `Zc` is
contained in the strict transform of `Xs`. -/
theorem preimage_openComplement_le_strictTransform_of_isBlowupAlong
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) (hbl : IsBlowupAlong B S hS Zc b) :
    ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom ≤
      (strictTransform B S hS f b (Zc.1.preimage b.hom)).1 := by
  set Co : Subfunctor (strictTransformPullback B S hS f b).1 :=
    ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
      (strictTransformPullbackToSource B S hS f b).hom with hCo
  have hOpen : IsOpenSubspace B S hS Co :=
    isOpenSubspace_preimage_preimage_openComplement B S hS f b Zc
  have hT : pointsMap B S hS Co.toFunctor Co.ι ⁻¹'
      exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) = ∅ := by
    have hcompl := subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet
      B S hS f b Zc
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ hcompl.le ⟨x, rfl⟩ hx
  have h := range_le_of_definingIdealSheaf_eq_supportedSections B S hS
    (ObjectProperty.homMk Co.ι : (⟨Co.toFunctor, hOpen.1⟩ : AlgebraicSpaces B S hS) ⟶
      strictTransformPullback B S hS f b)
    (isEtale_ι_of_isOpenSubspace hOpen)
    (exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom))
    (strictTransform B S hS f b (Zc.1.preimage b.hom))
    (definingIdealSheaf_strictTransform_of_isBlowupAlong B S hS f b Zc hbl) hT
  rwa [show (ObjectProperty.homMk Co.ι : (⟨Co.toFunctor, hOpen.1⟩ : AlgebraicSpaces B S hS) ⟶
    strictTransformPullback B S hS f b).hom = Co.ι from rfl, Subfunctor.range_ι] at h

/-- The morphism `Z ×_X X' ⟶ (X ×_T Y) ×_X X'` is the base change of the closed immersion
`Z ⟶ X ×_T Y`. -/
theorem isPullback_strictTransformToAmbient (p : X ⟶ T) (q : Y ⟶ T) (b : X' ⟶ X)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    IsPullback (strictTransformToAmbient B S hS p q b Z)
      (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom)
      (pullback.fst (fiberProductFirst B S hS p q).hom b.hom) Z.1.ι := by
  have hsnd : strictTransformToAmbient B S hS p q b Z ≫
      pullback.snd (fiberProductFirst B S hS p q).hom b.hom =
      pullback.snd (closedSubspaceFirst B S hS p q Z).hom b.hom :=
    pullback.lift_snd _ _ _
  have hs : IsPullback (strictTransformToAmbient B S hS p q b Z ≫
        pullback.snd (fiberProductFirst B S hS p q).hom b.hom)
      (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom) b.hom
      (Z.1.ι ≫ (fiberProductFirst B S hS p q).hom) := by
    rw [hsnd]
    exact (IsPullback.of_hasPullback (closedSubspaceFirst B S hS p q Z).hom b.hom).flip
  exact IsPullback.of_right hs (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (fiberProductFirst B S hS p q).hom b.hom).flip

end Ambient

/-! ### The image of a space in an admissible blowup -/

section Image

/-- Let `w : V ⟶ Xs ×_A A'` be a morphism whose composite to `A` factors through an open subspace
which does not meet `Zc`.  Then `w` factors through the part over the complement of `Zc`. -/
private theorem range_le_preimage_preimage_openComplement {A Xs A' V : AlgebraicSpaces B S hS}
    (f : Xs ⟶ A) (b : A' ⟶ A) (U : OpenSubspaces B S hS A.1) (Zc : ClosedSubspaces B S hS A.1)
    (hdisj : Disjoint (subspacePointSet B S hS A.1 U.1) (subspacePointSet B S hS A.1 Zc.1))
    (w : V.1 ⟶ (strictTransformPullback B S hS f b).1)
    (hw : Subfunctor.range (w ≫ (strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) ≤ U.1) :
    Subfunctor.range w ≤ ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
      (strictTransformPullbackToSource B S hS f b).hom := by
  have hpts : Set.range (pointsMap B S hS V.1 w) ⊆
      subspacePointSet B S hS (strictTransformPullback B S hS f b).1
        (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
          (strictTransformPullbackToSource B S hS f b).hom) := by
    rw [subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet B S hS f b Zc,
      exceptionalPreimageSet_eq_preimage_centre B S hS f b Zc]
    rintro x ⟨y, rfl⟩ hmem
    rw [Set.mem_preimage, ← pointsMap_comp_apply] at hmem
    exact Set.disjoint_left.1 hdisj ⟨pointsMap B S hS V.1 (Subfunctor.lift _ hw) y,
      by rw [← pointsMap_comp_apply, Subfunctor.lift_ι]⟩ hmem
  obtain ⟨k, hk⟩ := (factorsThrough_openSubspace_iff_points B S hS
    (strictTransformPullback B S hS f b).2 V.2 _
    (isOpenSubspace_preimage_preimage_openComplement B S hS f b Zc) w).2 hpts
  rw [← hk]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le
variable {T X Y V X' : AlgebraicSpaces B S hS}

/-- Let `v : V ⟶ X ×_T Y` factor through a closed subspace `Z` by `vZ`, and let its composite to `X`
factor through an open subspace `U` which does not meet `Zc`.  A lift `v' : V ⟶ (X ×_T Y) ×_X X'` of
`v` comes from a morphism `w : V ⟶ Z ×_X X'` over `vZ`, whose image lies over the complement of
`Zc`. -/
theorem exists_lift_strictTransformPullback (p : X ⟶ T) (q : Y ⟶ T)
    (U : OpenSubspaces B S hS X.1) (Zc : ClosedSubspaces B S hS X.1) (b : X' ⟶ X)
    (hdisj : Disjoint (subspacePointSet B S hS X.1 U.1)
      (subspacePointSet B S hS X.1 Zc.1))
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1)
    (v : V ⟶ AlgebraicSpaces.fiberProduct B S hS p q)
    (vZ : V.1 ⟶ Z.1.toFunctor) (hvZ : vZ ≫ Z.1.ι = v.hom)
    (v' : V.1 ⟶ (strictTransformPullback B S hS (fiberProductFirst B S hS p q) b).1)
    (hv' : v' ≫ pullback.fst (fiberProductFirst B S hS p q).hom b.hom = v.hom)
    (hvU : Subfunctor.range (v.hom ≫ (fiberProductFirst B S hS p q).hom) ≤ U.1) :
    ∃ w : V.1 ⟶ (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).1,
      w ≫ strictTransformToAmbient B S hS p q b Z = v' ∧
      w ≫ (strictTransformPullbackToSource B S hS
          (closedSubspaceFirst B S hS p q Z) b).hom = vZ ∧
      Subfunctor.range w ≤
        ((openComplementOfClosedSubspace B S hS X Zc).1.preimage
            (closedSubspaceFirst B S hS p q Z).hom).preimage
          (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p q Z) b).hom := by
  set w := (isPullback_strictTransformToAmbient B S hS p q b Z).lift v' vZ
    (hv'.trans hvZ.symm) with hwdef
  have hw1 : w ≫ strictTransformToAmbient B S hS p q b Z = v' :=
    (isPullback_strictTransformToAmbient B S hS p q b Z).lift_fst _ _ _
  have hw2 : w ≫ (strictTransformPullbackToSource B S hS
      (closedSubspaceFirst B S hS p q Z) b).hom = vZ :=
    (isPullback_strictTransformToAmbient B S hS p q b Z).lift_snd _ _ _
  refine ⟨w, hw1, hw2, range_le_preimage_preimage_openComplement B S hS _ b U Zc hdisj w ?_⟩
  rw [← Category.assoc, hw2, show (closedSubspaceFirst B S hS p q Z).hom =
    Z.1.ι ≫ (fiberProductFirst B S hS p q).hom from rfl, ← Category.assoc, hvZ]
  exact hvU

end Image

end AlgebraicGeometry.Space
