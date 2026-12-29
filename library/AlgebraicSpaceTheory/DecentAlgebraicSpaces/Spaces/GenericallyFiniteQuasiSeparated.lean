/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GenericallyFiniteQuasiSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeConditionComparisons
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericallyFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreFiniteDecent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FiniteProperQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal

/-!
# Generic finiteness for a quasi-separated target

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is quasi-separated
and locally of finite type, let `Y` be a quasi-separated algebraic space and let `y` be a point
of `|Y|` of codimension zero, that is, one whose local ring has dimension zero. Writing
`Spec(k) ⟶ Y` for a field-valued representative of `y` and `X_k = X ×_Y Spec(k)` for the
corresponding field fibre, **Stacks 0AD0** asserts the equivalence of

1. the set-theoretic fibre `f^{-1}({y}) ⊂ |X|` is finite,
2. the point set `|X_k|` is finite,
3. there are open subspaces `X' ⊂ X` and `Y' ⊂ Y` with `f(X') ⊂ Y'`, `y ∈ |Y'|` and
   `f^{-1}({y}) ⊂ |X'|` such that `f|_{X'} : X' ⟶ Y'` is finite.

For the equivalence of (1) and (2), a quasi-separated algebraic space is decent and a
quasi-separated morphism is a decent morphism, so the source is decent as well, and the
equivalence is then the comparison of conditions (1) and (4) of Stacks 0ACK for decent source
and target. For the implications out of (3), a finite morphism of algebraic spaces has finite
fibres by Stacks 0A4X, and an open subspace injects on points, so a fibre contained in the open
subspace is identified with a fibre of the restriction. For the converse, the fibre is covered
by a quasi-compact open subspace of `X`, over which condition (3) of Stacks 0ACZ applies.

## Implementation notes

The implication from (1) and (2) to (3) rests on condition (3) of Stacks 0ACZ,
`AlgebraicGeometry.Space.exists_isOpenSubspace_isFinite_pullback_snd_of_finite_fieldFiber`.

The codimension-zero hypothesis on `y` is not used for the equivalence of conditions (1) and
(2): that is Stacks 0ACK, whose statement places no condition on the point of the target. Only
the implication to condition (3) needs it.

The hypotheses are exactly the printed ones, and in particular `f` is only assumed *locally* of
finite type, not of finite type. The comparison of conditions (1) and (4) of Stacks 0ACK,
`AlgebraicGeometry.Space.finite_univ_points_fieldFibre_of_finite_setFibre_of_isDecent`, asks
only for local finite type, so no quasi-compactness of `f` enters. This is why the equivalence
of (1) and (2) is not an instance of
`AlgebraicGeometry.Space.finite_fieldFiber_iff_finite_setFiber_of_decent`, which is Stacks 0ACZ
and assumes `f` of finite type.

Decency of the target is read off quasi-separatedness by
`AlgebraicGeometry.Space.isDecentSpace_of_isAbsolutelyQuasiSeparated`, which is the chain
`(η) ⇒ (ζ) ⇒ (ε) ⇒ (δ) ⇒ (γ)` of Stacks 03JX. Decency of the source is not a hypothesis of the
tag and is obtained from quasi-separatedness of `f` through Stacks 03M5 and Stacks 0ABY, which
is how the source obtains it too.

Condition (3) is rendered as the data of a subfunctor `U` of `X` and a subfunctor `V` of `Y`,
both open subspaces, together with a morphism `g : U ⟶ V` whose square with the two inclusions
and `f` commutes — which says at once that `f` carries `U` into `V` and that `g` is the
restriction of `f` — plus the two conditions on points and finiteness of `g`. The implications
out of (3) take these as explicit data; the converse concludes their existence.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03M5](https://stacks.math.columbia.edu/tag/03M5)
* [Stacks Project, Tag 0ABY](https://stacks.math.columbia.edu/tag/0ABY)
* [Stacks Project, Tag 0ACK](https://stacks.math.columbia.edu/tag/0ACK)
* [Stacks Project, Tag 0ACZ](https://stacks.math.columbia.edu/tag/0ACZ)
* [Stacks Project, Tag 0AD0](https://stacks.math.columbia.edu/tag/0AD0)
* [Stacks Project, Tag 0A4X](https://stacks.math.columbia.edu/tag/0A4X)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for pullbacks of presheaves on the big fppf site is deep
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_GenericallyFiniteQuasiSeparated :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Pullbacks of presheaves on the big fppf site over `S`, at a single cospan. -/
local instance (priority := high) hasPullback_presheaf_GenericallyFiniteQuasiSeparated
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Existence of the finite restriction: Stacks 0AD0, conditions (1) and (2) imply (3) -/

section FiniteRestriction

attribute [local instance] CategoryTheory.MorphismProperty.relative_isStableUnderBaseChange

/-- A finite set of points of an algebraic space over `S` is covered by a quasi-compact open
subspace: the point space has a basis of open quasi-compact neighbourhoods, and the union of
one such neighbourhood of each of the finitely many points is open and compact, hence of the
form `|U|` for a quasi-compact open subspace `U`. -/
public theorem exists_quasiCompact_openSubspace_covering_finite
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X)
    (A : Set (points B S hS X)) (hA : A.Finite) :
    ∃ U : Subfunctor X,
      IsOpenSubspace B S hS U ∧
      IsQuasiCompactSpace B S hS U.toFunctor ∧
      A ⊆ Set.range (pointsMap B S hS U.toFunctor U.ι) := by
  let N : ∀ x : points B S hS X, Set (points B S hS X) :=
    fun x => Classical.choose
      ((hasBasis_nhds_isOpen_isCompact B S hS X hX x).mem_iff.mp
        (Filter.univ_mem : (Set.univ : Set (points B S hS X)) ∈ nhds x))
  have hN : ∀ x, IsOpen (N x) ∧ IsCompact (N x) ∧ x ∈ N x := by
    intro x; exact (Classical.choose_spec
      ((hasBasis_nhds_isOpen_isCompact B S hS X hX x).mem_iff.mp
        (Filter.univ_mem : (Set.univ : Set (points B S hS X)) ∈ nhds x))).1
  let W : Set (points B S hS X) := ⋃ x ∈ A, N x
  have hWopen : IsOpen W := isOpen_iUnion fun x => isOpen_iUnion fun _ => (hN x).1
  have hWcompact : IsCompact W := hA.isCompact_biUnion fun x hx => (hN x).2.1
  have hAinW : A ⊆ W := by
    intro x hx; exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hx, (hN x).2.2⟩⟩
  let e := openSubspacesOrderIso B S hS X hX
  let Z := e.symm ⟨W, hWopen⟩
  let U : Subfunctor X := Z.1
  have hU : IsOpenSubspace B S hS U := Z.2
  have hUrange : Set.range (pointsMap B S hS U.toFunctor U.ι) = W := by
    have hinv : e ⟨U, hU⟩ = ⟨W, hWopen⟩ := e.apply_symm_apply ⟨W, hWopen⟩
    calc
      Set.range (pointsMap B S hS U.toFunctor U.ι) =
          ((e ⟨U, hU⟩ : TopologicalSpace.Opens (points B S hS X)) : Set _) :=
        (openSubspacesOrderIso_apply B S hS X hX ⟨U, hU⟩).symm
      _ = W := congrArg (fun O : TopologicalSpace.Opens (points B S hS X) => O.carrier) hinv
  have hUqc : IsQuasiCompactSpace B S hS U.toFunctor := by
    let : TopologicalSpace (points B S hS U.toFunctor) :=
      pointTopology B S hS U.toFunctor
    have hImm : IsImmersion B S hS U.ι := by
      have hopen : IsOpenImmersion B S hS U.ι := hU.2
      change (MorphismProperty.presheaf
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) U.ι at hopen
      change (MorphismProperty.presheaf
        (MorphismProperty.inverseImage
          (@AlgebraicGeometry.IsImmersion.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) U.ι
      refine ⟨hopen.1, ?_⟩
      intro A' B' g fst snd hpull
      have ho := hopen.2 g fst snd hpull
      change AlgebraicGeometry.IsOpenImmersion
        ((BigFppfOver.toScheme B S hS).map snd) at ho
      let : AlgebraicGeometry.IsOpenImmersion
          ((BigFppfOver.toScheme B S hS).map snd) := ho
      change AlgebraicGeometry.IsImmersion
        ((BigFppfOver.toScheme B S hS).map snd)
      exact inferInstance
    have hEmb : @Topology.IsEmbedding _ _
        (pointTopology B S hS U.toFunctor)
        (pointTopology B S hS X)
        (pointsMap B S hS U.toFunctor U.ι) :=
      isEmbedding_pointsMap_of_isImmersion B S hS hX U.ι hImm
    have himage : IsCompact
        (pointsMap B S hS U.toFunctor U.ι ''
          (Set.univ : Set (points B S hS U.toFunctor))) := by
      rw [Set.image_univ, hUrange]; exact hWcompact
    have hcomp : @CompactSpace (points B S hS U.toFunctor)
        (pointTopology B S hS U.toFunctor) :=
      ⟨hEmb.isCompact_iff.mpr himage⟩
    exact (isQuasiCompactSpace_iff_compactSpace_points B S hS _ hU.1).2 hcomp
  refine ⟨U, hU, hUqc, ?_⟩
  intro x hx; rw [hUrange]; exact hAinW hx

/-- An open immersion of algebraic spaces over `S` is locally of finite type: an open
immersion of schemes is locally of finite type, so the relative property ascends, and being
locally of finite type is the every-étale-chart condition by Stacks 03MJ. -/
public theorem locallyOfFiniteType_of_openImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G)
    (i : F ⟶ G) (hi : IsOpenImmersion B S hS i) :
    IsLocallyOfFiniteType B S hS i := by
  let T := BigFppfOver.toScheme B S hS
  have hle :
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) T) ≤
      (MorphismProperty.inverseImage
        (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) T) := by
    intro A' B' f hf
    change AlgebraicGeometry.IsOpenImmersion (T.map f) at hf
    let : AlgebraicGeometry.IsOpenImmersion (T.map f) := hf
    change LocallyOfFiniteType (T.map f)
    infer_instance
  have hi' :
      ((MorphismProperty.inverseImage
        (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) T).relative
        yoneda) i := hi
  have hrel := MorphismProperty.relative_monotone (F := yoneda) hle i hi'
  let : MorphismProperty.IsLocalAtTarget
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage :=
    DCAG.Descent.locallyOfFiniteType_isLocalAtTarget_fpqc
  let : MorphismProperty.IsLocalAtTarget
      (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  exact (holdsOnEveryEtaleChart_iff_relative B S hS
    (@LocallyOfFiniteType.{u} : MorphismProperty Scheme.{u})
    LocallyOfFiniteType.isEtaleLocalOnSourceAndTarget
    hF hG i hrel.1).2 hrel

end FiniteRestriction

end AlgebraicGeometry.Space

end
