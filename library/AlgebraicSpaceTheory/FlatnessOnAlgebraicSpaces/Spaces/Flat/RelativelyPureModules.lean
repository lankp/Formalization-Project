/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/RelativelyPureModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableDenseSchematicLocus
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CoproductClopenSubspaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableEtaleCover
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.UniversallyBoundedFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RepresentablePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.MonomorphicFieldRepresentative
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence

/-!
# Relatively pure modules on an algebraic space

In the standing situation of Stacks 0CV6 — a finite type decent morphism `f : X ⟶ Y` of
algebraic spaces, a finite type quasi-coherent `𝒪_X`-module `F` and a point `y` of `Y` — the
module is *pure above `y`* when no impurity of `F` above `y` has its structure morphism
`T ⟶ Y` quasi-finite at `t`, and *universally pure above `y`* when there is no impurity at all.

Universal purity above `y` is the same as purity above `y'` for every base change along a
morphism `(Y', y') ⟶ (Y, y)` of pointed algebraic spaces — equivalently, universal purity
relative to `Y` is purity of every base change `F_{Y'}` relative to `Y'` — and purity above `y`
passes to a base change whose morphism of bases is quasi-finite at `y'`.

## Main results

* `AlgebraicGeometry.Space.isQuasiFiniteAt_comp`: quasi-finiteness at a point is preserved by
  composition with a morphism quasi-finite at the image point.

## Implementation notes

Purity above `y` is stated as the failure of condition (4) of Stacks 0CVB, the condition on
impurities whose structure morphism is quasi-finite at `t`; that is the condition the proof of
Stacks 0CVF uses, and the one for which the composition of quasi-finite morphisms is the whole
argument. Of the four conditions of Stacks 0CVB only the implication from condition (3) to
condition (4) is recorded here; the implications (1) ⟹ (3) and (1) ⟹ (4), for a test scheme
realizing the strict henselization of an étale chart, are in
`FlatnessOnAlgebraicSpaces/Spaces/Flat/StrictHenselizationImpurity.lean`.

The base change of the situation along `(Y', y') ⟶ (Y, y)` is taken on the chosen fibre
product `Limits.pullback`, so that the decency of the base-changed morphism is available on the
nose from `AlgebraicGeometry.Space.isDecent_baseChange`, matching the convention of
`AlgebraicGeometry.Space.ImpurityDiagram.baseChange`. The base change is a situation of
Stacks 0CV6 outright, with nothing assumed: quasi-coherence of the base-changed module is
Stacks 03GA in the form
`AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite`, which
holds along an arbitrary morphism of algebraic spaces, and finiteness of its type is the clause
03DL(5) of Stacks 03DO in the form
`AlgebraicGeometry.Space.isFiniteTypeOnSite_modulePullback`.

Because both the base change of the situation and the base change inside an impurity diagram
are chosen fibre products, an impurity diagram of the base-changed situation has total space
`T ×_{Y'} (Y' ×_Y X)` where the corresponding diagram of the original situation has
`T ×_Y X`. The two are compared by `CategoryTheory.Limits.pullbackRightPullbackFstIso`, whose
two compatibilities with the projections are exactly what is needed to carry the distinguished
point, the closure condition and the relative weak assassin condition across. The last of
these uses Stacks 0CUU in the form
`AlgebraicGeometry.Space.isWeaklyAssociatedPoint_modulePullback_iff` for the induced
isomorphism of fibres, which is étale, together with
`AlgebraicGeometry.Space.isWeaklyAssociatedPoint_congr` and
`AlgebraicGeometry.Space.modulePullbackCompIso` for the comparison of the two pulled-back
modules.

The relative notions of Stacks 0CVD quantify over every point of the base, so they are stated
on a situation by varying its chosen point. For a base change along an unpointed morphism
`Y' ⟶ Y` there is no chosen point of `Y'` to start from, so one is supplied and then varied;
`AlgebraicGeometry.Space.isPureRelative_baseChangeAlong_iff` says that this recovers relative
purity of the base change whichever point was supplied. Parts (3) and (6), which read the
purity of the algebraic space `X` itself as the purity of its structure sheaf, are stated in
`StacksFrontier.AlgebraicGeometry.Spaces.Flat.PurityProper`, where the situation carrying `𝒪_X`
is available.

## References

* [Stacks Project, Tag 0CVD](https://stacks.math.columbia.edu/tag/0CVD)
* [Stacks Project, Tag 0CVE](https://stacks.math.columbia.edu/tag/0CVE)
* [Stacks Project, Tag 0CVF](https://stacks.math.columbia.edu/tag/0CVF)
* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03XK](https://stacks.math.columbia.edu/tag/03XK)
* [Stacks Project, Tag 0CUU](https://stacks.math.columbia.edu/tag/0CUU)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-! ### Quasi-finiteness at a point and composition -/

/-- **Quasi-finiteness at a point composes.** If `f` is quasi-finite at `x` and `g` is
quasi-finite at the image of `x`, then `f ≫ g` is quasi-finite at `x`.

The witness is the open subspace of `X` swept out by the part of the witness for `f` lying over
the witness for `g`; it is locally quasi-finite over the latter by Stacks 03XN and hence over
the target by Stacks 03XK. -/
theorem isQuasiFiniteAt_comp (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : points B S hS X)
    (hf : IsQuasiFiniteAt B S hS f x)
    (hg : IsQuasiFiniteAt B S hS g (pointsMap B S hS X f x)) :
    IsQuasiFiniteAt B S hS (f ≫ g) x := by
  obtain ⟨U, hU, x', hx', hUf⟩ := hf
  obtain ⟨V, hV, y', hy', hVg⟩ := hg
  -- `L` is the part of `U` lying over `V`.
  set L : Subfunctor U.toFunctor := V.preimage (U.ι ≫ f) with hLdef
  have hL : IsOpenSubspace B S hS L :=
    isOpenSubspace_preimage B S hS (U.ι ≫ f) V hY hU.1 hV
  have hsq : IsPullback (V.fromPreimage (U.ι ≫ f)) L.ι V.ι (U.ι ≫ f) :=
    Subfunctor.isPullback_preimage (U.ι ≫ f) V
  have hcompat : pointsMap B S hS V.toFunctor V.ι y' =
      pointsMap B S hS U.toFunctor (U.ι ≫ f) x' := by
    rw [hy', pointsMap_comp, Function.comp_apply, hx']
  obtain ⟨w, _, hw2⟩ := exists_points_of_isPullback B S hS hsq y' x' hcompat
  -- `W` is `L`, read as an open subspace of `X`.
  set W : Subfunctor X := Subfunctor.range (L.ι ≫ U.ι) with hWdef
  have hW : IsOpenSubspace B S hS W := isOpenSubspace_range_ι_comp_ι B S hS hU hL
  refine ⟨W, hW, ?_⟩
  have hmem : x ∈ Set.range (pointsMap B S hS W.toFunctor W.ι) := by
    rw [hWdef, range_pointsMap_ι_range_ι_comp_ι]
    exact ⟨w, by rw [pointsMap_comp, Function.comp_apply, hw2, hx']⟩
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, hz, ?_⟩
  -- The comparison of `W` with `L`.
  have hmono : Mono (L.ι ≫ U.ι) := mono_comp _ _
  set e : L.toFunctor ≅ W.toFunctor := asIso (Subfunctor.toRange (L.ι ≫ U.ι)) with hedef
  have hehom : e.hom ≫ W.ι = L.ι ≫ U.ι := Subfunctor.toRange_ι (L.ι ≫ U.ι)
  have hWι : W.ι = e.inv ≫ L.ι ≫ U.ι := by
    rw [← hehom, Iso.inv_hom_id_assoc]
  -- `L.ι` is locally quasi-finite, hence so is `L.ι ≫ U.ι ≫ f`.
  have hLι : IsLocallyQuasiFinite B S hS L.ι :=
    isLocallyQuasiFinite_of_isImmersion B S hS L.ι
      (isImmersion_of_isOpenImmersion B S hS hL.2)
  have hLf : IsLocallyQuasiFinite B S hS (L.ι ≫ U.ι ≫ f) :=
    isLocallyQuasiFinite_comp B S hS hL.1 hU.1 hY L.ι (U.ι ≫ f) hLι hUf
  -- The projection `L ⟶ V` is locally quasi-finite by cancellation.
  have hfp : V.fromPreimage (U.ι ≫ f) ≫ V.ι = L.ι ≫ U.ι ≫ f := hsq.w
  have hfromLqf : IsLocallyQuasiFinite B S hS (V.fromPreimage (U.ι ≫ f)) := by
    refine isLocallyQuasiFinite_of_comp B S hS hL.1 hV.1 hY
      (V.fromPreimage (U.ι ≫ f)) V.ι ?_
    rw [hfp]
    exact hLf
  have hLg : IsLocallyQuasiFinite B S hS (V.fromPreimage (U.ι ≫ f) ≫ V.ι ≫ g) :=
    isLocallyQuasiFinite_comp B S hS hL.1 hV.1 hZ _ _ hfromLqf hVg
  have hesym : IsEtale B S hS e.inv :=
    isEtale_of_isIso B S hS e.inv
  have heinv : IsLocallyQuasiFinite B S hS e.inv :=
    isLocallyQuasiFinite_of_isEtale' B S hS hesym
  have hfinal : IsLocallyQuasiFinite B S hS
      (e.inv ≫ V.fromPreimage (U.ι ≫ f) ≫ V.ι ≫ g) :=
    isLocallyQuasiFinite_comp B S hS hW.1 hL.1 hZ _ _ heinv hLg
  have hfp2 : L.ι ≫ U.ι ≫ f ≫ g = V.fromPreimage (U.ι ≫ f) ≫ V.ι ≫ g := by
    have haux : (L.ι ≫ U.ι ≫ f) ≫ g = (V.fromPreimage (U.ι ≫ f) ≫ V.ι) ≫ g := by
      rw [hfp]
    simpa only [Category.assoc] using haux
  have hrw : W.ι ≫ f ≫ g = e.inv ≫ V.fromPreimage (U.ι ≫ f) ≫ V.ι ≫ g := by
    rw [hWι]
    simp only [Category.assoc]
    rw [hfp2]
  rw [hrw]
  exact hfinal

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-! ### Pointed base changes of the situation -/

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_RelativelyPureModules
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Base change along an unpointed morphism of bases, and the relative form of Stacks 0CVE

The closing clause of Stacks 0CVE compares universal purity relative to `Y` with purity of
*every* base change `F_{Y'}` relative to `Y'`, so the base change is taken along a morphism
`Y' ⟶ Y` carrying no point. The construction is the pointed one with the requirement on the
point dropped: a point `y'` of `Y'` is always a point above its own image, so moving the chosen
point of the situation to `g(y')` turns `(Y', y')` into a pointed algebraic space over it.
-/

end AlgebraicGeometry.Space

end
