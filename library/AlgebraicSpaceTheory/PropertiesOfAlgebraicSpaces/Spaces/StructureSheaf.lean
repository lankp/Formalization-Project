/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/StructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# The structure sheaf on the small étale site of an algebraic space

Let `B` be a big fppf site containing a scheme `S` and let `F` be a presheaf on the big fppf
site of `S`.  The *structure presheaf* of the small étale site of `F` assigns to an étale
chart `φ : yoneda.obj U ⟶ F` the ring `Γ(U, 𝒪_U)` of global regular functions on the scheme
underlying `U`, with the canonical pullback maps as restrictions.  It is a sheaf of
commutative rings, which is étale descent of functions read on the charts of `F`.

Two ingredients carry the proof, and the first of them is the reusable one.  The étale charts
of `F` are closed under fibre products: a fibre product of two charts is computed in the
scheme charts of `F`, where the projection away from a chart is a base change of a morphism
between charts, hence étale, and composing it with a chart gives a chart again.  So the small
étale site has fibre products and all of `Space.SmallEtale.toOver`,
`Space.SmallEtale.toSchemes` and the canonical functor to all schemes preserve them.  The
second ingredient is that the canonical functor to all schemes carries a covering family of
charts to an étale, hence fpqc, covering family, which is exactly the étale condition built
into `AlgebraicGeometry.Space.SmallEtale.IsCovering`.  Those two make that functor continuous
for the small étale topology and the fpqc topology, and the structure presheaf is the
restriction along it of the global-functions presheaf of all schemes, an fpqc sheaf by
`DCAG.Sites.isSheaf_fpqcTopology_globalSections`.

## Main definitions

* `AlgebraicGeometry.Space.structurePresheaf` is the presheaf of global regular functions on
  the étale charts of `F`.
* `AlgebraicGeometry.Space.structureSheaf` is it, packaged as a sheaf of commutative rings.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.instHasPullbacks` and the three accompanying
  preservation instances: the small étale site of `F` has fibre products and they are the
  fibre products of the underlying schemes.
* `AlgebraicGeometry.Space.SmallEtale.isContinuous_toScheme`: the canonical functor from the
  small étale site of `F` to all schemes is continuous for the fpqc topology.

## Implementation notes

The closure of the étale charts under fibre products does **not** need `F` to be an algebraic
space, and neither does the sheaf condition: the étale-chart condition already carries
representability of each chart, so the two inputs — cancellation of étale charts
(`AlgebraicGeometry.Space.etale_of_comp_etale_chart`) and composition of an étale morphism of
the site with an étale chart (`AlgebraicGeometry.Space.etale_comp_of_scheme`, part (1) of Stacks
03EC) — are available with no hypothesis on `F`, and the diagonal of `F` never enters.

Stacks 03G6 states the result for an algebraic space, and both forms are provided: the primed
`structurePresheaf_isSheaf'` and `structureSheaf'` are the general statements, with no
algebraicity hypothesis, and the unprimed `structurePresheaf_isSheaf` and `structureSheaf` —
which carry the tag — keep 03G6's own hypothesis in its original binder position, discarding
it, so
that dependent results written against 03G6 apply them positionally. Keeping only the general
form would have been a silent signature change: an application passing the algebraicity
hypothesis fails to elaborate against it.

Mathlib's `CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget` is not applicable to a presheaf
of rings on the small étale site, because it asks the morphisms of the coefficient category to
live in the universe `max u v` of the site, which `CommRingCat.{u}` over a site with objects in
`Type (u + 1)` fails.  `DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget` is the replacement:
it reflects the limit defining the sheaf condition along the forgetful functor, which is
possible because the limit over a covering sieve of the underlying presheaf of types exists and
is therefore small.  It is the `CommRingCat` counterpart of
`DCAG.Sites.isSheaf_ringCat_of_isSheaf_forget`, which proves the same thing for `RingCat` by
amalgamating elementwise instead; Stacks 03G6 is stated for `CommRingCat`, so the
limit-reflection form is the one used here.

`DCAG.Sites.isContinuous_toGrothendieck_of_le_comap` is the form of continuity needed for a
site presented by covering families.  Mathlib's
`CategoryTheory.Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy` asks the source
precoverage itself to be stable under base change, which for the small étale site would mean
base-changing a *chosen* covering family of the big fppf site and staying chosen.  That is
avoided by applying Mathlib's lemma to the comapped precoverage — which is stable under base
change for free — and then descending along `CategoryTheory.Precoverage.toGrothendieck_mono`,
so that only the inequality of precoverages is needed.

## References

* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂ u

namespace DCAG.Sites

/-- A functor is continuous for a topology generated by a precoverage as soon as it preserves
fibre products and the image of every presieve of the precoverage generates a covering sieve.

This is weaker in its hypotheses than
`CategoryTheory.Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy`, which asks the
source precoverage to be stable under base change: that lemma is applied here to the
precoverage comapped from the target, which is stable under base change because the functor
preserves fibre products, and the conclusion is transported to the smaller topology generated
by `J`. -/
theorem isContinuous_toGrothendieck_of_le_comap
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    [HasPullbacks C] [HasPullbacks D] (J : Precoverage C) (K : GrothendieckTopology D)
    (G : C ⥤ D) [PreservesLimitsOfShape WalkingCospan G]
    (hJ : J ≤ K.toPrecoverage.comap G) : G.IsContinuous J.toGrothendieck K := by
  refine ⟨fun P => ?_⟩
  apply (isSheaf_iff_isSheaf_of_type _ _).mp
  have : G.IsContinuous (K.toPrecoverage.comap G).toGrothendieck
      K.toPrecoverage.toGrothendieck :=
    Functor.isContinuous_toGrothendieck_of_pullbacksPreservedBy G _ K.toPrecoverage le_rfl
  refine Presheaf.IsSheaf.of_le (Precoverage.toGrothendieck_mono hJ)
    (G.op_comp_isSheaf_of_isSheaf _ K.toPrecoverage.toGrothendieck P.obj ?_)
  exact Presheaf.IsSheaf.of_le (GrothendieckTopology.toGrothendieck_toPrecoverage_le K) P.property

/-- A presheaf of commutative rings whose underlying presheaf of types is a sheaf is a sheaf.

The sheaf condition is a limit over each covering sieve, and the forgetful functor to types
reflects that limit: it exists in types by hypothesis, so it is small, and the forgetful functor
preserves it.  This is the `CommRingCat` counterpart of
`DCAG.Sites.isSheaf_ringCat_of_isSheaf_forget`, and like it carries no universe restriction
relating the site to the coefficients. -/
theorem isSheaf_commRingCat_of_isSheaf_forget {C : Type (u + 1)} [Category.{u} C]
    (J : GrothendieckTopology C) (P : Cᵒᵖ ⥤ CommRingCat.{u})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{u})) :
    Presheaf.IsSheaf J P := by
  rw [Presheaf.isSheaf_iff_isLimit]
  have h' : Presheaf.IsSheaf J (P ⋙ CategoryTheory.forget CommRingCat.{u}) :=
    (isSheaf_iff_isSheaf_of_type _ _).2 h
  rw [Presheaf.isSheaf_iff_isLimit] at h'
  intro X R hR
  obtain ⟨t⟩ := h' R hR
  let D := R.arrows.diagram.op ⋙ P
  have : HasLimit (D ⋙ CategoryTheory.forget CommRingCat.{u}) := ⟨_, t⟩
  have : Small.{u} (D ⋙ CategoryTheory.forget CommRingCat.{u}).sections :=
    (Types.hasLimit_iff_small_sections _).mp inferInstance
  have : PreservesLimit D (CategoryTheory.forget CommRingCat.{u}) :=
    preservesLimit_of_preserves_limit_cone (CommRingCat.limitConeIsLimit D)
      (Types.Small.limitConeIsLimit _)
  have : ReflectsLimit D (CategoryTheory.forget CommRingCat.{u}) :=
    reflectsLimit_of_reflectsIsomorphisms D (CategoryTheory.forget CommRingCat.{u})
  exact ⟨isLimitOfReflects (CategoryTheory.forget CommRingCat.{u}) t⟩

end DCAG.Sites

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Fibre products of étale charts -/

/-- Being an étale chart of `F` is invariant under isomorphism of scheme charts, because the
representable étale morphisms to `F` are closed under isomorphism. -/
instance isEtaleChart_isClosedUnderIsomorphisms :
    (IsEtaleChart B S hS F).IsClosedUnderIsomorphisms :=
  inferInstanceAs (((MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf.costructuredArrowObj
      yoneda (X := F)).IsClosedUnderIsomorphisms)

/-- A fibre product of two étale charts of `F`, formed in the scheme charts of `F`, is again an
étale chart: the projection to the first factor is a base change of the morphism of charts
induced by the second, hence étale by part (2) of Stacks 03EC and stability of étaleness under
base change, and part (1) of Stacks 03EC composes it with a chart to give a chart. -/
instance isEtaleChart_isClosedUnderLimitsOfShape_walkingCospan :
    (IsEtaleChart B S hS F).IsClosedUnderLimitsOfShape WalkingCospan := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  intro X hX
  obtain ⟨D, hD⟩ := hX
  set G := BigFppfOver.toScheme B S hS
  let pl := limit.π D WalkingCospan.left
  have hpb : IsPullback (G.map pl.left) (G.map (limit.π D WalkingCospan.right).left)
      (G.map (D.map WalkingCospan.Hom.inl).left)
      (G.map (D.map WalkingCospan.Hom.inr).left) :=
    IsPullback.of_isLimit_cone
      (isLimitOfPreserves (CostructuredArrow.proj yoneda F ⋙ G) (limit.isLimit D))
  have hr : Etale (G.map (D.map WalkingCospan.Hom.inr).left) :=
    etale_of_comp_etale_chart B S hS (hD WalkingCospan.right) (hD WalkingCospan.one)
      (D.map WalkingCospan.Hom.inr).w
  have hpl : Etale (G.map pl.left) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb.flip hr
  change (MorphismProperty.presheaf (MorphismProperty.inverseImage
    (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) G)) (limit D).hom
  rw [show (limit D).hom = yoneda.map pl.left ≫ (D.obj WalkingCospan.left).hom by
    simp [pl]]
  exact etale_comp_of_scheme B S hS pl.left (D.obj WalkingCospan.left).hom hpl
    (hD WalkingCospan.left)

namespace SmallEtale

/-- The small étale site of `F` has fibre products. -/
instance instHasPullbacks : HasPullbacks (SmallEtale B S hS F) :=
  inferInstanceAs (HasPullbacks (IsEtaleChart B S hS F).FullSubcategory)

/-- The inclusion of the étale charts into all scheme charts of `F` creates fibre products. -/
noncomputable instance instCreatesPullbacksInclusion :
    CreatesLimitsOfShape WalkingCospan (inclusion B S hS F) :=
  inferInstanceAs (CreatesLimitsOfShape WalkingCospan (IsEtaleChart B S hS F).ι)

/-- The object of the big fppf site of `S` underlying a fibre product of étale charts is the
fibre product of the underlying objects. -/
instance instPreservesPullbacksToOver :
    PreservesLimitsOfShape WalkingCospan (toOver B S hS F) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (inclusion B S hS F ⋙ CostructuredArrow.proj yoneda F))

/-- The scheme underlying a fibre product of étale charts is the fibre product of the
underlying schemes. -/
instance instPreservesPullbacksToSchemes :
    PreservesLimitsOfShape WalkingCospan (toSchemes B S hS F) :=
  inferInstanceAs (PreservesLimitsOfShape WalkingCospan
    (toOver B S hS F ⋙ BigFppfOver.forget B S hS))

/-! ### Continuity of the canonical functor to all schemes -/

/-- A covering family of étale charts of `F` has, as a family of morphisms of schemes, a sieve
generating an fpqc covering sieve: it is an étale covering family by the definition of
`AlgebraicGeometry.Space.SmallEtale.IsCovering`, and the étale topology is coarser than the
fpqc topology. -/
theorem precoverage_le_comap_fpqcTopology :
    precoverage B S hS F ≤
      Scheme.fpqcTopology.toPrecoverage.comap (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS) := by
  intro X R hR
  obtain ⟨E, rfl, hE⟩ := hR
  rw [Precoverage.mem_comap_iff, GrothendieckTopology.mem_toPrecoverage_iff,
    ← PreZeroHypercover.presieve₀_map]
  exact DCAG.Sites.etaleTopology_le_fpqcTopology _
    (Precoverage.generate_mem_toGrothendieck hE.2)

/-- The canonical functor from the small étale site of `F` to all schemes is continuous for the
small étale topology of `F` and the fpqc topology: it preserves fibre products and carries
covering families of charts to fpqc covering families. -/
theorem isContinuous_toScheme :
    (toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).IsContinuous
      (topology B S hS F) Scheme.fpqcTopology :=
  DCAG.Sites.isContinuous_toGrothendieck_of_le_comap _ _ _
    (precoverage_le_comap_fpqcTopology B S hS F)

end SmallEtale

/-! ### The structure sheaf -/

/-- The presheaf of global regular functions on the étale charts of `F`: the chart
`φ : yoneda.obj U ⟶ F` is sent to `Γ(U, 𝒪_U)`, with the canonical pullback maps on global
sections as restrictions. -/
def structurePresheaf : (SmallEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{u} :=
  (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).op ⋙ Scheme.Γ

/-- Global regular functions on the étale charts of `F` form a sheaf of types for the small
étale topology: the canonical functor to all schemes is continuous for the fpqc topology, and
global functions are an fpqc sheaf on all schemes. -/
theorem isSheaf_globalSections :
    Presieve.IsSheaf (SmallEtale.topology B S hS F)
      (structurePresheaf B S hS F ⋙ CategoryTheory.forget CommRingCat.{u}) :=
  have := SmallEtale.isContinuous_toScheme B S hS F
  (SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf_type
    (SmallEtale.topology B S hS F) DCAG.Sites.isSheaf_fpqcTopology_globalSections

/-- Global regular functions form a sheaf of commutative rings on the small étale site of an
arbitrary presheaf.

This is the general form of `structurePresheaf_isSheaf` (Stacks 03G6), which it proves: the
`AlgebraicGeometry.IsAlgebraicSpace` hypothesis of 03G6 is genuinely unnecessary, because the
étale-chart condition already bundles representability of each chart and the diagonal never
enters the argument. See the implementation notes. -/
theorem structurePresheaf_isSheaf' :
    Presheaf.IsSheaf (SmallEtale.topology B S hS F) (structurePresheaf B S hS F) :=
  DCAG.Sites.isSheaf_commRingCat_of_isSheaf_forget _ _ (isSheaf_globalSections B S hS F)

/-- The structure sheaf of commutative rings on the small étale site of an arbitrary presheaf
`F`. This is the general form of `structureSheaf`, which needs no algebraicity hypothesis. -/
def structureSheaf' : Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u} :=
  ⟨structurePresheaf B S hS F, structurePresheaf_isSheaf' B S hS F⟩

/-- The structure sheaf of commutative rings on the small étale site of the algebraic space `F`.

Stated with 03G6's own hypotheses, in their original binder order, so that a ringed site built on
it applies this positionally; `structureSheaf'` is the general form, and the two are equal by
`rfl`. -/
@[stacks 03G7 "the structure sheaf of an algebraic space"]
def structureSheaf (_hF : IsAlgebraicSpace B S hS F) :
    Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u} :=
  structureSheaf' B S hS F

/-- The structure sheaf of the small étale site of `F` has the presheaf of global regular
functions as its underlying presheaf. -/
@[simp]
theorem structureSheaf'_obj :
    (structureSheaf' B S hS F).obj = structurePresheaf B S hS F := rfl

/-- The structure sheaf of the small étale site of an algebraic space `F` has the presheaf of
global regular functions as its underlying presheaf. -/
@[simp]
theorem structureSheaf_obj (hF : IsAlgebraicSpace B S hS F) :
    (structureSheaf B S hS F hF).obj = structurePresheaf B S hS F := rfl

end AlgebraicGeometry.Space

end
