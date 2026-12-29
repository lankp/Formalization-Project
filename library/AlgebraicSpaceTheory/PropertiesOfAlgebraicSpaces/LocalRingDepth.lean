/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The depth of the local rings of an algebraic space

Let $X$ be a locally Noetherian algebraic space and $x \in |X|$.  For an étale morphism
$a : U \to X$ from a scheme and a point $u$ of $U$ above $x$, the depth and the Krull dimension of
$\mathcal{O}_{U,u}$ do not depend on $(U, u)$.

## Main results

* `AlgebraicGeometry.Scheme.depth_stalk_eq_of_etale`: an étale morphism of schemes preserves the
  depth of Noetherian local rings (Stacks 039T).
* `AlgebraicGeometry.Space.depth_stalk_eq_and_ringKrullDim_stalk_eq`: depth and dimension of the
  local ring at a point of a chart depend only on the point of the space.
* `AlgebraicGeometry.Space.localRingDepth_eq_of_chartPoint`: `localRingDepth` is computed on every
  étale chart.
* `AlgebraicGeometry.Space.localRingDepth_le_localRingDimension`: the depth is at most the
  dimension.
* `AlgebraicGeometry.Space.localRingDimension_ne_top`,
  `AlgebraicGeometry.Space.localRingDepth_ne_top`: both are finite.

## Implementation notes

The Krull dimension of the local ring at a point is AxiomMath's
`AlgebraicGeometry.Space.localRingDimension` (Stacks 04NA), and its depth is
`AlgebraicGeometry.Space.localRingDepth`, defined with the Cohen–Macaulay algebraic spaces in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/CohenMacaulay/Defs.lean`.  Depth is
AxiomMath's `Module.depth` (Stacks
00LI).  Both take values in `ℕ∞`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 3.3 and Definition 3.4.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 00LI, 039N, 039T, 04N1, 04N2, 04NA,
  0BAM.

## Tags

algebraic space, depth, Krull dimension, étale local
-/

public section

open CategoryTheory IsLocalRing

universe u

namespace AlgebraicGeometry

namespace Scheme

variable {U V : Scheme.{u}} (f : U ⟶ V) [Etale f] (u : U)

/-- Along an étale morphism, the local ring at a point is Noetherian exactly when the local ring at
its image is: the homomorphism of local rings is essentially of finite type and faithfully flat. -/
theorem isNoetherianRing_stalk_iff_of_etale :
    IsNoetherianRing (V.presheaf.stalk (f u)) ↔ IsNoetherianRing (U.presheaf.stalk u) := by
  algebraize [(f.stalkMap u).hom]
  have : Algebra.EssFiniteType (V.presheaf.stalk (f u)) (U.presheaf.stalk u) :=
    LocallyOfFiniteType.stalkMap f u
  have : Module.FaithfullyFlat (V.presheaf.stalk (f u)) (U.presheaf.stalk u) :=
    have : Module.Flat (V.presheaf.stalk (f u)) (U.presheaf.stalk u) := Flat.stalkMap f u
    have : IsLocalHom (algebraMap (V.presheaf.stalk (f u)) (U.presheaf.stalk u)) :=
      f.toLRSHom.prop u
    .of_flat_of_isLocalHom
  refine ⟨fun _ ↦ Algebra.EssFiniteType.isNoetherianRing (V.presheaf.stalk (f u)) _, fun _ ↦ ?_⟩
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
    (A := U.presheaf.stalk u) (isNoetherian_of_linearEquiv
      (Algebra.TensorProduct.rid (V.presheaf.stalk (f u)) (U.presheaf.stalk u)
        (U.presheaf.stalk u)).symm.toLinearEquiv)

/-- **An étale morphism preserves the depth of Noetherian local rings** (Stacks 039T, AxiomMath's
`RingHom.depth_eq_of_isEtaleLocalHom`). -/
theorem depth_stalk_eq_of_etale [IsNoetherianRing (V.presheaf.stalk (f u))] :
    Module.depth (V.presheaf.stalk (f u)) (maximalIdeal (V.presheaf.stalk (f u)))
        (V.presheaf.stalk (f u)) =
      Module.depth (U.presheaf.stalk u) (maximalIdeal (U.presheaf.stalk u))
        (U.presheaf.stalk u) := by
  have : IsNoetherianRing (U.presheaf.stalk u) := (isNoetherianRing_stalk_iff_of_etale f u).1 ‹_›
  exact RingHom.depth_eq_of_isEtaleLocalHom (f.stalkMap u).hom
    ⟨Flat.stalkMap f u, FormallyUnramified.stalkMap f u, LocallyOfFiniteType.stalkMap f u⟩

end Scheme

/-- Having a Noetherian local ring of depth `d` is an étale-local property of germs of schemes
(Stacks 04N1). -/
theorem GermOfScheme.isEtaleLocal_depth_stalk_eq (d : ℕ∞) :
    GermOfScheme.IsEtaleLocal fun X : GermOfScheme.{u} ↦
      IsNoetherianRing (X.scheme.presheaf.stalk X.point) ∧
        Module.depth (X.scheme.presheaf.stalk X.point)
          (maximalIdeal (X.scheme.presheaf.stalk X.point))
          (X.scheme.presheaf.stalk X.point) = d := by
  have key {U V : Scheme.{u}} (f : U ⟶ V) [Etale f] (u : U) :
      (IsNoetherianRing (V.presheaf.stalk (f u)) ∧ Module.depth (V.presheaf.stalk (f u))
        (maximalIdeal (V.presheaf.stalk (f u))) (V.presheaf.stalk (f u)) = d) ↔
      (IsNoetherianRing (U.presheaf.stalk u) ∧ Module.depth (U.presheaf.stalk u)
        (maximalIdeal (U.presheaf.stalk u)) (U.presheaf.stalk u) = d) := by
    rw [← Scheme.isNoetherianRing_stalk_iff_of_etale f u]
    exact and_congr_right fun _ ↦ by rw [Scheme.depth_stalk_eq_of_etale f u]
  intro X Y f hf
  obtain ⟨g, -, hg⟩ := hf
  have h := (key g.hom ⟨X.point, g.mem_source⟩).trans
    (key (Scheme.Opens.ι g.source) ⟨X.point, g.mem_source⟩).symm
  rw [g.map_point] at h
  exact h

namespace Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Lemma 3.3** (`lem:local-depth-dimension`).  Let `F` be a locally Noetherian algebraic space.
For étale morphisms `a : U ⟶ F` and `b : V ⟶ F` from schemes and points `u` of `U` and `v` of `V`
above the same point of `F`, the local rings of `U` at `u` and of `V` at `v` have the same depth and
the same Krull dimension.

Source statement: Let $X$ be a locally Noetherian algebraic space.  Choose $x\in|X|$.  If
$a\colon U\to X$ is an étale morphism from a scheme and $u\in U$ maps to $x$, then
$\operatorname{depth}(\mathcal{O}_{U,u})$ and $\dim(\mathcal{O}_{U,u})$ are independent of the pair
$(U,u)$.

The dimension is AxiomMath's `AlgebraicGeometry.Space.localRingDimension_eq_of_chartPoint` (Stacks
0BAM); for the depth, AxiomMath's `AlgebraicGeometry.Space.chart_germ_property_iff` (Stacks 04N2)
is applied to the étale-local property `GermOfScheme.isEtaleLocal_depth_stalk_eq`. -/
@[paper Lan26k "lem:local-depth-dimension"]
theorem depth_stalk_eq_and_ringKrullDim_stalk_eq (hF : IsAlgebraicSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {x : points B S hS F} {U V : BigFppfOver B S hS} {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ F}
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a u x)
    {v : (BigFppfOver.toScheme B S hS).obj V} (hv : ChartPoint B S hS V b v x) :
    Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      Module.depth (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) ∧
    ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) := by
  refine ⟨?_, (localRingDimension_eq_of_chartPoint B S hS hF U a ha u x hu).symm.trans
    (localRingDimension_eq_of_chartPoint B S hS hF V b hb v x hv)⟩
  obtain ⟨p, rfl, hp⟩ := hu
  obtain ⟨q, rfl, hq⟩ := hv
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) hF).1 hN
      U a ha
  exact ((chart_germ_property_iff B S hS hF a b ha hb p q (hp.trans hq.symm) _
    (GermOfScheme.isEtaleLocal_depth_stalk_eq _)).1 ⟨inferInstance, rfl⟩).2.symm

/-- The depth of the local ring of a locally Noetherian algebraic space at a point is the depth of
the local ring of any étale chart at any point above it. -/
theorem localRingDepth_eq_of_chartPoint (hF : IsAlgebraicSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    {x : points B S hS F} {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ F}
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a u x) :
    localRingDepth B S hS x =
      Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) := by
  refine le_antisymm (sInf_le ⟨U, a, u, ha, hu, rfl⟩) (le_sInf ?_)
  rintro _ ⟨V, b, v, hb, hv, rfl⟩
  exact (depth_stalk_eq_and_ringKrullDim_stalk_eq hF hN ha hb hu hv).1.le

/-- The depth of the local ring of a locally Noetherian algebraic space at a point is at most its
Krull dimension. -/
theorem localRingDepth_le_localRingDimension (hF : IsAlgebraicSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : points B S hS F) : localRingDepth B S hS x ≤ localRingDimension B S hS x := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS F hF x
  have hu : ChartPoint B S hS U a (schemePoint B S hS U p) x := ⟨p, rfl, hp⟩
  rw [← WithBot.coe_le_coe, localRingDimension_eq_of_chartPoint B S hS hF U a ha _ x hu,
    localRingDepth_eq_of_chartPoint hF hN ha hu]
  exact Module.depth_le_ringKrullDim _

/-- The Krull dimension of the local ring of a locally Noetherian algebraic space at a point is
finite. -/
theorem localRingDimension_ne_top (hF : IsAlgebraicSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : points B S hS F) : localRingDimension B S hS x ≠ ⊤ := by
  obtain ⟨U, a, ha, p, hp⟩ := exists_etale_chart_at_point B S hS F hF x
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) hF).1 hN
      U a ha
  have h := localRingDimension_eq_of_chartPoint B S hS hF U a ha _ x ⟨p, rfl, hp⟩
  exact fun htop ↦ (ringKrullDim_lt_top (R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk
    (schemePoint B S hS U p))).ne (h.symm.trans (congrArg _ htop))

/-- The depth of the local ring of a locally Noetherian algebraic space at a point is finite. -/
theorem localRingDepth_ne_top (hF : IsAlgebraicSpace B S hS F)
    (hN : HasEtaleLocalProperty B S hS F (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : points B S hS F) : localRingDepth B S hS x ≠ ⊤ :=
  ne_top_of_le_ne_top (localRingDimension_ne_top hF hN x)
    (localRingDepth_le_localRingDimension hF hN x)

end Space

end AlgebraicGeometry
