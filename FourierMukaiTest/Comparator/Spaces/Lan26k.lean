/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.CohenMacaulay.Defs
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Dimension.Defs
import StacksFrontier.AlgebraicGeometry.Spaces.Decent
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteType
import StacksFrontier.AlgebraicGeometry.Spaces.GermPropertyAtPoint
import StacksFrontier.AlgebraicGeometry.Spaces.LocalRingDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms
import FourierMukai.AlgebraicSpace.CohenMacaulay.Equidimensional
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.LocalRingDepth

/-!
# The solution of the second-tier comparator for [Lan26k]

Each statement of `Preprints/Spaces/Lan26k.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Spaces/Lan26k.json`.
-/

namespace Lan26k

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open IsLocalRing TopologicalSpace
open FourierMukai.AlgebraicSpace

universe u

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} {a : yoneda.obj U ⟶ X.1}

/-- **Lemma 2.1**, by
`FourierMukai.AlgebraicSpace.isClosed_singleton_of_chartPoint`. -/
theorem lem_closed_points_charts (hX : IsDecentSpace B S hS X.1)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) : IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) :=
  isClosed_singleton_of_chartPoint hX ha hu hx

/-- **Remark 2.3**, by
`FourierMukai.AlgebraicSpace.isGreatest_dimensionAtPoint_yonedaSpace`. -/
theorem rmk_equidimensional_schemes_dimension_at_a_point {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts (yonedaSpace B S hS U)}
    (hu : ChartPoint B S hS U (𝟙 _) u x) :
    IsGreatest {d | ∃ Z ∈ irreducibleComponents ((BigFppfOver.toScheme B S hS).obj U),
      u ∈ Z ∧ topologicalKrullDim Z = d}
      (dimensionAtPoint B S hS (yonedaSpace B S hS U).1 (yonedaSpace B S hS U).2 x) :=
  isGreatest_dimensionAtPoint_yonedaSpace g hu

/-- **Remark 2.3**, by
`IsGenericPoint.eq_of_mem_irreducibleComponents`. -/
theorem rmk_equidimensional_schemes_generic_points {T : Type*} [TopologicalSpace T] {x : T}
    {Z W : Set T} (hx : IsGenericPoint x Z) (hZ : Z ∈ irreducibleComponents T)
    (hW : W ∈ irreducibleComponents T) (hxW : x ∈ W) : W = Z :=
  hx.eq_of_mem_irreducibleComponents hZ hW hxW

/-- **Remark 2.3**, by
`FourierMukai.AlgebraicSpace.isEquidimensional_yonedaSpace_iff`. -/
theorem rmk_equidimensional_schemes_schemes {k : Type u} [Field k]
    (g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    IsEquidimensional (yonedaSpace B S hS U) ↔
      Equidimensional ((BigFppfOver.toScheme B S hS).obj U) :=
  isEquidimensional_yonedaSpace_iff g

/-- **Remark 2.3**, by
`FourierMukai.AlgebraicSpace.isEquidimensional_iff_of_isDecentSpace`. -/
theorem rmk_equidimensional_schemes_decent_spaces (hX : IsDecentSpace B S hS X.1) :
    IsEquidimensional X ↔ ∀ x : Pts X, topologicalKrullDimAt (Pts X) x =
      topologicalKrullDim (Pts X) :=
  isEquidimensional_iff_of_isDecentSpace hX

/-- **Lemma 2.4**, by
`FourierMukai.AlgebraicSpace.topologicalKrullDim_le_dimension`. -/
theorem lem_dimension_charts1_inequality
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) ≤ dimension B S hS X.1 X.2 :=
  topologicalKrullDim_le_dimension ha

/-- **Lemma 2.4**, by
`FourierMukai.AlgebraicSpace.topologicalKrullDim_eq_dimension_of_surjective`. -/
theorem lem_dimension_charts1_equality
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    (hs : Function.Surjective (pointsMap B S hS _ a)) :
    topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj U) = dimension B S hS X.1 X.2 :=
  topologicalKrullDim_eq_dimension_of_surjective ha hs

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f : X ⟶ FourierMukai.AlgebraicSpace.fieldSpace hS hk σ}

/-- **Lemma 2.4**, by
`FourierMukai.AlgebraicSpace.isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint`. -/
theorem lem_dimension_charts2 (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x)
    (hx : IsClosedPt x) :
    IsClosed ({u} : Set ((BigFppfOver.toScheme B S hS).obj U)) ∧
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
        dimensionAtPoint B S hS X.1 X.2 x :=
  isClosed_and_ringKrullDim_stalk_eq_dimensionAtPoint hX hf ha hu hx

/-- **Lemma 2.4**, by
`FourierMukai.AlgebraicSpace.exists_isClosedPt_and_ringKrullDim_stalk_eq`. -/
theorem lem_dimension_charts3 (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj U)]
    {Z W : Set ((BigFppfOver.toScheme B S hS).obj U)} (hZ : Z ∈ irreducibleComponents _)
    (hW : IsOpen W) (hWZ : (Z ∩ W).Nonempty) :
    ∃ u ∈ W ∩ Z, (∀ Z' ∈ irreducibleComponents _, u ∈ Z' → Z' = Z) ∧
      (∃ x : Pts X, IsClosedPt x ∧ ChartPoint B S hS U a u x) ∧
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
        topologicalKrullDim Z :=
  exists_isClosedPt_and_ringKrullDim_stalk_eq hX hf ha hZ hW hWZ

/-- **Lemma 3.3**, by
`AlgebraicGeometry.Space.depth_stalk_eq_and_ringKrullDim_stalk_eq`. -/
theorem lem_local_depth_dimension
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {V : BigFppfOver B S hS} {b : yoneda.obj V ⟶ X.1}
    (hb : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) b)
    {x : Pts X} {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a u x)
    {v : (BigFppfOver.toScheme B S hS).obj V} (hv : ChartPoint B S hS V b v x) :
    Module.depth (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      Module.depth (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) (maximalIdeal _)
        (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) ∧
    ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) =
      ringKrullDim (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) :=
  depth_stalk_eq_and_ringKrullDim_stalk_eq X.2 hN ha hb hu hv

/-- **Remark 6.2**, by
`FourierMukai.AlgebraicSpace.isCohenMacaulayAt_iff_of_chartPoint`. -/
theorem remark_6_2_first_sentence
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (ha : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) a)
    {u : (BigFppfOver.toScheme B S hS).obj U} {x : Pts X} (hu : ChartPoint B S hS U a u x) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulayAt X x ↔ Module.IsMaximalCohenMacaulay
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)
      (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) :=
  isCohenMacaulayAt_iff_of_chartPoint hN ha hu

/-- **Remark 6.2**, by
`FourierMukai.AlgebraicSpace.isCohenMacaulayAt_iff_hasPropertyAtPoint`. -/
theorem remark_6_2_second_sentence
    (hN : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (x : Pts X) : FourierMukai.AlgebraicSpace.IsCohenMacaulayAt X x ↔ HasPropertyAtPoint B S hS X.1
      x fun Y ↦
      Module.IsMaximalCohenMacaulay (Y.scheme.presheaf.stalk Y.point)
        (Y.scheme.presheaf.stalk Y.point) :=
  isCohenMacaulayAt_iff_hasPropertyAtPoint hN x

/-- **Lemma 6.3**, by
`FourierMukai.AlgebraicSpace.isOpen_isCohenMacaulayAt`. -/
theorem lem_cm_closed_points_openness (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsOpen {x : Pts X | FourierMukai.AlgebraicSpace.IsCohenMacaulayAt X x} :=
  isOpen_isCohenMacaulayAt hf

/-- **Lemma 6.3**, by
`FourierMukai.AlgebraicSpace.isCohenMacaulay_iff_forall_isClosedPt`. -/
theorem lem_cm_closed_points_closed_points (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) :
    FourierMukai.AlgebraicSpace.IsCohenMacaulay X ↔ ∀ x : Pts X, IsClosedPt x →
      FourierMukai.AlgebraicSpace.IsCohenMacaulayAt X x :=
  isCohenMacaulay_iff_forall_isClosedPt hX hf

/-- **Lemma 6.4**, by
`FourierMukai.AlgebraicSpace.isGreatest_localRingDepth_dimension`. -/
theorem lem_max_closed_depth [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hXc : IsQuasiCompactSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom) :
    IsGreatest {d : WithBot ℕ∞ | ∃ x : Pts X, IsClosedPt x ∧ AlgebraicGeometry.Space.localRingDepth
      B S hS x = d}
      (dimension B S hS X.1 X.2) :=
  isGreatest_localRingDepth_dimension hX hXc hf

/-- **Lemma 6.13**, by
`FourierMukai.AlgebraicSpace.dimension_eq_and_isEquidimensional`. -/
theorem lem_equidimensional_closed_points [Nonempty (Pts X)] (hX : IsDecentSpace B S hS X.1)
    (hf : IsLocallyOfFiniteType B S hS f.hom) {e : ℕ∞}
    (he : ∀ z : Pts X, IsClosedPt z → localRingDimension B S hS z = e) :
    dimension B S hS X.1 X.2 = e ∧ IsEquidimensional X :=
  dimension_eq_and_isEquidimensional hX hf he

/-- **Lemma 6.14**, by
`FourierMukai.AlgebraicSpace.isEquidimensional_of_isCohenMacaulay`. -/
theorem lem_connected_cm_equidimensional [PreconnectedSpace (Pts X)]
    (hX : IsDecentSpace B S hS X.1) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hCM : FourierMukai.AlgebraicSpace.IsCohenMacaulay X) : IsEquidimensional X :=
  isEquidimensional_of_isCohenMacaulay hX hf hCM

end

end Lan26k
