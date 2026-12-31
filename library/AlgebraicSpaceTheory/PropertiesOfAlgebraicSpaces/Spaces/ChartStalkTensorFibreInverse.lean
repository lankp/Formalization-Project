/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartStalkTensorFibreInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineSectionDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction

/-!
# The inverse of the comparison of stalks at a geometric point and on a chart

Let $F$ be a quasi-coherent $𝒪_X$-module, let $V$ be a small étale neighbourhood of a geometric
point $x̄$ with chart $U$ and point $u$, and let $W ∋ u$ be an affine open of $U$. This file
constructs a map $F_{x̄} → F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$. A section over a small étale neighbourhood is
restricted to an affine one that maps to $W$, where `AlgebraicGeometry.Space.affineSectionDesc`
applies.

## Main definitions

* `AlgebraicGeometry.Space.chartStalkTensorFibreInverse`: the map above.
* `AlgebraicGeometry.Space.chartStalkTensorFibreComparison`: the canonical map in the other
  direction, over the fibre of the structure sheaf.

## Main results

* `AlgebraicGeometry.Space.affineSectionDesc_eq_of_over`: the element given by a section does not
  depend on the affine neighbourhood.
* `AlgebraicGeometry.Space.chartStalkTensorFibreInverse_germ`,
  `AlgebraicGeometry.Space.chartStalkTensorFibreComparison_germ`: the values of the two maps on
  germs.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- Restriction of sections along two morphisms of small étale neighbourhoods is restriction along
the composite. -/
theorem map_comp_apply_neighborhood {x : GeometricPoint B S hS X}
    (F : Modules.{u, u} B S hS X hX) {N M P : SmallEtaleNeighborhood x}
    (f : N ⟶ M) (g : M ⟶ P) (s : F.val.obj (op P.chart)) :
    F.val.map f.hom.op (F.val.map g.hom.op s) = F.val.map (f ≫ g).hom.op s := by
  refine Eq.trans (ConcreteCategory.comp_apply (F.val.presheaf.map g.hom.op)
    (F.val.presheaf.map f.hom.op) s).symm ?_
  exact ConcreteCategory.congr_hom (F.val.presheaf.map_comp g.hom.op f.hom.op).symm s

include hX in
/-- Each small étale neighbourhood of a geometric point is refined by an affine one that also maps
to the neighbourhood given by an open $W$ of a chart. -/
theorem exists_affineNeighborhoodOver {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (N : SmallEtaleNeighborhood x) :
    ∃ (M : SmallEtaleNeighborhood x) (_ : M ⟶ N)
      (_ : M ⟶ chartOpenNeighborhood B S hS V W hw), IsAffine (chartScheme M.chart) := by
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS X hX x
  obtain ⟨M₀, a, b, -⟩ :=
    IsCofilteredOrEmpty.cone_objs N (chartOpenNeighborhood B S hS V W hw)
  obtain ⟨M, g, hMaff⟩ := exists_smallEtaleNeighborhoodHom_isAffine B S hS ⟨X, hX⟩ x M₀
  exact ⟨M, g ≫ a, g ≫ b, hMaff⟩

include hX in
/-- An affine small étale neighbourhood that refines a given one and maps to the neighbourhood given
by an open $W$ of a chart. -/
noncomputable def affineOverNbhd {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (N : SmallEtaleNeighborhood x) :
    SmallEtaleNeighborhood x :=
  (exists_affineNeighborhoodOver B S hS hX V W hw N).choose

/-- The morphism from `AlgebraicGeometry.Space.affineOverNbhd` to the given small étale
neighbourhood. -/
noncomputable def affineOverHom {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (N : SmallEtaleNeighborhood x) :
    affineOverNbhd B S hS hX V W hw N ⟶ N :=
  (exists_affineNeighborhoodOver B S hS hX V W hw N).choose_spec.choose

/-- The morphism from `AlgebraicGeometry.Space.affineOverNbhd` to the neighbourhood given by $W$. -/
noncomputable def affineOverChart {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (N : SmallEtaleNeighborhood x) :
    affineOverNbhd B S hS hX V W hw N ⟶ chartOpenNeighborhood B S hS V W hw :=
  (exists_affineNeighborhoodOver B S hS hX V W hw N).choose_spec.choose_spec.choose

/-- The chart of `AlgebraicGeometry.Space.affineOverNbhd` is affine. -/
theorem affineOverNbhd_isAffine {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (N : SmallEtaleNeighborhood x) :
    IsAffine (chartScheme (affineOverNbhd B S hS hX V W hw N).chart) :=
  (exists_affineNeighborhoodOver B S hS hX V W hw N).choose_spec.choose_spec.choose_spec

/-- Two affine small étale neighbourhoods over $W$ that map to a neighbourhood `N` give the same
element of $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$ for a section over `N`. -/
theorem affineSectionDesc_eq_of_over {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {N M M' : SmallEtaleNeighborhood x}
    (φ : M ⟶ chartOpenNeighborhood B S hS V W hw) (hM : IsAffine (chartScheme M.chart))
    (k : M ⟶ N)
    (φ' : M' ⟶ chartOpenNeighborhood B S hS V W hw) (hM' : IsAffine (chartScheme M'.chart))
    (k' : M' ⟶ N) (s : F.val.obj (op N.chart)) :
    affineSectionDesc B S hS hX V F W hw hW φ hM (F.val.map k.hom.op s) =
      affineSectionDesc B S hS hX V F W hw hW φ' hM' (F.val.map k'.hom.op s) := by
  have : IsCofiltered (SmallEtaleNeighborhood x) :=
    isCofiltered_smallEtaleNeighborhood B S hS X hX x
  obtain ⟨P, p, p', -⟩ := IsCofilteredOrEmpty.cone_objs M M'
  obtain ⟨Q, q, hq⟩ := IsCofilteredOrEmpty.cone_maps (p ≫ φ) (p' ≫ φ')
  obtain ⟨R, r, hr⟩ := IsCofilteredOrEmpty.cone_maps (q ≫ p ≫ k) (q ≫ p' ≫ k')
  obtain ⟨T, g, hTaff⟩ := exists_smallEtaleNeighborhoodHom_isAffine B S hS ⟨X, hX⟩ x R
  have h1 : (g ≫ r ≫ q ≫ p) ≫ φ = (g ≫ r ≫ q ≫ p') ≫ φ' := by
    simp only [Category.assoc, hq]
  have h2 : (g ≫ r ≫ q ≫ p) ≫ k = (g ≫ r ≫ q ≫ p') ≫ k' := by
    simp only [Category.assoc]
    simpa only [Category.assoc] using congrArg (fun m ↦ g ≫ m) hr
  have e1 := affineSectionDesc_map B S hS hX V F W hw hW
    ((g ≫ r ≫ q ≫ p) ≫ φ) hTaff φ hM (g ≫ r ≫ q ≫ p) rfl (F.val.map k.hom.op s)
  have e2 := affineSectionDesc_map B S hS hX V F W hw hW
    ((g ≫ r ≫ q ≫ p') ≫ φ') hTaff φ' hM' (g ≫ r ≫ q ≫ p') rfl (F.val.map k'.hom.op s)
  refine Eq.trans e1.symm (Eq.trans ?_ e2)
  rw [map_comp_apply_neighborhood, map_comp_apply_neighborhood, h1, h2]

/-- The map from the sections of $F$ over a small étale neighbourhood to $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$,
defined on an affine refinement over $W$. -/
noncomputable def inverseFamily {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (U : SmallEtale B S hS X) (y : (etaleSitePoint B S hS X x hX).fiber.obj U) :
    F.val.obj (op U) →+ ↥(chartZariskiFibreTensor B S hS hX V F) :=
  (affineSectionDesc B S hS hX V F W hw hW
        (affineOverChart B S hS hX V W hw ⟨U, y.1, y.2⟩)
        (affineOverNbhd_isAffine B S hS hX V W hw ⟨U, y.1, y.2⟩)).toAddMonoidHom.comp
    (F.val.map (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom.op).hom.toAddMonoidHom

/-- The maps `AlgebraicGeometry.Space.inverseFamily` are compatible with restriction. -/
theorem inverseFamily_w {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    ⦃U U' : SmallEtale B S hS X⦄ (f : U ⟶ U')
    (y : (etaleSitePoint B S hS X x hX).fiber.obj U) (s : F.val.obj (op U')) :
    inverseFamily B S hS hX V F W hw hW U y (F.val.map f.op s) =
      inverseFamily B S hS hX V F W hw hW U'
        ((etaleSitePoint B S hS X x hX).fiber.map f y) s := by
  let N : SmallEtaleNeighborhood x := ⟨U, y.1, y.2⟩
  let N' : SmallEtaleNeighborhood x :=
    ⟨U', ((etaleSitePoint B S hS X x hX).fiber.map f y).1,
      ((etaleSitePoint B S hS X x hX).fiber.map f y).2⟩
  let fN : N ⟶ N' := ⟨f, rfl⟩
  refine Eq.trans (congrArg (affineSectionDesc B S hS hX V F W hw hW
    (affineOverChart B S hS hX V W hw N) (affineOverNbhd_isAffine B S hS hX V W hw N))
    (map_comp_apply_neighborhood B S hS hX F (affineOverHom B S hS hX V W hw N) fN s)) ?_
  exact affineSectionDesc_eq_of_over B S hS hX V F W hw hW
    (affineOverChart B S hS hX V W hw N) (affineOverNbhd_isAffine B S hS hX V W hw N)
    (affineOverHom B S hS hX V W hw N ≫ fN)
    (affineOverChart B S hS hX V W hw N') (affineOverNbhd_isAffine B S hS hX V W hw N')
    (affineOverHom B S hS hX V W hw N') s

/-- The map $F_{x̄} → F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$ given by the maps
`AlgebraicGeometry.Space.inverseFamily`. -/
noncomputable def chartStalkTensorFibreInverse {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W))) :
    ↥(geometricModuleStalkLarge B S hS hX x F) →+
      ↥(chartZariskiFibreTensor B S hS hX V F) :=
  DCAG.moduleStalkLargeDescOfCompatibleFamily (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
    (inverseFamily B S hS hX V F W hw hW) (inverseFamily_w B S hS hX V F W hw hW)

/-- The map `AlgebraicGeometry.Space.chartStalkTensorFibreInverse` sends the germ of a section to
its value under `AlgebraicGeometry.Space.inverseFamily`. -/
theorem chartStalkTensorFibreInverse_germ {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (U : SmallEtale B S hS X) (y : (etaleSitePoint B S hS X x hX).fiber.obj U)
    (t : F.val.obj (op U)) :
    chartStalkTensorFibreInverse B S hS hX V F W hw hW
        (DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
          (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F U y t) =
      inverseFamily B S hS hX V F W hw hW U y t :=
  DCAG.moduleStalkLargeDescOfCompatibleFamily_germ (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
    (inverseFamily B S hS hX V F W hw hW) (inverseFamily_w B S hS hX V F W hw hW) U y t

/-- The canonical map $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ over the fibre of the structure sheaf at
the point of the small étale site. -/
noncomputable def chartStalkTensorFibreComparison {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX) :
    chartZariskiFibreTensor B S hS hX V F ⟶ geometricModuleStalkLarge B S hS hX x F :=
  baseChangeLiftHom (chartZariskiFiberToEtaleFiber B S hS hX V)
    (chartZariskiModuleStalkLarge B S hS hX V F) (geometricModuleStalkLarge B S hS hX x F)
    (chartZariskiToGeometricStalk B S hS hX V F)

/-- The canonical map sends $1 ⊗ s_u$ to $s_{x̄}$, for a section $s$ of $F$ over an open of the
chart that contains $u$. -/
theorem chartStalkTensorFibreComparison_germ {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartStalkTensorFibreComparison B S hS hX V F
        (chartAffineTensorGerm B S hS hX V F W hw s) =
      DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F ((chartOpens B S hS V.chart).obj W)
        ⟨(chartOpenNeighborhood B S hS V W hw).point,
          (chartOpenNeighborhood B S hS V W hw).point_comp⟩ s :=
  (baseChangeLift_tmul (chartZariskiFiberToEtaleFiber B S hS hX V)
    (chartZariskiModuleStalkLarge B S hS hX V F) (chartZariskiToGeometricStalk B S hS hX V F) 1
    (chartZariskiSectionGermLarge B S hS hX V F W hw s)).trans <|
    (one_smul _ _).trans (chartZariskiToGeometricStalk_germ B S hS hX V F W hw s)

end AlgebraicGeometry.Space

end
