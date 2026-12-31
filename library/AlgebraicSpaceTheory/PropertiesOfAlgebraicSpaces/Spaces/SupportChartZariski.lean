/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportChartZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedMinimalSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs

/-!
# The support of a module on an étale chart

Let `F` be an `𝒪_X`-module on an algebraic space `X` over `S` and let `φ : U ⟶ X` be an étale
morphism from a scheme. The support of `φ^* F` on `U` is the inverse image under `|φ|` of the
support of `F`, if `F` is quasi-coherent
(`AlgebraicGeometry.Space.supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent`). This
file describes the support of `φ^* F` by the base change `(φ^* F)_u ⊗ 𝒪_{X, x̄}`, which is the stalk
of `F` at `x̄` for a quasi-coherent `F` ([Stacks, Tag 05VP]).

## Main definitions

* `AlgebraicGeometry.Space.SmallEtaleNeighborhood.ofChartGeometricPoint`: the étale neighbourhood
  of a geometric point of a chart.

## Main results

* `DCAG.mem_supp_iff_nontrivial_moduleStalkLarge`: the support of a sheaf of modules on a scheme,
  in terms of the stalks on its Zariski site.
* `AlgebraicGeometry.Space.nontrivial_chartStalkTensorEtaleLocalRing_iff_mem_supp`: the module
  `(φ^* F)_u ⊗ 𝒪_{X, x̄}` vanishes exactly outside the support.

## References

* [Stacks Project, Lemma 67.15.1 (Tag 07TY)](https://stacks.math.columbia.edu/tag/07TY)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 05VN](https://stacks.math.columbia.edu/tag/05VN)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG

/-! ### The support of a sheaf of modules on a scheme and the stalk at a point of the site -/

variable (T : Scheme.{u}) (M : SheafOfModules.{u} T.ringCatSheaf) (x : T)

/-- The germ at `x` of a section of a sheaf of modules on a scheme vanishes if and only if the
section restricts to zero on an open neighbourhood of `x`. -/
theorem germ_eq_zero_iff_exists_restrict_eq_zero (O : TopologicalSpace.Opens T) (hO : x ∈ O)
    (s : M.val.obj (op O)) :
    (show TopCat.Presheaf Ab.{u} T.toTopCat from M.val.presheaf).germ O x hO s = 0 ↔
      ∃ (W : TopologicalSpace.Opens T) (iW : W ⟶ O), x ∈ W ∧ M.val.map iW.op s = 0 := by
  constructor
  · intro h
    obtain ⟨W, hW, iU, _, he⟩ :=
      (show TopCat.Presheaf Ab.{u} T.toTopCat from M.val.presheaf).germ_eq x hO hO s
        (0 : M.val.obj (op O)) (h.trans (map_zero _).symm)
    exact ⟨W, iU, hW, he.trans (map_zero _)⟩
  · rintro ⟨W, iW, hW, he⟩
    refine Eq.trans ((show TopCat.Presheaf Ab.{u} T.toTopCat from M.val.presheaf).germ_ext
      (hxU := hO) (hxV := hO) W hW iW iW (sU := s) (sV := (0 : M.val.obj (op O))) ?_)
      (map_zero _)
    exact he.trans (map_zero _).symm

/-- The germ of a section at the point of the Zariski site of `T` that `x` defines vanishes if and
only if the section restricts to zero on an open neighbourhood of `x`. -/
theorem moduleStalkLargeGerm_eq_zero_iff_exists_restrict_eq_zero
    (O : TopologicalSpace.Opens T)
    (hO : (_root_.Opens.pointGrothendieckTopology x).fiber.obj O)
    (s : M.val.obj (op O)) :
    moduleStalkLargeGerm.{u} (_root_.Opens.pointGrothendieckTopology x) T.sheaf M O hO s = 0 ↔
      ∃ (W : TopologicalSpace.Opens T) (iW : W ⟶ O), x ∈ W ∧ M.val.map iW.op s = 0 := by
  constructor
  · intro h
    obtain ⟨W, iW, y, -, he⟩ :=
      (moduleStalkLargeGerm_eq_iff.{u} (_root_.Opens.pointGrothendieckTopology x)
        T.sheaf M O hO s 0).mp (h.trans (map_zero _).symm)
    exact ⟨W, iW, y.down.down, he.trans (map_zero _)⟩
  · rintro ⟨W, iW, hW, he⟩
    exact Eq.trans ((moduleStalkLargeGerm_eq_iff.{u}
      (_root_.Opens.pointGrothendieckTopology x) T.sheaf M O hO s 0).mpr
        ⟨W, iW, ⟨⟨hW⟩⟩, Subsingleton.elim _ _, he.trans (map_zero _).symm⟩) (map_zero _)

/-- A point `x` lies in the support of a sheaf of modules on a scheme if and only if the stalk at
the point of the Zariski site that `x` defines is nonzero. -/
theorem mem_supp_iff_nontrivial_moduleStalkLarge :
    x ∈ SheafOfModules.supp M ↔
      Nontrivial (moduleStalkLarge.{u} (_root_.Opens.pointGrothendieckTopology x) T.sheaf M) := by
  have key : ∀ O hO s,
      (show TopCat.Presheaf Ab.{u} T.toTopCat from M.val.presheaf).germ O x hO s = 0 ↔
        moduleStalkLargeGerm.{u} (_root_.Opens.pointGrothendieckTopology x) T.sheaf M O
          ⟨⟨hO⟩⟩ s = 0 := fun O hO s ↦
    (germ_eq_zero_iff_exists_restrict_eq_zero T M x O hO s).trans
      (moduleStalkLargeGerm_eq_zero_iff_exists_restrict_eq_zero T M x O ⟨⟨hO⟩⟩ s).symm
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨O, hO, s, rfl⟩ :=
      (show TopCat.Presheaf Ab.{u} T.toTopCat from M.val.presheaf).exists_germ_eq a
    exact (nontrivial_iff_exists_ne _).mpr ⟨_, fun h ↦ ha ((key O hO s).mpr h)⟩
  · intro hnt
    obtain ⟨z, hz⟩ := (nontrivial_iff_exists_ne _).mp hnt
    obtain ⟨O, hO, s, rfl⟩ :=
      moduleStalkLargeGerm_jointly_surjective.{u} (_root_.Opens.pointGrothendieckTopology x)
        T.sheaf M z
    exact ⟨_, fun h ↦ hz ((key O hO.down.down s).mp h)⟩

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-! ### The stalk on the chart and the support -/

/-- The Zariski stalk of the restriction of `F` to a chart is nonzero if and only if the point of
the chart lies in the support of the restriction. -/
theorem nontrivial_chartZariskiModuleStalk_iff_mem_supp
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (F : Modules.{u, u} B S hS X hX) :
    Nontrivial (chartZariskiModuleStalk.{u, u} B S hS X hX V F) ↔
      chartPoint B S hS X V ∈ SheafOfModules.supp (restrictToChart B S hS hX F V.chart) :=
  (DCAG.mem_supp_iff_nontrivial_moduleStalkLarge (chartScheme V.chart)
    (restrictToChart B S hS hX F V.chart) (chartPoint B S hS X V)).symm

/-! ### Faithful flatness of the base change to the étale local ring -/

include hX

/-- The Zariski stalk of the restriction of `F` to a chart vanishes if and only if its base change
to the étale local ring at the geometric point does. -/
theorem subsingleton_chartStalkTensorEtaleLocalRing_iff
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (F : Modules.{u, u} B S hS X hX) :
    Subsingleton (chartStalkTensorEtaleLocalRing.{u, u} B S hS X hX V F) ↔
      Subsingleton (chartZariskiModuleStalk.{u, u} B S hS X hX V F) := by
  let : Algebra ↥(chartLocalRing B S hS X V) ↥(etaleLocalRing B S hS X x) :=
    (chartLocalRingToEtaleLocalRing B S hS X hX V).toAlgebra
  have : Module.FaithfullyFlat ↥(chartLocalRing B S hS X V)
      ↥(etaleLocalRing B S hS X x) :=
    faithfullyFlat_chartLocalRingToEtaleLocalRing B S hS X hX V
  exact Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right
    ↥(chartLocalRing B S hS X V) ↥(etaleLocalRing B S hS X x)

/-- The Zariski stalk of the restriction of `F` to a chart is nonzero if and only if its base change
to the étale local ring at the geometric point is. -/
theorem nontrivial_chartStalkTensorEtaleLocalRing_iff
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (F : Modules.{u, u} B S hS X hX) :
    Nontrivial (chartStalkTensorEtaleLocalRing.{u, u} B S hS X hX V F) ↔
      Nontrivial (chartZariskiModuleStalk.{u, u} B S hS X hX V F) := by
  rw [← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial,
    subsingleton_chartStalkTensorEtaleLocalRing_iff B S hS X hX V F]

/-- The module `(φ^* F)_u ⊗ 𝒪_{X, x̄}` is nonzero if and only if the point of the chart lies in the
support of `φ^* F`. -/
theorem nontrivial_chartStalkTensorEtaleLocalRing_iff_mem_supp
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (F : Modules.{u, u} B S hS X hX) :
    Nontrivial (chartStalkTensorEtaleLocalRing.{u, u} B S hS X hX V F) ↔
      chartPoint B S hS X V ∈ SheafOfModules.supp (restrictToChart B S hS hX F V.chart) :=
  (nontrivial_chartStalkTensorEtaleLocalRing_iff B S hS X hX V F).trans
    (nontrivial_chartZariskiModuleStalk_iff_mem_supp B S hS X hX V F)

end AlgebraicGeometry.Space

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)

/-! ### Small étale neighbourhoods from geometric points of a chart -/

/-- A geometric point `y` of an étale chart `U` makes `U` an étale neighbourhood of the image of `y`
in `X`. -/
noncomputable def SmallEtaleNeighborhood.ofChartGeometricPoint
    (y : GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) :
    SmallEtaleNeighborhood (geometricPointMap U.obj.hom y) where
  chart := U
  point := y.val.value
  point_comp := rfl

/-- The chart of `ofChartGeometricPoint` is `U`. -/
@[simp]
theorem SmallEtaleNeighborhood.ofChartGeometricPoint_chart
    (y : GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) :
    (SmallEtaleNeighborhood.ofChartGeometricPoint B S hS X U y).chart = U :=
  rfl

/-- The geometric point of the chart of `ofChartGeometricPoint` is the given one. -/
@[simp]
theorem neighborhoodPoint_ofChartGeometricPoint
    (y : GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) :
    neighborhoodPoint B S hS X.1
        (SmallEtaleNeighborhood.ofChartGeometricPoint B S hS X U y) = y :=
  rfl

/-- The point of the scheme of the chart of `ofChartGeometricPoint` is the one below the given
geometric point. -/
@[simp]
theorem chartPoint_ofChartGeometricPoint
    (y : GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) :
    chartPoint B S hS X.1 (SmallEtaleNeighborhood.ofChartGeometricPoint B S hS X U y) =
      pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U) y.image :=
  rfl

end AlgebraicGeometry.Space
