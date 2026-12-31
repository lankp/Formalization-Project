/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartMapVanishingOffSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Perfect.ProperModuleSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType

/-!
# Vanishing of a map of modules outside the support

Let `X` be an algebraic space and `M ⟶ N` a map of `𝒪_X`-modules with `M` of finite type. The map is
zero on an étale neighbourhood of every point outside the support of `M`.

## References

* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 07U0](https://stacks.math.columbia.edu/tag/07U0)
* [Stacks Project, Tag 083K](https://stacks.math.columbia.edu/tag/083K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Vanishing over a chart -/

/-- A map of modules is zero over a chart over which the source is zero. -/
theorem val_app_eq_zero_of_subsingleton {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {hF : IsAlgebraicSpace B S hS F} {M N : Modules.{u, m} B S hS F hF} (u : M ⟶ N)
    (W : SmallEtale B S hS F) (h : Subsingleton (M.val.obj (op W))) :
    u.val.app (op W) = 0 := by
  refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  rw [Subsingleton.elim x 0]
  simp

/-! ### Vanishing outside the support -/

variable (X : AlgebraicSpaces B S hS)

attribute [local instance] pointTopology

/-- Let `M` be a module of finite type and `x` a point outside its support. A map `M ⟶ N` is zero on
an étale neighbourhood of `x`. -/
theorem exists_chart_forall_val_app_eq_zero_of_notMem_supportOfSheaf
    {M N : Modules.{u, u} B S hS X.1 X.2} (hMft : SheafOfModules.IsFiniteTypeOnSite M)
    (u : M ⟶ N) {x : points B S hS X.1}
    (hx : x ∉ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M)) :
    ∃ W : SmallEtale B S hS X.1,
      x ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ∧
        ∀ (V : SmallEtale B S hS X.1), (V ⟶ W) → u.val.app (op V) = 0 := by
  have := hMft
  obtain ⟨p, hp⟩ := exists_geometricRepresentative B S hS X.1 x
  have hsub : Subsingleton (stalkSet p
      (((SheafOfModules.toSheaf _).obj M).obj ⋙ forget AddCommGrpCat.{u})) := by
    by_contra hc
    exact hx ⟨p, hp, hc⟩
  obtain ⟨W, hW⟩ :=
    exists_zero_neighborhood_of_isFiniteTypeOnSite B S hS X.1 X.2 (𝟙 M) p hsub
  exact ⟨W.chart,
    ⟨(neighborhoodPoint B S hS X.1 W).image,
      (neighborhoodPoint_image B S hS X.1 W).trans hp⟩,
    fun V g ↦ val_app_eq_zero_of_subsingleton B S hS u V (hW V g)⟩

end AlgebraicGeometry.Space

end
