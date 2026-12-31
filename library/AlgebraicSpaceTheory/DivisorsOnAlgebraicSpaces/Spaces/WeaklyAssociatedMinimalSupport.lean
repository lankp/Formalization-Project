/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedMinimalSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# Germs and supports of modules on an algebraic space

Let `F` be an `𝒪_X`-module on an algebraic space `X`. A point of `X` lies in the support of `F` if
and only if the stalk of `F` at some geometric point above it is nonzero.

## Main results

* `AlgebraicGeometry.Space.geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus`: the germ
  of a section is zero if and only if the point of the chart lies in the largest open on which the
  section is zero.
* `AlgebraicGeometry.Space.mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk`: the support in
  terms of stalks.
* `AlgebraicGeometry.Space.exists_smallEtaleNeighborhoodHom_isAffine`: every étale neighbourhood of
  a geometric point has an affine refinement.

## References

* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
* [Stacks Project, Tag 0CTX](https://stacks.math.columbia.edu/tag/0CTX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

attribute [local instance] pointTopology

/-! ### Germs and the support of the underlying abelian sheaf -/

/-- The germ of a section of an `𝒪_X`-module at a geometric point is zero if and only if the point
of the chart lies in the largest open on which the section is zero. -/
theorem geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus
    (F : Modules.{u, m} B S hS X.1 X.2) (x : GeometricPoint B S hS X.1)
    (N : SmallEtaleNeighborhood x) (s : F.val.obj (op N.chart)) :
    geometricModuleStalkGerm B S hS X x F N s = 0 ↔
      (neighborhoodPoint B S hS X.1 N).image ∈
        (largestOpenZeroLocus B S hS X.1 ((SheafOfModules.toSheaf _).obj F) N.chart s).1 := by
  have := isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  refine (geometricModuleStalkGerm_eq_zero_iff B S hS X x F N s).trans
    (Iff.trans ?_ (germ_eq_zero_iff B S hS X.1 X.2 ((SheafOfModules.toSheaf _).obj F) N s))
  refine Iff.trans ?_ (Functor.ιColimitType_eq_iff_of_isFiltered'
    (F := SmallEtaleNeighborhood.sections (x := x)
      (((SheafOfModules.toSheaf _).obj F).obj ⋙ CategoryTheory.forget AddCommGrpCat.{m}))
    s (0 : F.val.obj (op N.chart))).symm
  constructor
  · rintro ⟨M, f, hf⟩
    refine ⟨op M, f.op, ?_⟩
    change F.val.map f.hom.op s = F.val.map f.hom.op 0
    simpa using hf
  · rintro ⟨M, f, hf⟩
    refine ⟨M.unop, f.unop, ?_⟩
    change F.val.map f.unop.hom.op s = F.val.map f.unop.hom.op 0 at hf
    simpa using hf

/-- A point lies in the support of an `𝒪_X`-module if and only if some section has a nonzero germ at
some geometric point above it. -/
theorem mem_supportOfSheaf_iff_exists_geometricModuleStalkGerm_ne_zero
    (F : Modules.{u, m} B S hS X.1 X.2) (x : points B S hS X.1) :
    x ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ↔
      ∃ xbar : GeometricPoint B S hS X.1, xbar.LiesOver x ∧
        ∃ (N : SmallEtaleNeighborhood xbar) (s : F.val.obj (op N.chart)),
          geometricModuleStalkGerm B S hS X xbar F N s ≠ 0 := by
  rw [mem_supportOfSheaf_iff_exists]
  refine exists_congr fun xbar ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hn
    by_contra hc
    push Not at hc
    exact hn ((subsingleton_stalkSet_iff B S hS X.1 X.2 ((SheafOfModules.toSheaf _).obj F)
      xbar).mpr fun N σ ↦
        (geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus B S hS X F xbar N σ).mp
          (hc N σ))
  · rintro ⟨N, s, hs⟩ hsub
    exact hs ((geometricModuleStalkGerm_eq_zero_iff_mem_largestOpenZeroLocus B S hS X F xbar N
      s).mpr ((subsingleton_stalkSet_iff B S hS X.1 X.2
        ((SheafOfModules.toSheaf _).obj F) xbar).mp hsub N s))

/-- A point lies in the support of an `𝒪_X`-module if and only if the stalk at some geometric point
above it is nonzero. -/
theorem mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk
    (F : Modules.{u, m} B S hS X.1 X.2) (x : points B S hS X.1) :
    x ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ↔
      ∃ xbar : GeometricPoint B S hS X.1, xbar.LiesOver x ∧
        Nontrivial (geometricModuleStalk B S hS X xbar F) :=
  (mem_supportOfSheaf_iff_exists_geometricModuleStalkGerm_ne_zero B S hS X F x).trans
    (exists_congr fun xbar ↦ and_congr_right fun _ ↦
      (nontrivial_geometricModuleStalk_iff B S hS X xbar F).symm)

/-! ### Refinements of a neighbourhood -/

/-- The refinement of a small étale neighbourhood along an open immersion into its chart through
which the geometric point lifts. -/
private noncomputable def openImmersionRefinement {x : GeometricPoint B S hS X.1}
    (N : SmallEtaleNeighborhood x) {W : Scheme.{u}} (j : W ⟶ chartScheme N.chart)
    [_root_.AlgebraicGeometry.IsOpenImmersion j] (q : (chartGeometricPoint N).source ⟶ W)
    (hq : q ≫ j = (chartGeometricPoint N).hom) : Over N :=
  chartRefinement N (Scheme.size_lt_of_isOpenImmersion j N.chart.obj.left.left.property) j
    inferInstance q hq

/-- The restriction of a global function on a scheme to the open subscheme on which it does not
vanish is a unit. -/
theorem isUnit_appTop_basicOpen (T : Scheme.{u}) (r : Γ(T, ⊤)) :
    IsUnit ((T.basicOpen r).ι.appTop r) := by
  have h : T.presheaf.map (homOfLE (T.basicOpen_le r)).op ≫
      T.presheaf.map (eqToHom (T.basicOpen r).ι_image_top).op = (T.basicOpen r).ι.appTop :=
    (T.presheaf.map_comp _ _).symm
  rw [← h]
  exact (T.toRingedSpace.isUnit_res_basicOpen r).map
    (T.presheaf.map (eqToHom (T.basicOpen r).ι_image_top).op).hom

/-- Every small étale neighbourhood of a geometric point has a refinement whose chart is affine. -/
theorem exists_smallEtaleNeighborhoodHom_isAffine (x : GeometricPoint B S hS X.1)
    (N : SmallEtaleNeighborhood x) :
    ∃ (M : SmallEtaleNeighborhood x) (_ : M ⟶ N), IsAffine (chartScheme M.chart) := by
  obtain ⟨R, j, hj, q, hq⟩ := exists_affine_point_refinement (chartGeometricPoint N)
    (chartGeometricPoint N).hom
  have : _root_.AlgebraicGeometry.IsOpenImmersion j := hj
  let M := openImmersionRefinement B S hS X N j q hq
  exact ⟨M.left, M.hom, inferInstanceAs (IsAffine (Spec R))⟩

end AlgebraicGeometry.Space

end
