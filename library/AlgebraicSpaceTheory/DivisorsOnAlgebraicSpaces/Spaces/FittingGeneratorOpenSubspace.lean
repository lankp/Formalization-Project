/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingGeneratorOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.IdealZeroLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspacePoints
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint

/-!
# The point set of a closed subspace

The point set of a closed subspace `Z` of an algebraic space is the zero locus of its defining ideal
sheaf, so the open complement of `Z` is the unit locus of that ideal.

## Main results

* `AlgebraicGeometry.Space.exists_affine_chart_obj_eq_top_of_mem_idealUnitLocus`: a point of the
  unit locus of a sheaf of ideals lies in the image of an affine étale chart over which the ideal is
  the unit ideal.
* `AlgebraicGeometry.Space.range_pointsMap_ι_eq_idealZeroLocus`: the point set of a closed subspace
  is the zero locus of its defining ideal sheaf.

## References

* [Stacks Project, Tag 0CZ9](https://stacks.math.columbia.edu/tag/0CZ9)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03H4](https://stacks.math.columbia.edu/tag/03H4)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Charts on which the defining ideal is the unit ideal -/

/-- The defining ideal of a closed subspace `Z` at a chart `U` with `Z ×_X U` empty is the unit
ideal. -/
theorem definingIdealAt_eq_top_of_isEmpty (Z : ClosedSubspaces B S hS X.1)
    (U : SmallEtale B S hS X.1)
    (h : IsEmpty ((BigFppfOver.toScheme B S hS).obj (Z.2.2.rep.pullback U.1.hom))) :
    definingIdealAt B S hS X Z (op U) = ⊤ := by
  rw [definingIdealAt_eq_ker]
  refine eq_top_iff.2 fun a _ ↦ RingHom.mem_ker.2 ?_
  exact Subsingleton.elim
    (α := Γ((BigFppfOver.toScheme B S hS).obj (Z.2.2.rep.pullback U.1.hom), ⊤)) _ _

/-- If no point of a scheme over `X` lands in the closed subspace `Z`, its base change to `Z` is
empty. -/
theorem isEmpty_pullback_of_forall_notMem_range (Z : ClosedSubspaces B S hS X.1)
    {A : BigFppfOver B S hS} (g : yoneda.obj A ⟶ X.1)
    (h : ∀ p : points B S hS (yoneda.obj A), pointsMap B S hS (yoneda.obj A) g p ∉
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj (Z.2.2.rep.pullback g)) := by
  rw [← not_nonempty_iff]
  rintro ⟨v⟩
  obtain ⟨p, -⟩ := surjective_pointsToScheme B S hS (Z.2.2.rep.pullback g) v
  refine h (pointsMap B S hS (yoneda.obj (Z.2.2.rep.pullback g))
    (yoneda.map (Z.2.2.rep.snd g)) p) ?_
  have hmem : pointsMap B S hS (yoneda.obj (Z.2.2.rep.pullback g))
      (yoneda.map (Z.2.2.rep.snd g)) p ∈ Set.range (pointsMap B S hS
        (yoneda.obj (Z.2.2.rep.pullback g)) (yoneda.map (Z.2.2.rep.snd g))) := ⟨p, rfl⟩
  rwa [← preimage_range_pointsMap_eq_range_pointsMap_snd B S hS Z.2.2.rep g] at hmem

/-! ### Affine charts for the unit locus -/

/-- A point of a chart `V` in an open subscheme `A` of `V` comes from the chart `openChart V A`. -/
private theorem exists_pointsMap_openChart_eq (V : SmallEtale B S hS X.1)
    (A : ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V)).Opens)
    (w : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)))
    (hmemA : pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj V) w ∈ A) :
    ∃ p, pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 V A)))
        (openChart B S hS X.1 V A).1.hom p =
      pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom w := by
  obtain ⟨a, ha⟩ : ∃ a, A.ι.base a = pointsToScheme B S hS
      ((SmallEtale.toOver B S hS X.1).obj V) w := ⟨⟨_, hmemA⟩, rfl⟩
  obtain ⟨p, hp⟩ := surjective_pointsToScheme B S hS
    ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 V A)) a
  refine ⟨p, ?_⟩
  have hkey : pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 V A)))
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map
        (openChartInclusion B S hS X.1 V A))) p = w := by
    refine injective_pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj V) ?_
    rw [pointsToScheme_pointsMap_yoneda, hp,
      toScheme_map_toOver_map_openChartInclusion B S hS X.1 V A]
    exact ha
  rw [← hkey, ← pointsMap_comp_apply]
  exact congrArg (fun α ↦ pointsMap B S hS (yoneda.obj
    ((SmallEtale.toOver B S hS X.1).obj (openChart B S hS X.1 V A))) α p)
    (CostructuredArrow.w (openChartInclusion B S hS X.1 V A).hom)

/-- A point of the unit locus of a sheaf of ideals lies in the image of an affine étale chart over
which the ideal is the unit ideal. -/
theorem exists_affine_chart_obj_eq_top_of_mem_idealUnitLocus
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    {x : points B S hS X.1} (hx : x ∈ idealUnitLocus B S hS X I) :
    ∃ U : SmallEtale B S hS X.1,
      IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj U) ∧
        I.obj (op U) = ⊤ ∧
        x ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom) := by
  obtain ⟨V, hV, w, hw⟩ := hx
  obtain ⟨A, hAaff, hmemA, -⟩ := exists_isAffineOpen_mem_and_subset
    (X := (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V))
    (x := pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj V) w)
    (U := ⊤) trivial
  refine ⟨openChart B S hS X.1 V A, hAaff,
    SheafOfModules.Submodule.unit_obj_eq_top_of_map I
      (openChartInclusion B S hS X.1 V A).op hV, ?_⟩
  rw [← hw]
  exact exists_pointsMap_openChart_eq B S hS X V A w hmemA

/-! ### The point set of a closed subspace -/

/-- A point of an étale chart that does not map into a closed subspace maps into the unit locus of
its defining ideal sheaf. -/
theorem mem_idealUnitLocus_of_chart_point (Z : ClosedSubspaces B S hS X.1)
    (V : SmallEtale B S hS X.1)
    (w : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)))
    (hw : pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom w ∉
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) :
    pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V)) V.1.hom w ∈
      idealUnitLocus B S hS X (definingIdealSheaf B S hS X Z) := by
  have : _root_.AlgebraicGeometry.IsClosedImmersion
      ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd V.1.hom)) := Z.2.2.property_snd V.1.hom
  let A : ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj V)).Opens :=
    ⟨(Set.range ((BigFppfOver.toScheme B S hS).map (Z.2.2.rep.snd V.1.hom)))ᶜ,
      ((BigFppfOver.toScheme B S hS).map
        (Z.2.2.rep.snd V.1.hom)).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  refine ⟨openChart B S hS X.1 V A, ?_, exists_pointsMap_openChart_eq B S hS X V A w fun h ↦
    hw ((mem_range_pointsMap_ι_iff B S hS X Z V.1.hom w).2 h)⟩
  rw [definingIdealSheaf_obj B S hS X Z]
  refine definingIdealAt_eq_top_of_isEmpty B S hS X Z _
    (isEmpty_pullback_of_forall_notMem_range B S hS X Z _ fun p hp ↦ ?_)
  have hfac : (openChart B S hS X.1 V A).1.hom =
      yoneda.map ((SmallEtale.toOver B S hS X.1).map
        (openChartInclusion B S hS X.1 V A)) ≫ V.1.hom :=
    (CostructuredArrow.w (openChartInclusion B S hS X.1 V A).hom).symm
  rw [hfac, pointsMap_comp_apply, mem_range_pointsMap_ι_iff, pointsToScheme_pointsMap_yoneda,
    toScheme_map_toOver_map_openChartInclusion B S hS X.1 V A] at hp
  exact (pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj
    (openChart B S hS X.1 V A)) p).2 hp

/-- A point outside a closed subspace lies in the unit locus of its defining ideal sheaf. -/
theorem mem_idealUnitLocus_of_notMem_range_pointsMap_ι (Z : ClosedSubspaces B S hS X.1)
    {x : points B S hS X.1}
    (hx : x ∉ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) :
    x ∈ idealUnitLocus B S hS X (definingIdealSheaf B S hS X Z) := by
  obtain ⟨W, b, -, hbe, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  have hx' : pointsMap B S hS (yoneda.obj W) b w ∉
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by rwa [hw]
  have key : pointsMap B S hS (yoneda.obj W) b w ∈
      idealUnitLocus B S hS X (definingIdealSheaf B S hS X Z) :=
    mem_idealUnitLocus_of_chart_point B S hS X Z ⟨CostructuredArrow.mk b, hbe⟩ w hx'
  rwa [hw] at key

/-- The point set of a closed subspace is the zero locus of its defining ideal sheaf. -/
theorem range_pointsMap_ι_eq_idealZeroLocus (Z : ClosedSubspaces B S hS X.1) :
    Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) =
      idealZeroLocus B S hS X (definingIdealSheaf B S hS X Z) := by
  refine Set.eq_of_subset_of_subset (fun x hx hxu ↦ ?_) fun x hx ↦ ?_
  · obtain ⟨U, hUaff, hU, hxU⟩ :=
      exists_affine_chart_obj_eq_top_of_mem_idealUnitLocus B S hS X _ hxu
    exact notMem_range_pointsMap_ι_of_definingIdealSheaf_obj_eq_top B S hS X Z _ rfl U hUaff hU
      hxU hx
  · by_contra hxZ
    exact hx (mem_idealUnitLocus_of_notMem_range_pointsMap_ι B S hS X Z hxZ)

end AlgebraicGeometry.Space

end
