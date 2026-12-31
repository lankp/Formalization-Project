/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/InvariantAffineNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CommutativeAlgebra.Ideal.FinitePrimeAvoidance
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantOpen
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import AlgebraicSpaceTheory.Bootstrap.Groupoids.QuotientSheaf.OpenSaturation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import SchemeTheory.GroupoidSchemes.Stabilizer.InvariantAffineOpen
public import SchemeTheory.PropertiesOfSchemes.GenericPoints

/-!
# An invariant affine neighbourhood of a codimension-zero point of an étale chart

Let `q : U ⟶ F` be an étale scheme chart of an algebraic space, with `R = U ×_F U` finite locally
free over `U`, and let `x` be a point of `F` of codimension zero.  The fibre of `|U| → |F|` over `x`
is a finite set of generic points of `U`.  If `U` is quasi-separated, the fibre lies in an affine
open, and each of its points has an `R`-invariant affine open neighbourhood.

## Main results

* `AlgebraicGeometry.exists_isAffineOpen_invariant_of_isFiniteLocallyFree`: for a finite locally
  free equivalence relation on a scheme, a point whose equivalence class lies in an affine open has
  an invariant affine open neighbourhood.
* `AlgebraicGeometry.Space.exists_isAffineOpen_fiber_subset`: the fibre over a point of codimension
  zero lies in an affine open of the chart.

## References

* [Stacks Project, Tag 03JE](https://stacks.math.columbia.edu/tag/03JE)
* [Stacks Project, Tag 01ZV](https://stacks.math.columbia.edu/tag/01ZV)
* [Stacks Project, Tag 03IJ](https://stacks.math.columbia.edu/tag/03IJ)
* [Stacks Project, Tag 0BAQ](https://stacks.math.columbia.edu/tag/0BAQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The pullback along a morphism of schemes of the subobject cut out by an open subscheme is
the subobject cut out by the preimage of that open. -/
theorem subobjectPullback_mk_opens_ι {X Y : Scheme.{u}} (f : X ⟶ Y) (W : Y.Opens) :
    (Subobject.pullback f).obj (Subobject.mk W.ι) = Subobject.mk (f ⁻¹ᵁ W).ι :=
  Subobject.pullback_obj_mk (isPullback_morphismRestrict f W)

/-- The arrow of the subobject of a scheme cut out by an open subscheme is an open
immersion. -/
theorem isOpenImmersion_subobjectMk_opens_arrow {X : Scheme.{u}} (W : X.Opens) :
    IsOpenImmersion (Subobject.mk W.ι).arrow := by
  have hRI : MorphismProperty.RespectsIso (@IsOpenImmersion.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  refine (MorphismProperty.cancel_left_of_respectsIso (@IsOpenImmersion.{u})
    (Subobject.underlyingIso W.ι).inv _).1 ?_
  rw [Subobject.underlyingIso_arrow]
  infer_instance

/-- Let `t, s : R ⟶ U` be an equivalence relation of schemes over `S` with finite locally free `t`
and `s`. A point of `U` whose orbit lies in an affine open has an `R`-invariant affine open
neighbourhood `V`: an arrow of the relation has its source in `V` exactly when it has its target
there (Stacks 03JE). -/
@[sga "1 V 1.8" "special case"]
theorem exists_isAffineOpen_invariant_of_isFiniteLocallyFree {S : Scheme.{u}} {R U : Over S}
    (t s : R ⟶ U) [DCAG.Morphisms.IsFiniteLocallyFree s.left]
    [DCAG.Morphisms.IsFiniteLocallyFree t.left] [IsEquivalenceRelation t s] (x : U.left)
    (W : U.left.Opens) (hW : IsAffineOpen W)
    (horbit : ∀ r : R.left, s.left.base r = x → t.left.base r ∈ W) :
    ∃ V : U.left.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∀ r : R.left, (s.left.base r ∈ V ↔ t.left.base r ∈ V) := by
  classical
  set j : DCAG.Groupoids.PreRelation R U := prod.lift t s with hj
  have hjt : j.target = t := by simp [hj, DCAG.Groupoids.PreRelation.target]
  have hjs : j.source = s := by simp [hj, DCAG.Groupoids.PreRelation.source]
  have : IsEquivalenceRelation j.target j.source := by rw [hjt, hjs]; infer_instance
  obtain ⟨G, hG, -⟩ := existsUnique_groupoidScheme_of_isEquivalenceRelation j
  obtain ⟨ho, ha, hsrc, htgt⟩ := hG
  cases ha
  cases ho
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hsrc htgt
  rw [hjs] at hsrc
  rw [hjt] at htgt
  have : DCAG.Morphisms.IsFiniteLocallyFree G.source.left := by rw [hsrc]; infer_instance
  have : DCAG.Morphisms.IsFiniteLocallyFree G.target.left := by rw [htgt]; infer_instance
  obtain ⟨V, hVinv, hVaff, hxV⟩ :=
    GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem G x
      ⟨W, hW, Set.image_subset_iff.2 fun r hr ↦ by
        rw [Set.mem_preimage, htgt]
        exact horbit r (by rw [← hsrc]; exact hr)⟩
  refine ⟨V, hVaff, hxV, fun r ↦ ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩⟩
  · rw [← htgt]
    exact hVinv r (by rw [hsrc]; exact hr)
  · obtain ⟨r', hr'₁, hr'₂⟩ := (GroupoidScheme.equivalence_sourceTargetRel G).symm
      (show Function.SourceTargetRel G.source.left.base G.target.left.base
        (G.target.left.base r) (G.source.left.base r) from ⟨r, rfl, rfl⟩)
    rw [← hsrc, ← hr'₁]
    exact hVinv r' (by rw [hr'₂, htgt]; exact hr)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A point of an étale scheme chart over a point of codimension zero is the generic point of an
irreducible component of the chart (Stacks 0BAQ). -/
theorem mem_genericPoints_of_pointsMap_eq (hF : IsAlgebraicSpace B S hS F)
    (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F) (hq : IsEtale B S hS q)
    {x : points B S hS F} (hx : localRingDimension B S hS x = 0)
    (a : points B S hS (yoneda.obj U)) (ha : pointsMap B S hS (yoneda.obj U) q a = x) :
    pointsToScheme B S hS U a ∈
      genericPoints ((BigFppfOver.toScheme B S hS).obj U) :=
  (localRingDimension_eq_zero_iff_all_etale_genericPoints B S hS hF x).mp hx U q _ hq
    (ha ▸ chartPoint_pointsToScheme B S hS U q a)

/-- The fibre of a quasi-separated étale scheme chart over a point of codimension zero lies in one
affine open of the chart: it is finite
(`AlgebraicGeometry.Space.finite_fiber_pointsMap_of_etale_presentation`) and consists of generic
points of irreducible components, and finitely many such points of a quasi-separated scheme lie in
an affine open. -/
theorem exists_isAffineOpen_fiber_subset (hF : IsAlgebraicSpace B S hS F)
    (U : BigFppfOver B S hS) (q : yoneda.obj U ⟶ F) (hq : IsEtale B S hS q)
    (hqcfst : IsQuasiCompact B S hS (pullback.fst q q))
    (hqcsnd : IsQuasiCompact B S hS (pullback.snd q q))
    (hUqs : QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U))
    {x : points B S hS F} (hx : localRingDimension B S hS x = 0) :
    ∃ W : ((BigFppfOver.toScheme B S hS).obj U).Opens, IsAffineOpen W ∧
      ∀ a : points B S hS (yoneda.obj U), pointsMap B S hS (yoneda.obj U) q a = x →
        pointsToScheme B S hS U a ∈ W := by
  classical
  have := hUqs
  set T : Set ((BigFppfOver.toScheme B S hS).obj U) :=
    pointsToScheme B S hS U '' (pointsMap B S hS (yoneda.obj U) q ⁻¹' {x}) with hTdef
  have hTfin : T.Finite :=
    (finite_fiber_pointsMap_of_etale_presentation B S hS F U q hq hqcfst hqcsnd x).image _
  have hTgen : ∀ y ∈ T, y ∈ genericPoints ((BigFppfOver.toScheme B S hS).obj U) := by
    rintro y ⟨a, ha, rfl⟩
    exact mem_genericPoints_of_pointsMap_eq B S hS hF U q hq hx a ha
  have : Finite ↥T := hTfin.to_subtype
  obtain ⟨W, hWaff, hWmem⟩ :=
    exists_affine_open_containing_generic_points
      (X := (BigFppfOver.toScheme B S hS).obj U)
      (fun y : ↥T ↦ closure ({y.1} : Set ((BigFppfOver.toScheme B S hS).obj U)))
      (fun y ↦ hTgen y.1 y.2)
      (fun y z h ↦ Subtype.ext (inseparable_iff_closure_eq.mpr h).eq)
      (fun y ↦ y.1) (fun _ ↦ rfl)
  exact ⟨W, hWaff, fun a ha ↦ hWmem ⟨pointsToScheme B S hS U a, ⟨a, ha, rfl⟩⟩⟩

/-- A point of `R = U ×_F U` has the same image in `|F|` under both projections to `|U|`. -/
theorem pointsMap_eq_of_isPullback_relation {U R : BigFppfOver B S hS}
    (q : yoneda.obj U ⟶ F) (t s : R ⟶ U)
    (hR : IsPullback (yoneda.map t) (yoneda.map s) q q)
    (b : points B S hS (yoneda.obj R)) :
    pointsMap B S hS (yoneda.obj U) q
        (pointsMap B S hS (yoneda.obj R) (yoneda.map t) b) =
      pointsMap B S hS (yoneda.obj U) q
        (pointsMap B S hS (yoneda.obj R) (yoneda.map s) b) := by
  rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, hR.w]

end Space

end AlgebraicGeometry
