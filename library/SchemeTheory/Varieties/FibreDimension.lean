/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/FibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; proofs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SheavesOnSpaces.OneDimensionalLocal.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.F6Rank128.FiberResidueField
public import SchemeTheory.LimitsOfSchemes.LimitFibreDimensionBound.Basic
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.LocalSchemesFpqcCover.Basic
public import SchemeTheory.MoreOnMorphisms.FibreDimension.IntegralReduction
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.ResidueFieldDegree
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormulaGeneral
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import SchemeTheory.Varieties.Defs.Fibre

/-!
# The dimension of the fibers of a morphism of varieties

Let `f : X ⟶ Y` be a morphism of schemes locally of finite type over a field. If `X` is irreducible,
then every fiber has dimension at least the difference of the dimensions of `X` and of the closure
of the image. In general the fiber through `x` has local dimension at least the difference of the
local dimensions of `X` at `x` and of `Y` at `f x`.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_fiber_add_imageClosure`: the bound for irreducible `X`.
* `AlgebraicGeometry.topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target`: the local
  bound.
* `AlgebraicGeometry.isGenericPoint_asFiber_of_isGenericPoint`: the generic point of `X` is the
  generic point of its fiber.

## References

* [Stacks Project, Tag 0B2L](https://stacks.math.columbia.edu/tag/0B2L)
* [Stacks Project, Tag 0B2I](https://stacks.math.columbia.edu/tag/0B2I)
* [Stacks Project, Tag 0B2K](https://stacks.math.columbia.edu/tag/0B2K)
* [Stacks Project, Tag 0356](https://stacks.math.columbia.edu/tag/0356)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The generic point of an irreducible scheme is the generic point of the fiber through it. -/
theorem isGenericPoint_asFiber_of_isGenericPoint {X Y : Scheme.{u}}
    (f : X ⟶ Y) (η : X)
    (hη : IsGenericPoint η (Set.univ : Set X)) :
    IsGenericPoint (f.asFiber η) (Set.univ : Set (f.fiber (f η))) := by
  refine isGenericPoint_iff_specializes.mpr fun y ↦ ?_
  have hηspec : ∀ x : X, η ⤳ x := fun x ↦
    (isGenericPoint_iff_specializes.mp hη x).2 (Set.mem_univ x)
  have hsub : f.fiberHomeo (f η) (f.asFiber η) ⤳ f.fiberHomeo (f η) y := by
    apply Topology.IsInducing.subtypeVal.specializes_iff.mp
    simpa [Scheme.Hom.fiberι_asFiber] using hηspec (f.fiberHomeo (f η) y).1
  exact iff_of_true ((f.fiberHomeo (f η)).isInducing.specializes_iff.mp hsub) (Set.mem_univ y)

/-- A morphism `f : X ⟶ Y` of schemes over `S` is locally of finite type if `X` is locally of finite
type over `S`. -/
private theorem locallyOfFiniteType_of_comp_eq_left {X Y S : Scheme.{u}} (pX : X ⟶ S)
    (pY : Y ⟶ S) [LocallyOfFiniteType pX] (f : X ⟶ Y) (hf : f ≫ pY = pX) :
    LocallyOfFiniteType f :=
  have : LocallyOfFiniteType (f ≫ pY) := hf.symm ▸ inferInstance
  locallyOfFiniteType_of_comp f pY

/-- The structure of a `k`-algebra on the residue field at a point of a scheme over `k`. -/
private noncomputable abbrev residueFieldAlgebra {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (x : X) : Algebra k (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop ≫ X.Γevaluation x).hom.toAlgebra

/-- The reduced induced subscheme on a closed subset is homeomorphic to the subset. -/
private noncomputable def homeomorphSubschemeVanishingIdeal {T : Scheme.{u}} (C : Closeds T) :
    (Scheme.IdealSheafData.vanishingIdeal C).subscheme ≃ₜ (C : Set T) :=
  (Scheme.Hom.isClosedEmbedding
      (Scheme.IdealSheafData.vanishingIdeal C).subschemeι).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]))

/-- The reduced induced subscheme on a closed subset has the dimension of the subset. -/
private lemma topologicalKrullDim_subscheme_vanishingIdeal {T : Scheme.{u}} (C : Closeds T) :
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme =
      topologicalKrullDim (C : Set T) :=
  (homeomorphSubschemeVanishingIdeal C).isHomeomorph.topologicalKrullDim_eq

/-- Let `C` be the closure of a point `y` of a scheme locally of finite type over a field `k`. The
dimension of the reduced closed subscheme on `C` is the transcendence degree of the residue field at
`y` over `k`. -/
private theorem topologicalKrullDim_subscheme_of_eq_closure_singleton (k : Type u) [Field k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] (y : Y) (C : Closeds Y)
    (hC : (C : Set Y) = closure {y}) :
    letI := residueFieldAlgebra p y
    topologicalKrullDim (Scheme.IdealSheafData.vanishingIdeal C).subscheme =
      (Cardinal.toENat (Algebra.trdeg k (Y.residueField y)) : WithBot ℕ∞) := by
  let i := (Scheme.IdealSheafData.vanishingIdeal C).subschemeι
  have hr : Set.range i = closure {y} := by
    rw [← hC]
    exact (Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal C)
  obtain ⟨z, rfl⟩ : y ∈ Set.range i := hr ▸ subset_closure rfl
  have hz : IsGenericPoint z Set.univ := isGenericPoint_iff_specializes.2 fun w ↦
    iff_of_true (i.isClosedEmbedding.isInducing.specializes_iff.1
      (specializes_iff_mem_closure.2 (hr.le ⟨w, rfl⟩))) (Set.mem_univ w)
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal C).subscheme :=
    irreducibleSpace_def _ |>.2 hz.isIrreducible
  exact (topologicalKrullDim_eq_trdeg_residueField k _ (i ≫ p) z hz).trans
    (congrArg (fun c ↦ ((Cardinal.toENat c : ℕ∞) : WithBot ℕ∞))
      (trdeg_residueField_of_surjectiveOnStalks k p i z).symm)

/-- For a morphism `f : X ⟶ Y` over a field `k`, the residue fields at `x` and `f x` are a tower
over `k`. -/
private theorem isScalarTower_residueField {k : Type u} [Field k] {X Y : Scheme.{u}}
    (pY : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (x : X) :
    letI := residueFieldAlgebra pY (f x)
    letI := residueFieldAlgebra (f ≫ pY) x
    letI := (f.residueFieldMap x).hom.toAlgebra
    IsScalarTower k (Y.residueField (f x)) (X.residueField x) := by
  let := residueFieldAlgebra pY (f x)
  let := residueFieldAlgebra (f ≫ pY) x
  let := (f.residueFieldMap x).hom.toAlgebra
  refine .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom
    (?_ : _ = ((Scheme.ΓSpecIso (.of k)).inv ≫ pY.appTop ≫ Y.Γevaluation (f x)) ≫
      f.residueFieldMap x))
  rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc, Category.assoc,
    ← Scheme.Γevaluation_naturality f x]

/-- The dimension of the fiber at a generic point `η` is the transcendence degree of the residue
field at `η` over the residue field at `f η`. -/
private theorem topologicalKrullDimAt_fiber_of_isGenericPoint {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] (η : X) (hη : IsGenericPoint η Set.univ) :
    letI := (f.residueFieldMap η).hom.toAlgebra
    topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) =
      (Cardinal.toENat (Algebra.trdeg (Y.residueField (f η)) (X.residueField η)) :
        WithBot ℕ∞) := by
  let p : f.fiber (f η) ⟶ Spec (.of (Y.residueField (f η))) := f.fiberToSpecResidueField (f η)
  have : LocallyOfFiniteType p := f.locallyOfFiniteType_fiberToSpecResidueField (f η)
  have hF := isGenericPoint_asFiber_of_isGenericPoint f η hη
  have : IrreducibleSpace (f.fiber (f η)) := irreducibleSpace_def _ |>.2 hF.isIrreducible
  exact ((topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible _ _ p _).symm.trans
    (topologicalKrullDim_eq_trdeg_residueField _ _ p _ hF)).trans
      (congrArg (fun c ↦ ((Cardinal.toENat c : ℕ∞) : WithBot ℕ∞)) (f.trdeg_residueField_fiber η))

/-- Let `f : X ⟶ Y` be a morphism locally of finite type with `X` irreducible and `Y` locally of
finite type over a field. The dimension of `X` is the dimension of the fiber of `f` through the
generic point plus the dimension of the closure of the image of `f`. -/
private theorem topologicalKrullDim_eq_fiber_add_imageClosure
    (k : Type u) [Field k] {X Y : Scheme.{u}} (pY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType pY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IrreducibleSpace X] (η : X)
    (hη : IsGenericPoint η Set.univ) :
    topologicalKrullDim X = topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) +
      topologicalKrullDim
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range f))).subscheme := by
  let := residueFieldAlgebra pY (f η)
  let := residueFieldAlgebra (f ≫ pY) η
  let := (f.residueFieldMap η).hom.toAlgebra
  have := isScalarTower_residueField pY f η
  have hcl : closure (Set.range f) = closure {f η} := by
    rw [← Set.image_univ, ← (hη.image f.continuous).def]
  rw [topologicalKrullDim_eq_trdeg_residueField k X (f ≫ pY) η hη,
    topologicalKrullDim_subscheme_of_eq_closure_singleton k pY (f η) _ hcl,
    topologicalKrullDimAt_fiber_of_isGenericPoint f η hη, add_comm]
  exact congrArg (fun c : ℕ∞ ↦ (c : WithBot ℕ∞)) ((congrArg Cardinal.toENat
    (trdeg_add_eq k (Y.residueField (f η))).symm).trans (map_add Cardinal.toENat _ _))

/-- The dimension of the fiber at the generic point is at most the dimension of the fiber at any
point. -/
private theorem topologicalKrullDimAt_fiber_le_of_isGenericPoint
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (η : X)
    (hη : IsGenericPoint η Set.univ) (x : X) :
    topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.1
    (ne_bot_of_le_ne_bot WithBot.coe_ne_bot (topologicalKrullDimAt_nonneg (f.asFiber x)))
  cases d with
  | top => exact hd ▸ le_top
  | coe d =>
    exact ((hη.mem_open_set_iff (isOpen_setOf_fiberDimensionAt_le f d)).2
      ⟨x, trivial, hd.ge⟩).trans hd.le

/-- Let `f : X ⟶ Y` be a morphism of schemes locally of finite type over a field, with `X`
irreducible. The local dimension of every fiber of `f` is at least the dimension of `X` minus the
dimension of the closure of the image of `f`. See also [EGA, IV 10.6.1]. -/
@[stacks 0B2L "part (2a): dim_x(X_{f(x)}) ≥ d"]
theorem topologicalKrullDim_le_fiber_add_imageClosure
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY] [IrreducibleSpace X]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (x : X) :
    topologicalKrullDim X ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) +
        topologicalKrullDim
        (Scheme.IdealSheafData.vanishingIdeal
            (Closeds.closure (Set.range (fun x : X ↦ f x)))).subscheme := by
  have := locallyOfFiniteType_of_comp_eq_left pX pY f hf
  have hη : IsGenericPoint (genericPoint X) Set.univ := genericPoint_spec X
  exact (topologicalKrullDim_eq_fiber_add_imageClosure k pY f _ hη).le.trans
    (add_le_add_left (topologicalKrullDimAt_fiber_le_of_isGenericPoint f _ hη x) _)

/-- The closure of the image of an irreducible scheme over a field has dimension at most the local
dimension of the target at any point of the image. -/
private theorem topologicalKrullDim_imageClosure_le (k : Type u) [Field k] {W Y : Scheme.{u}}
    (pY : Y ⟶ Spec (.of k)) [LocallyOfFiniteType pY] [IrreducibleSpace W] (g : W ⟶ Y) (w : W) :
    topologicalKrullDim
        (Scheme.IdealSheafData.vanishingIdeal (Closeds.closure (Set.range g))).subscheme ≤
      topologicalKrullDimAt Y (g w) := by
  have hirr : IsIrreducible (closure (Set.range g)) := by
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ W).image _ g.continuous.continuousOn).closure
  obtain ⟨C, hC, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  rw [topologicalKrullDim_subscheme_vanishingIdeal,
    topologicalKrullDimAt_eq_iSup_irreducibleComponents k Y pY (g w)]
  exact (Topology.IsEmbedding.inclusion hsub).isInducing.topologicalKrullDim_le.trans
    (le_iSup₂_of_le C ⟨hC, hsub (subset_closure ⟨w, rfl⟩)⟩ le_rfl)

open DCAG.AlgebraicGeometry.LimitFibreDimensionBound in
/-- For a morphism `f : X ⟶ Y` of schemes locally of
finite type over a field and a point `x` of `X`, the local dimension at `x` of the fiber is at least
the local dimension of `X` at `x` minus the local dimension of `Y` at `f x`. -/
@[stacks 0B2L "part (3): dim_x(X_y) ≥ dim_x(X) - dim_y(Y)"]
theorem topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target
    (k : Type u) [Field k] {X Y : Scheme.{u}}
    (pX : X ⟶ Spec (.of k)) (pY : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType pX] [LocallyOfFiniteType pY]
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (x : X) :
    topologicalKrullDimAt X x ≤
      topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) + topologicalKrullDimAt Y (f x) := by
  have := locallyOfFiniteType_of_comp_eq_left pX pY f hf
  rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents k X pX x]
  refine iSup₂_le fun C ⟨hC, hxC⟩ ↦ ?_
  let Z : Closeds X := ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
  let i := (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι
  have : IrreducibleSpace (Scheme.IdealSheafData.vanishingIdeal Z).subscheme :=
    (homeomorphSubschemeVanishingIdeal Z).irreducibleSpace_iff.mpr
      (Subtype.irreducibleSpace hC.1)
  obtain ⟨w, rfl⟩ : x ∈ Set.range i :=
    ((Scheme.IdealSheafData.range_subschemeι _).trans
      (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)).ge hxC
  exact ((topologicalKrullDim_subscheme_vanishingIdeal Z).ge.trans
    (topologicalKrullDim_le_fiber_add_imageClosure k (i ≫ pX) pY (i ≫ f)
      ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) hf)) w)).trans
        (add_le_add (fiberDimensionAt_le_of_isClosedImmersion i f _ rfl w)
          (topologicalKrullDim_imageClosure_le k pY (i ≫ f) w))

end AlgebraicGeometry
