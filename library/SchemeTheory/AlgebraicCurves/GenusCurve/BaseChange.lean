/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/BaseChange.lean
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/SeparableDegreeFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
two files in one; names of modules, texts, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.CategoryTheory.Action.Continuous
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.FieldExtension
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.MoreOnMorphisms.OverAField
public import SchemeTheory.MorphismsOfSchemes.Descent.QuasiAffineFlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.Varieties.EulerCharIso.Basic

/-!
# Extension of the ground field, dimension and genus

Let $k'/k$ be an extension of fields, $X$ a scheme over $k$ and $X' = X \times_k k'$.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_baseChange`: $\dim X' = \dim X$ if $X$ is locally of finite
  type.
* `AlgebraicGeometry.isIso_globalSections_baseChange`,
  `AlgebraicGeometry.isIso_globalSections_pullback`: if $X$ is proper and
  $k = \Gamma(X, \mathcal{O}_X)$, then $k' = \Gamma(X', \mathcal{O}_{X'})$.
* `AlgebraicGeometry.genus_baseChange`, `AlgebraicGeometry.genus_eq_of_isPullback`: if $X$ is
  proper, then $X'$ and $X$ have the same genus.

## References

* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
* [Stacks Project, Tag 0BY8](https://stacks.math.columbia.edu/tag/0BY8)
* [Stacks Project, Tag 02FY](https://stacks.math.columbia.edu/tag/02FY)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

add_to_stacks 0BY9 "properness" AlgebraicGeometry.IsProper.isStableUnderBaseChange

add_to_stacks 0BY8 "genus as first cohomology"
  AlgebraicGeometry.genus_eq_finrank_structureSheafCohomology

/-! ### Dimension -/

/-- The inclusion of a fibre of a scheme over a field is an isomorphism. -/
private theorem isIso_fiberι_of_field (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (x : Spec (.of k)) : IsIso (f.fiberι x) :=
  have := isIso_fromSpecResidueField_of_field k x
  inferInstanceAs (IsIso (pullback.fst f ((Spec (.of k)).fromSpecResidueField x)))

/-- The local dimension of a scheme over a field at a point is that of the fibre. -/
private theorem topologicalKrullDimAt_asFiber_of_field (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = topologicalKrullDimAt X x := by
  have := isIso_fiberι_of_field k f (f x)
  rw [topologicalKrullDimAt_eq_of_homeomorph (asIso (f.fiberι (f x))).hom.homeomorph]
  simp

/-- The projection `X' ⟶ X` of an extension of the ground field is surjective. -/
private theorem surjective_of_isPullback_of_field (k k' : Type u) [Field k] [Field k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (g : Spec (.of k') ⟶ Spec (.of k)) (h : IsPullback g' f' f g) : Surjective g' :=
  have : Surjective g := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k', Subsingleton.elim _ _⟩⟩
  MorphismProperty.of_isPullback h.flip this

/-- **An extension of the ground field does not change the dimension** of a scheme locally of finite
type over a field. -/
@[stacks 0BY9 "dimension"]
theorem topologicalKrullDim_baseChange (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k'))))
    [LocallyOfFiniteType f] :
    topologicalKrullDim X' = topologicalKrullDim X := by
  have hlocal (x' : X') : topologicalKrullDimAt X' x' = topologicalKrullDimAt X (g' x') :=
    (topologicalKrullDimAt_asFiber_of_field k' f' x').symm.trans
      ((topologicalKrullDimAt_fiber_eq_of_isPullback h x').trans
        (topologicalKrullDimAt_asFiber_of_field k f (g' x')))
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt,
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt, iSup_congr hlocal]
  exact (surjective_of_isPullback_of_field k k' g' f' f _ h).surj.iSup_comp
    (topologicalKrullDimAt X)

/-! ### Global functions -/

/-- **If the global functions on a proper scheme `X` over `k` are the constants, then so are those
on `X'` over `k'`.** -/
@[stacks 0BY9 "global sections"]
theorem isIso_globalSections_baseChange (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    IsIso ((Scheme.ΓSpecIso (.of k')).inv ≫ f'.appTop) := by
  have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k k'))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : IsIso f.appTop := IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv f.appTop
  have : IsIso f'.appTop := (isPushout_appTop_of_flat h).isIso_inr_of_isIso
  infer_instance

/-- `isIso_globalSections_baseChange` for the fibre product `X ×_k k'`. -/
instance isIso_globalSections_pullback (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    IsIso ((Scheme.ΓSpecIso (.of k')).inv ≫
      (pullback.snd (C := Scheme.{u}) f
        (Spec.map (CommRingCat.ofHom (algebraMap k k')))).appTop) :=
  isIso_globalSections_baseChange k k' _ _ f (IsPullback.of_hasPullback _ _)

/-! ### Genus -/

/-- **An extension of the ground field does not change the genus** of a proper scheme. -/
@[stacks 0BY9 "genus"]
theorem genus_baseChange (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) [IsProper f] :
    genus f' = genus f := by
  rw [genus_eq_finrank_structureSheafCohomology, genus_eq_finrank_structureSheafCohomology,
    (structureSheafCohomologyIsoCohomologyOverField k' f' 1).toLinearEquiv.finrank_eq,
    (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq]
  exact (finrank_cohomologyOverField_eq_of_iso k' f'
    (Scheme.Modules.pullbackUnitIso g') 1).symm.trans
    (finrank_cohomologyOverField_baseChange_field k k' g' f' f h _ 1)

/-- `genus_baseChange` for a homomorphism of fields `φ : κ →+* L`. -/
theorem genus_eq_of_isPullback (κ L : Type u) [Field κ] [Field L] (φ : κ →+* L)
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (p' : X' ⟶ Spec (.of L)) (p : X ⟶ Spec (.of κ))
    (h : IsPullback g' p' p (Spec.map (CommRingCat.ofHom φ))) [IsProper p] :
    genus p' = genus p :=
  let : Algebra κ L := φ.toAlgebra
  genus_baseChange κ L g' p' p h

end AlgebraicGeometry

end
