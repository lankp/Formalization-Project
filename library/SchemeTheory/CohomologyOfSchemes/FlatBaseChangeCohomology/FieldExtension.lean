/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/FieldExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.InverseLimitHelpers
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveSpaceBaseChange.CechComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealTimesModule
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.LimitsOfSchemes.PullbackSectionCalculus
public import SchemeTheory.LimitsOfSchemes.RestrictSections
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleBaseRing
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.NormalizationBaseChange.Basic
public import SchemeTheory.Varieties.NormalizationFieldExtension.Basic
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# Cohomology under extension of the ground field

Let `X` be separated and quasi-compact over a field `k`, `ℱ` a quasi-coherent module and `k'` an
extension of `k`.  Then `dim_{k'} Hⁿ(X_{k'}, ℱ_{k'}) = dim_k Hⁿ(X, ℱ)` for all `n`.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_baseChange_field_of_quasiCompact`,
  `AlgebraicGeometry.finrank_cohomologyOverField_baseChange_field`: this statement, and its case of
  proper `X`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02KH
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.Cohomology.CechSheaf (cechComplex)
open DCAG.AlgebraicGeometry.SectionsBaseChange (baseRestrictScalars baseExtendScalars
  flat_appLE_Spec_map preservesHomology_baseChange cechBaseChangeIsoOfPreimage top_eq_iSup_preimage
    le_preimage_top)

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

/-! ### Dimension under change of rings -/

/-- Restriction of scalars along a ring isomorphism does not change the dimension. -/
private theorem finrank_restrictScalars_ringEquiv {R S : Type*} [Ring R] [Ring S]
    (e : R ≃+* S) (M : ModuleCat.{u} S) :
    Module.finrank R ((ModuleCat.restrictScalars e.toRingHom).obj M) = Module.finrank S M :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e (AddEquiv.refl M) e.bijective fun _ _ ↦ rfl)

/-- Extension of scalars along a ring map does not change the dimension of a free module. -/
private theorem finrank_extendScalars {R S : Type u} [CommRing R] [CommRing S]
    [StrongRankCondition R] [StrongRankCondition S] (φ : R →+* S) (M : ModuleCat.{u} R)
    [Module.Free R M] :
    Module.finrank S ((ModuleCat.extendScalars.{u, u, u} φ).obj M) = Module.finrank R M := by
  let := φ.toAlgebra
  exact Module.finrank_baseChange

/-- The ring of global sections of the spectrum of a field is a field. -/
@[instance_reducible]
private def fieldSectionRing (k : Type u) [Field k] : Field Γ(Spec (.of k), ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.toMulEquiv.isField
    (Field.toIsField k)).toField

/-! ### A cover with affine finite intersections -/

/-- A scheme that is separated and quasi-compact over a field has a finite cover by affine opens
with affine intersections. -/
private theorem exists_finite_affineOpen_cover_inter {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsSeparated f] [QuasiCompact f] :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens), (⊤ : X.Opens) = ⨆ i, U i ∧
      ∀ (r : ℕ) (s : Fin (r + 1) → ι), IsAffineOpen (⨅ j, U (s j)) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨ι, hι, V, hVaff, hVcov⟩ :=
    DCAG.AlgebraicGeometry.ModuleLimits.exists_finite_affineOpen_cover X
  have : IsSeparated (terminal.from X) := by
    rw [show terminal.from X = f ≫ terminal.from (Spec (CommRingCat.of k)) from
      terminal.hom_ext _ _]
    infer_instance
  exact ⟨ι, hι, V, le_antisymm (fun x _ ↦ TopologicalSpace.Opens.mem_iSup.2 (hVcov x)) le_top,
    fun r s ↦ IsAffineOpen.iInf fun j ↦ hVaff (s j)⟩

/-! ### Homology and change of rings -/

/-- Homology of complexes commutes with flat base change. -/
private def homologyBaseChangeIso {S T X : Scheme.{u}} (iX : X ⟶ S) (q : T ⟶ S)
    (hq : RingHom.Flat (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom)
    (K : CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℕ) (p : ℕ) :
    (((baseRestrictScalars iX ⋙ baseExtendScalars q).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj K).homology p ≅
      (baseRestrictScalars iX ⋙ baseExtendScalars q).obj (K.homology p) :=
  have := preservesHomology_baseChange iX q hq
  (K.sc p).mapHomologyIso (baseRestrictScalars iX ⋙ baseExtendScalars q)

/-- Homology of complexes commutes with restriction of scalars. -/
private def homologyRestrictIso {T Y : Scheme.{u}} (kY : Y ⟶ T)
    (K : CochainComplex (ModuleCat.{u} Γ(Y, ⊤)) ℕ) (p : ℕ) :
    (((baseRestrictScalars kY).mapHomologicalComplex (ComplexShape.up ℕ)).obj K).homology p ≅
      (baseRestrictScalars kY).obj (K.homology p) :=
  have : (baseRestrictScalars kY).PreservesHomology := inferInstanceAs
    (ModuleCat.restrictScalars (kY.appLE ⊤ ⊤ (le_preimage_top kY ⊤)).hom).PreservesHomology
  (K.sc p).mapHomologyIso (baseRestrictScalars kY)

/-! ### The Čech complex -/

/-- The dimension of the cohomology over `k` is that of the homology of the Čech complex. -/
private theorem finrank_cohomologyOverField_cech (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) {I : Type u} (Ui : I → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, Ui i)
    (haffine : ∀ (r : ℕ) (s : Fin (r + 1) → I), IsAffineOpen (⨅ j, Ui (s j)))
    (F : X.Modules) [F.IsQuasicoherent] (p : ℕ) :
    Module.finrank k (cohomologyOverField k f F p) =
      Module.finrank Γ(Spec (.of k), ⊤)
        ((baseRestrictScalars f).obj
          ((cechComplex.{u, u, u, u} (⊤ : X.Opens) Ui hU F).homology p)) := by
  let e : k ≃+* Γ(Spec (.of k), ⊤) :=
    (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv
  rw [← finrank_restrictScalars_ringEquiv e
    ((baseRestrictScalars f).obj ((cechComplex.{u, u, u, u} (⊤ : X.Opens) Ui hU F).homology p))]
  refine Iso.toLinearEquiv ?_ |>.finrank_eq
  exact cohomologyOverFieldCechHomologyIso k f Ui hU haffine F p ≪≫
    ModuleCat.restrictScalarsComp'App e.toRingHom
      (f.appLE ⊤ ⊤ (le_preimage_top f ⊤)).hom
      (cohomologyOverFieldSectionRingHom k f) (by ext x; rfl) _

/-! ### Extension of the ground field -/

/-- Let `X` be separated and quasi-compact over `k` and `ℱ` quasi-coherent.  Then the dimension of
`Hⁿ(X, ℱ)` does not change under extension of the ground field. -/
theorem finrank_cohomologyOverField_baseChange_field_of_quasiCompact
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k'))))
    [IsSeparated f] [QuasiCompact f] (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Module.finrank k' (cohomologyOverField k' f' ((Scheme.Modules.pullback g').obj F) n) =
      Module.finrank k (cohomologyOverField k f F n) := by
  obtain ⟨ι, hι, U, hU, hUaff⟩ := exists_finite_affineOpen_cover_inter f
  have hU' : (⊤ : X'.Opens) = ⨆ i, g' ⁻¹ᵁ U i := top_eq_iSup_preimage U hU g'
  have hU'aff : ∀ (r : ℕ) (s : Fin (r + 1) → ι), IsAffineOpen (⨅ j, g' ⁻¹ᵁ U (s j)) := by
    intro r s
    rw [← DCAG.ProjectiveCohomology.preimage_iInf g' fun j ↦ U (s j)]
    exact DCAG.Cech.isAffineOpen_preimage_of_isPullback (algebraMap k k') f f' g' h (hUaff r s)
  have hflat : RingHom.Flat
      ((Spec.map (CommRingCat.ofHom (algebraMap k k'))).appLE ⊤ ⊤
        (le_preimage_top (Spec.map (CommRingCat.ofHom (algebraMap k k'))) ⊤)).hom :=
    flat_appLE_Spec_map (CommRingCat.ofHom (algebraMap k k'))
      (RingHom.flat_algebraMap_iff.2 inferInstance)
  have i1 := homologyBaseChangeIso f (Spec.map (CommRingCat.ofHom (algebraMap k k'))) hflat
    (cechComplex.{u, u, u, u} (⊤ : X.Opens) U hU F) n
  have i2 := (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).mapIso
    (cechBaseChangeIsoOfPreimage h F U hU (fun {m} x ↦ hUaff m x)
      (fun i ↦ g' ⁻¹ᵁ U i) (fun _ ↦ rfl) hU')
  have i3 := homologyRestrictIso f'
    (cechComplex.{u, u, u, u} (⊤ : X'.Opens) (fun i ↦ g' ⁻¹ᵁ U i) hU'
      ((Scheme.Modules.pullback g').obj F)) n
  let := fieldSectionRing k
  let := fieldSectionRing k'
  refine (finrank_cohomologyOverField_cech k' f' (fun i ↦ g' ⁻¹ᵁ U i) hU' hU'aff
    ((Scheme.Modules.pullback g').obj F) n).trans
      (Eq.trans ?_ (finrank_cohomologyOverField_cech k f U hU hUaff F n).symm)
  exact (i1.symm ≪≫ i2 ≪≫ i3).toLinearEquiv.finrank_eq.symm.trans (finrank_extendScalars _ _)

/-- Let `X` be proper over `k` and `ℱ` quasi-coherent.  Then the dimension of `Hⁿ(X, ℱ)` does not
change under extension of the ground field. -/
theorem finrank_cohomologyOverField_baseChange_field
    (k k' : Type u) [Field k] [Field k'] [Algebra k k']
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ Spec (.of k')) (f : X ⟶ Spec (.of k))
    (h : IsPullback g' f' f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) [IsProper f]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    Module.finrank k' (cohomologyOverField k' f' ((Scheme.Modules.pullback g').obj F) n) =
      Module.finrank k (cohomologyOverField k f F n) :=
  finrank_cohomologyOverField_baseChange_field_of_quasiCompact k k' g' f' f h F n

end AlgebraicGeometry
