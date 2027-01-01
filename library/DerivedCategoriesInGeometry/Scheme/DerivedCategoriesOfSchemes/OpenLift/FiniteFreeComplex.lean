/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/OpenLift/FiniteFreeComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.OpenLift.EssentialSurjectivity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelEquivalence
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePullbackComparison
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
import Preliminaries.Categories.Adjunction.MateOfUnitSquare
import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.Descent.Finite
import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOneLocal
import Preliminaries.SheavesOfModules.ProjTwistMono.Trivialized
import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
import SchemeTheory.GroupoidSchemes.IdealSheafComap
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Isomorphism
import SchemeTheory.LimitsOfSchemes.FlatImageSystem
import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.AffineCoverOfOpen
import SchemeTheory.Schemes.Perfect.BaseChangeStalk

/-!
# Lifting a pseudo-coherent complex from a quasi-compact open of an affine scheme

On a quasi-compact open `U` of an affine scheme `X` every pseudo-coherent object of `D(𝒪_U)` is the
restriction of a bounded-above complex of finite free `𝒪_X`-modules.

## Main results

* `AlgebraicGeometry.exists_boundedAbove_finiteFree_lift`: a pseudo-coherent object on a
  quasi-compact open of an affine scheme is the restriction of a bounded above complex of finite
  free modules ([Stacks, Tag 08EE]).

## References

* [Stacks, Tag 08EE](https://stacks.math.columbia.edu/tag/08EE)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

universe u d v w z

open DCAG.PseudoCoherence CategoryTheory.Pretriangulated
open scoped ZeroObject TensorProduct

namespace PseudoCoherentOpenLift

/-- If the localizations of a module `M` at finitely many elements `f_i` are finite, then finitely
many elements of `M` generate all of them. -/
private lemma exists_finite_family_generating_localizations
    {R : Type u} [CommRing R] {M : Type w} [AddCommGroup M] [Module R M]
    {ι : Type v} [Finite ι] (f : ι → R)
    (hM : ∀ i, Module.Finite (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) M)) :
    ∃ (J : Type v) (_ : Finite J) (g : J → M),
      ∀ i, Submodule.span (Localization.Away (f i))
        (Set.range (fun j : J ↦ LocalizedModule.mkLinearMap
          (Submonoid.powers (f i)) M (g j))) = ⊤ := by
  choose n z hz using fun i ↦ Module.Finite.exists_fin (R := Localization.Away (f i))
    (M := LocalizedModule (Submonoid.powers (f i)) M)
  choose w hw using fun i j ↦ IsLocalizedModule.surj (Submonoid.powers (f i))
    (LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M) (z i j)
  refine ⟨Σ i, Fin (n i), inferInstance, fun a ↦ (w a.1 a.2).1, fun i ↦ top_unique ?_⟩
  rw [← hz i, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  have h : LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M (w i j).1 =
      algebraMap R (Localization.Away (f i)) ((w i j).2 : R) • z i j := by
    simpa [Submonoid.smul_def] using (hw i j).symm
  refine (Submodule.smul_mem_iff_of_isUnit _
    (IsLocalization.map_units (Localization.Away (f i)) (w i j).2)).1 ?_
  rw [← h]
  exact Submodule.subset_span ⟨⟨i, j⟩, rfl⟩

/-- If the localizations of `K` at finitely many elements are `m`-pseudo-coherent, then their
cohomology vanishes from a common degree on. -/
private lemma exists_uniform_local_homology_bound
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (f : ι → R)
    (K : DerivedCategory (ModuleCat.{max v u} R)) (m : ℤ)
    (hlocal : ∀ i, DCAG.PseudoCoherence.IsPseudoCoherentFrom
      ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) m) :
    ∃ N : ℤ, ∀ i j, N ≤ j → IsZero
      ((DerivedCategory.homologyFunctor
        (ModuleCat.{max v u} (Localization.Away (f i))) j).obj
          ((DCAG.PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K)) := by
  choose b hb using fun i ↦
    DCAG.PseudoCoherence.isPseudoCoherentFrom_boundedAbove (hlocal i)
  obtain ⟨B, hB⟩ := Finite.bddAbove_range b
  exact ⟨B, fun i j hj ↦ hb i j ((hB ⟨i, rfl⟩).trans hj)⟩

/-- A morphism from a projective object `P` to `Hᵐ(K)` comes from a morphism from the complex `P` in
degree `m` to `K`. -/
private lemma exists_hom_from_single_factoring
    {C : Type*} [Category C] [Abelian C] (K : CochainComplex C ℤ) (m : ℤ)
    (P : C) [Projective P] (f : P ⟶ HomologicalComplex.homology K m) :
    ∃ (φ : (CochainComplex.singleFunctor C m).obj P ⟶ K)
      (e : HomologicalComplex.homology ((CochainComplex.singleFunctor C m).obj P) m ≅ P),
      HomologicalComplex.homologyMap φ m = e.hom ≫ f := by
  let g : P ⟶ HomologicalComplex.cycles K m := Projective.factorThru f (K.homologyπ m)
  have hg : g ≫ K.homologyπ m = f := Projective.factorThru_comp f (K.homologyπ m)
  let φ : (HomologicalComplex.single C (ComplexShape.up ℤ) m).obj P ⟶ K :=
    HomologicalComplex.mkHomFromSingle (g ≫ K.iCycles m) (fun j _ ↦ by simp)
  have hφ : HomologicalComplex.cyclesMap φ m =
      (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) m P).hom ≫ g := by
    rw [← cancel_mono (K.iCycles m), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.singleObjCyclesSelfIso_hom,
      Category.assoc, Category.assoc]
  refine ⟨φ, HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) m P, ?_⟩
  change HomologicalComplex.homologyMap φ m = _
  rw [← cancel_epi (((HomologicalComplex.single C (ComplexShape.up ℤ) m).obj P).homologyπ m),
    HomologicalComplex.homologyπ_naturality, hφ, Category.assoc, hg]
  exact (HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom_assoc _ m P f).symm

/-- If the localizations of a module `M` at finitely many elements `f_i` are finite, then there is a
morphism from a finite free module to `M` that is surjective after these localizations. -/
private lemma exists_finite_free_epi_after_localization
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (f : ι → R)
    (M : ModuleCat.{max u v} R)
    (hM : ∀ i, Module.Finite (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i)) M)) :
    ∃ P : ModuleCat.{max u v} R, Module.Finite R P ∧ Module.Free R P ∧
      ∃ p : P ⟶ M, ∀ i,
        Epi ((ModuleCat.extendScalars (algebraMap R (Localization.Away (f i)))).map p) := by
  classical
  obtain ⟨J, hJ, g, hg⟩ := exists_finite_family_generating_localizations f hM
  let := hJ
  let p : ModuleCat.of R (J →₀ R) ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination R g)
  refine ⟨ModuleCat.of R (J →₀ R), inferInstance, inferInstance, p, fun i ↦ ?_⟩
  let S := Localization.Away (f i)
  change Epi (let := (algebraMap R S).toAlgebra; ModuleCat.ofHom (p.hom.baseChange S))
  rw [toAlgebra_algebraMap]
  let e := (LocalizedModule.equivTensorProduct (Submonoid.powers (f i)) M).symm
  have hgen (j : J) : e (p.hom.baseChange S (1 ⊗ₜ[R] Finsupp.single j 1)) =
      LocalizedModule.mkLinearMap (Submonoid.powers (f i)) M (g j) := by
    have hp : p.hom (Finsupp.single j 1) = g j :=
      (Finsupp.linearCombination_single R 1 j).trans (one_smul R _)
    change e (1 ⊗ₜ[R] p.hom (Finsupp.single j 1)) = _
    rw [hp]
    exact LocalizedModule.equivTensorProduct_symm_apply_tmul_one (Submonoid.powers (f i)) (g j)
  have hsurj : Function.Surjective (e.toLinearMap.comp (p.hom.baseChange S)) := by
    rw [← LinearMap.range_eq_top, ← top_le_iff, ← hg i, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨1 ⊗ₜ[R] Finsupp.single j 1, hgen j⟩
  exact (ModuleCat.epi_iff_surjective _).2 fun y ↦ (hsurj (e y)).imp fun _ hx ↦ e.injective hx

/-- Derived localization at `f` followed by cohomology in degree `n` carries a morphism to the
base change of its cohomology map: it is epi (resp. iso) as soon as the base change is. -/
private lemma localizationAway_homologyMap_epi_and_isIso
    {R : Type u} [CommRing R] (f : R)
    {K L : DerivedCategory (ModuleCat.{max u v} R)} (α : K ⟶ L) (n : ℤ) :
    (Epi ((ModuleCat.extendScalars (algebraMap R (Localization.Away f))).map
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).map α)) →
      Epi ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) n).map
        ((localizationAwayFunctorAux f).map α))) ∧
    (IsIso ((ModuleCat.extendScalars (algebraMap R (Localization.Away f))).map
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).map α)) →
      IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) n).map
        ((localizationAwayFunctorAux f).map α))) := by
  let F := ModuleCat.extendScalars (algebraMap R (Localization.Away f))
  let : F.Additive := ModuleCat.additive_extendScalars _
  let : PreservesFiniteLimits F :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
      (RingHom.flat_algebraMap_iff.mpr
        (IsLocalization.flat (Localization.Away f) (Submonoid.powers f)))
  let : PreservesFiniteColimits F := inferInstance
  let h := F.mapDerivedCategoryHomologyIso n
  refine ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩
  · change Epi ((F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor _ n).map α)
    rw [← NatIso.naturality_2 h α]
    dsimp only [Functor.comp_map]
    infer_instance
  · change IsIso ((F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor _ n).map α)
    rwa [NatIso.isIso_map_iff h]

/-- Let `P` be a projective module and `p : P ⟶ Hⁿ(K)` a morphism. Then there is a morphism from `P`
in degree `n` to `K` in the derived category such that every functor that maps `p` to an epimorphism
maps its value on `Hⁿ` to an epimorphism. -/
private lemma exists_hom_single_epi_homology {R : Type u} [Ring R]
    (K : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) (P : ModuleCat.{v} R) [Projective P]
    (p : P ⟶ (DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).obj K) :
    ∃ α : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{v} R) n).obj P) ⟶ K,
      ∀ {D : Type*} [Category D] (F : ModuleCat.{v} R ⥤ D), Epi (F.map p) →
        Epi (F.map ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map α)) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{v} R) n
  let e := DerivedCategory.Q.objObjPreimageIso K
  let c := DerivedCategory.homologyFunctorFactors (ModuleCat.{v} R) n
  obtain ⟨φ, s, hs⟩ := exists_hom_from_single_factoring (DerivedCategory.Q.objPreimage K) n P
    (p ≫ (H.mapIso e.symm ≪≫ c.app _).hom)
  refine ⟨DerivedCategory.Q.map φ ≫ e.hom, fun F hp ↦ ?_⟩
  let q := H.mapIso e.symm ≪≫ c.app (DerivedCategory.Q.objPreimage K)
  let θ : H.obj (DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{v} R) n).obj P)) ≅
    P := c.app _ ≪≫ s
  have hq : H.map (DerivedCategory.Q.map φ) ≫ c.hom.app _ = c.hom.app _ ≫ s.hom ≫ p ≫ q.hom :=
    (c.hom.naturality φ).trans (congrArg (c.hom.app _ ≫ ·) hs)
  have h : H.map (DerivedCategory.Q.map φ ≫ e.hom) = θ.hom ≫ p := by
    rw [← cancel_mono q.hom]
    refine Eq.trans ?_ (hq.trans ((Category.assoc (c.hom.app _) s.hom _).symm.trans
      (Category.assoc _ _ _).symm))
    simp [q, ← H.map_comp_assoc]
  rw [h, F.map_comp]
  infer_instance

/-- Let `K` be an object of `D(R)` whose localizations at finitely many elements `f_k` have no
cohomology above the degree `n`, and suppose that the localizations of `Hⁿ(K)` are finite. Then
there is a morphism to `K` from a finite free module in degree `n` that is an isomorphism on `Hⁱ`
for `i > n` and an epimorphism on `Hⁿ` after these localizations. -/
private lemma exists_local_top_approximation
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (f : ι → R)
    (K : DerivedCategory (ModuleCat.{max u v} R)) (n : ℤ)
    (hfinite : ∀ i, Module.Finite (Localization.Away (f i))
      (LocalizedModule (Submonoid.powers (f i))
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).obj K)))
    (hvan : ∀ i j, n < j → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f i))) j).obj
        ((localizationAwayFunctorAux (f i)).obj K))) :
    ∃ P : CochainComplex (ModuleCat.{max u v} R) ℤ,
      IsBoundedFiniteFree P ∧ P.IsStrictlyGE n ∧ P.IsStrictlyLE n ∧
      ∃ α : DerivedCategory.Q.obj P ⟶ K,
        (∀ k i, n < i → IsIso
          ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).map
            ((localizationAwayFunctorAux (f k)).map α))) ∧
        (∀ k, Epi
          ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) n).map
            ((localizationAwayFunctorAux (f k)).map α))) := by
  obtain ⟨P, hfin, hfree, p, hp⟩ := exists_finite_free_epi_after_localization f
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).obj K) hfinite
  have hproj : Projective P := ModuleCat.projective_of_free (Module.Free.chooseBasis R P)
  obtain ⟨α, hα⟩ := exists_hom_single_epi_homology K n P p
  let E := (CochainComplex.singleFunctor (ModuleCat.{max u v} R) n).obj P
  exact ⟨E, isBoundedFiniteFree_single P n, inferInstance, inferInstance, α, fun k i hi ↦
    (localizationAway_homology_isZero (f k) (DerivedCategory.Q.obj E) i
      ((DerivedCategory.isLE_iff (DerivedCategory.Q.obj E) n).mp inferInstance i hi)).isIso
      (hvan k i hi) _,
    fun k ↦ (localizationAway_homologyMap_epi_and_isIso (f k) α n).1 (hα _ (hp k))⟩

attribute [local instance] localizationAwayCommShift localizationAway_isTriangulated

/-- Let `P` be concentrated in the degree `n` and `E` in the degrees `n, …, b`. Then the cone of
`δ : P ⟶ E` is concentrated in the degrees `n - 1, …, b`, and `E` agrees with it in the degrees
`≥ n`. -/
private lemma isStrictly_mappingCone_and_isIso_inr {R : Type u} [Ring R]
    {P E : CochainComplex (ModuleCat.{v} R) ℤ} (δ : P ⟶ E) (n b : ℤ) (hnb : n ≤ b + 1)
    [P.IsStrictlyGE n] [P.IsStrictlyLE n] [E.IsStrictlyGE n] [E.IsStrictlyLE b] :
    (CochainComplex.mappingCone δ).IsStrictlyGE (n - 1) ∧
      (CochainComplex.mappingCone δ).IsStrictlyLE b ∧
        ∀ i, n ≤ i → IsIso ((CochainComplex.mappingCone.inr δ).f i) := by
  refine ⟨?_, ?_, fun i hi ↦ ⟨(CochainComplex.mappingCone.snd δ).v i i (add_zero i),
    CochainComplex.mappingCone.inr_f_snd_v δ i, ?_⟩⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨P.isZero_of_isStrictlyGE n (i + 1) (by lia), E.isZero_of_isStrictlyGE n i (by lia)⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨P.isZero_of_isStrictlyLE n (i + 1) (by lia), E.isZero_of_isStrictlyLE b i hi⟩
  · have hh := CochainComplex.mappingCone.id_X δ i (i + 1) rfl
    have hzero : (CochainComplex.mappingCone.fst δ).1.v i (i + 1) rfl = 0 :=
      (P.isZero_of_isStrictlyLE n (i + 1) (by lia)).eq_of_tgt _ _
    simpa only [hzero, HasZeroMorphisms.zero_comp, zero_add] using hh

/-- Let `φ : S ⟶ T` be a morphism of distinguished triangles in `D(R)` that is an isomorphism on the
second objects. If, after the localization at `f`, it is on the first objects an isomorphism on `Hⁱ`
for `i > n` and an epimorphism on `Hⁿ`, then it is on the third objects an isomorphism on `Hⁱ` for
`i > n - 1` and an epimorphism on `H^{n-1}`. -/
private lemma homology_map_hom₃_of_hom₁ {R : Type u} [CommRing R] (f : R)
    {S T : Triangle (DerivedCategory (ModuleCat.{max u v} R))} (hS : S ∈ distTriang _)
    (hT : T ∈ distTriang _) (φ : S ⟶ T) (h₂ : IsIso φ.hom₂) (n : ℤ)
    (hiso : ∀ i, n < i → IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
        ((localizationAwayFunctorAux f).map φ.hom₁)))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away f)) n).map
        ((localizationAwayFunctorAux f).map φ.hom₁))) :
    (∀ i, n - 1 < i → IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
        ((localizationAwayFunctorAux f).map φ.hom₃))) ∧
      Epi ((DerivedCategory.homologyFunctor
        (ModuleCat.{max u v} (Localization.Away f)) (n - 1)).map
          ((localizationAwayFunctorAux f).map φ.hom₃)) := by
  let G := localizationAwayFunctorAux f
  have h (i : ℤ) : IsIso ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away f)) i).map (G.map φ.hom₂)) := inferInstance
  have he (i : ℤ) (hi : n ≤ i) : Epi ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away f)) i).map (G.map φ.hom₁)) := by
    rcases hi.eq_or_lt with rfl | hi
    · exact hepi
    · have := hiso i hi
      infer_instance
  refine ⟨fun i hi ↦ _root_.PseudoCoherence.isIso_homology_of_triangleMorphism
      (G.map_distinguished S hS) (G.map_distinguished T hT) (G.mapTriangle.map φ) i
      (he i (by lia)) (h i) (hiso (i + 1) (by lia))
      (@IsIso.mono_of_iso _ _ _ _ _ (h (i + 1))),
    _root_.PseudoCoherence.epi_homology_of_triangleMorphism
      (G.map_distinguished S hS) (G.map_distinguished T hT) (G.mapTriangle.map φ) (n - 1)
      (@IsIso.epi_of_iso _ _ _ _ _ (h (n - 1))) (he (n - 1 + 1) (by lia))
      (@IsIso.mono_of_iso _ _ _ _ _ (h (n - 1 + 1)))⟩

/-- Let `C ⟶ E ⟶ K ⟶ C[1]` be a distinguished triangle in `D(R)`, with `E` a bounded complex of
finite free modules. Suppose that after the localization at `f` the object `K` is pseudo-coherent
and `E ⟶ K` is an isomorphism on `Hⁱ` for `i > n` and an epimorphism on `Hⁿ`. Then the localization
of `C` has no cohomology above the degree `n`, and that of `Hⁿ(C)` is finite. -/
private lemma isLE_and_finite_homology_of_approximation {R : Type u} [CommRing R] (f : R)
    {E K : CochainComplex (ModuleCat.{max u v} R) ℤ} (hE : IsBoundedFiniteFree E)
    {T : Triangle (DerivedCategory (ModuleCat.{max u v} R))} (hT : T ∈ distTriang _) (n : ℤ)
    (h₂ : T.obj₂ = DerivedCategory.Q.obj E) (h₃ : T.obj₃ = DerivedCategory.Q.obj K)
    (hK : ∀ m, IsPseudoCoherentFrom
      ((localizationAwayFunctorAux f).obj (DerivedCategory.Q.obj K)) m)
    (hiso : ∀ i, n < i → IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
        ((localizationAwayFunctorAux f).map T.mor₂)))
    (hepi : Epi ((DerivedCategory.homologyFunctor
      (ModuleCat.{max u v} (Localization.Away f)) n).map
        ((localizationAwayFunctorAux f).map T.mor₂))) :
    ((localizationAwayFunctorAux f).obj T.obj₁).IsLE n ∧
      Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f)
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).obj T.obj₁)) := by
  let G := localizationAwayFunctorAux f
  have hC : (G.obj T.obj₁).IsLE n := by
    have h : DerivedCategory.TStructure.t.IsLE
        ((shiftFunctor (DerivedCategory (ModuleCat.{max u v} R)) (1 : ℤ) ⋙ G).obj T.obj₁) (n - 1) :=
      DerivedCategory.triangle_obj₃_isLE_of_approximation
      (G.mapTriangle.obj T.rotate) (G.map_distinguished _ (rot_of_distTriang T hT)) _ hiso hepi
    have h' : ((G.obj T.obj₁)⟦(1 : ℤ)⟧).IsLE (n - 1) :=
      DerivedCategory.TStructure.t.isLE_of_iso ((G.commShiftIso (1 : ℤ)).app T.obj₁) _
    exact (DerivedCategory.TStructure.t.isLE_shift_iff _ n 1 (n - 1) (by lia)).1 h'
  have hpc : IsPseudoCoherentFrom (G.obj T.obj₁) n := by
    have ht := _root_.PseudoCoherence.isPseudoCoherent_of_distinguished_three (n - 1)
      (G.mapTriangle.obj T) (G.map_distinguished T hT)
      (show IsPseudoCoherentFrom (G.obj T.obj₂) _ from h₂ ▸
        localizationAway_isPseudoCoherentFrom_of_boundedFiniteFree f E hE (n - 1 + 1))
      (show IsPseudoCoherentFrom (G.obj T.obj₃) _ from h₃ ▸ hK (n - 1))
    rwa [sub_add_cancel] at ht
  have := _root_.PseudoCoherence.finite_homology_of_isPseudoCoherentFrom
    (G.obj T.obj₁) n hpc ((DerivedCategory.isLE_iff _ n).mp hC)
  exact ⟨hC, Module.Finite.equiv (localizationAwayHomologyIso f T.obj₁ n).toLinearEquiv⟩

/-- Let `E` and `P` be bounded complexes of finite free modules, `α : E ⟶ K` a morphism of
complexes, `T` a distinguished triangle `C ⟶ E ⟶ K ⟶ C[1]` on it and `g : P ⟶ C` a morphism in
`D(R)`. Then there are a morphism `δ : P ⟶ E` and an extension `β` of `α` to the cone of `δ` such
that `g`, the identity and `β` form a morphism of triangles. -/
private lemma exists_mappingCone_extension {R : Type u} [Ring R]
    {P E K : CochainComplex (ModuleCat.{v} R) ℤ} (hP : IsBoundedFiniteFree P)
    (hE : IsBoundedFiniteFree E) (α : E ⟶ K) {C : DerivedCategory (ModuleCat.{v} R)}
    (c : C ⟶ DerivedCategory.Q.obj E) (d : DerivedCategory.Q.obj K ⟶ C⟦(1 : ℤ)⟧)
    (hT : Triangle.mk c (DerivedCategory.Q.map α) d ∈ distTriang _)
    (g : DerivedCategory.Q.obj P ⟶ C) :
    ∃ (δ : P ⟶ E) (β : CochainComplex.mappingCone δ ⟶ K)
      (φ : DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle δ) ⟶
        Triangle.mk c (DerivedCategory.Q.map α) d),
      CochainComplex.mappingCone.inr δ ≫ β = α ∧ φ.hom₁ = g ∧ φ.hom₂ = 𝟙 _ ∧
        φ.hom₃ = DerivedCategory.Q.map β := by
  have := isKProjective_of_boundedFiniteFree hP
  have := isKProjective_of_boundedFiniteFree hE
  obtain ⟨δ, hδ⟩ := exists_chainMap_of_isKProjective P E (g ≫ c)
  have := isKProjective_of_boundedFiniteFree (boundedFiniteFree_mappingCone hP hE δ)
  have hsq : DerivedCategory.Q.map δ ≫ 𝟙 _ = g ≫ c := (Category.comp_id _).trans hδ
  obtain ⟨ψ, hψ₁, hψ₂⟩ := complete_distinguished_triangle_morphism _ _
    (DerivedCategory.mappingCone_triangle_distinguished δ) hT g (𝟙 _) hsq
  obtain ⟨β, hβ, hQβ⟩ := exists_chainMap_lift_under (CochainComplex.mappingCone.inr δ)
    (fun i ↦ (CochainComplex.mappingCone.snd δ).v i i (add_zero i))
    (fun i ↦ CochainComplex.mappingCone.inr_f_snd_v δ i) α ψ
    ((show DerivedCategory.Q.map (CochainComplex.mappingCone.inr δ) ≫ ψ =
      𝟙 _ ≫ DerivedCategory.Q.map α from hψ₁).trans (Category.id_comp _))
  exact ⟨δ, β, Triangle.homMk _ _ g (𝟙 _) ψ hsq hψ₁ hψ₂, hβ, rfl, rfl, hQβ.symm⟩

/-- Let `α : E ⟶ K` be, after the localizations at finitely many elements, an approximation of `K`
from the degree `n` by a bounded complex of finite free modules. Then `E` can be extended by a term
in the degree `n - 1` to such an approximation from the degree `n - 1`. -/
private lemma exists_next_local_approximation
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (f : ι → R)
    {E K : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (hE : IsBoundedFiniteFree E) (α : E ⟶ K) (n b : ℤ) (hnb : n ≤ b + 1)
    [E.IsStrictlyGE n] [E.IsStrictlyLE b]
    (hlocal : ∀ k m, IsPseudoCoherentFrom
      ((localizationAwayFunctorAux (f k)).obj (DerivedCategory.Q.obj K)) m)
    (hiso : ∀ k i, n < i → IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).map
        ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map α))))
    (hepi : ∀ k, Epi
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) n).map
        ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map α)))) :
    ∃ (F : CochainComplex (ModuleCat.{max u v} R) ℤ) (ι : E ⟶ F) (β : F ⟶ K),
      IsBoundedFiniteFree F ∧ F.IsStrictlyGE (n - 1) ∧ F.IsStrictlyLE b ∧
      ι ≫ β = α ∧ (∀ i, n ≤ i → IsIso (ι.f i)) ∧
      (∀ k i, n - 1 < i → IsIso
        ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).map
          ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map β)))) ∧
      (∀ k, Epi
        ((DerivedCategory.homologyFunctor
            (ModuleCat.{max u v} (Localization.Away (f k))) (n - 1)).map
          ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map β)))) := by
  have hT := inv_rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished α)
  have hC (k : ι) := isLE_and_finite_homology_of_approximation (f k) hE hT n rfl rfl (hlocal k)
    (hiso k) (hepi k)
  obtain ⟨P, hP, _, _, g, hgiso, hgepi⟩ := exists_local_top_approximation f _ n (fun k ↦ (hC k).2)
    (fun k ↦ (DerivedCategory.isLE_iff _ n).mp (hC k).1)
  obtain ⟨δ, β, φ, hβ, hφ₁, hφ₂, hφ₃⟩ := exists_mappingCone_extension hP hE α _ _ hT g
  obtain ⟨hge, hle, hinr⟩ := isStrictly_mappingCone_and_isIso_inr δ n b hnb
  have h (k : ι) := homology_map_hom₃_of_hom₁ (f k)
    (DerivedCategory.mappingCone_triangle_distinguished δ) hT φ (by rw [hφ₂]; exact IsIso.id _) n
    (fun i hi ↦ hφ₁ ▸ hgiso k i hi) (hφ₁ ▸ hgepi k)
  exact ⟨_, CochainComplex.mappingCone.inr δ, β, boundedFiniteFree_mappingCone hP hE δ, hge,
    hle, hβ, hinr, fun k i hi ↦ hφ₃ ▸ (h k).1 i hi, fun k ↦ hφ₃ ▸ (h k).2⟩

/-- An approximation of a complex `K` from the degree `n`, after the localizations at the elements
`f k`: a bounded complex of finite free modules in degrees `[n, b]` with a morphism to `K` that
induces, after each localization, isomorphisms on the cohomology above `n` and an epimorphism in the
degree `n`. -/
private structure LocalFiniteFreeApproximation {R : Type u} [CommRing R]
    {ι : Type v} (f : ι → R)
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (b n : ℤ) where
  /-- The approximating complex. -/
  complex : CochainComplex (ModuleCat.{max u v} R) ℤ
  /-- The morphism to `K`. -/
  map : complex ⟶ K
  /-- The complex is a bounded complex of finite free modules. -/
  finiteFree : IsBoundedFiniteFree complex
  /-- The complex vanishes below the degree `n`. -/
  ge : complex.IsStrictlyGE n
  /-- The complex vanishes above the degree `b`. -/
  le : complex.IsStrictlyLE b
  /-- After each localization the morphism is an isomorphism on the cohomology above `n`. -/
  iso : ∀ k i, n < i → IsIso
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).map
      ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map map)))
  /-- After each localization the morphism is an epimorphism on the cohomology in degree `n`. -/
  epi : ∀ k, Epi
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) n).map
      ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map map)))

/-- If the localizations of `K` have no cohomology above the degree `b`, then the zero complex
approximates `K` from every degree `n > b`. -/
private lemma nonempty_localFiniteFreeApproximation
    {R : Type u} [CommRing R] {ι : Type v} (f : ι → R)
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (b n : ℤ) (hn : b < n)
    (hvan : ∀ k i, b < i → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).obj
        ((localizationAwayFunctorAux (f k)).obj (DerivedCategory.Q.obj K)))) :
    Nonempty (LocalFiniteFreeApproximation f K b n) := by
  have hzero : IsBoundedFiniteFree (0 : CochainComplex (ModuleCat.{max u v} R) ℤ) := by
    refine ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩, fun i ↦ ?_⟩
    have : Subsingleton ((0 : CochainComplex (ModuleCat.{max u v} R) ℤ).X i) :=
      ModuleCat.subsingleton_of_isZero
        ((HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _))
    exact ⟨Module.Finite.of_finite, Module.Free.of_subsingleton R _⟩
  have hiso (k : ι) (i : ℤ) (hi : b < i) : IsIso
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).map
        ((localizationAwayFunctorAux (f k)).map
          (DerivedCategory.Q.map (0 : (0 : CochainComplex (ModuleCat.{max u v} R) ℤ) ⟶ K)))) :=
    (localizationAway_homology_isZero (f k) _ i
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).map_isZero
        (DerivedCategory.Q.map_isZero (isZero_zero _)))).isIso (hvan k i hi) _
  exact ⟨{
    complex := 0
    map := 0
    finiteFree := hzero
    ge := inferInstance
    le := inferInstance
    iso := fun k i hi ↦ hiso k i (hn.trans hi)
    epi := fun k ↦ have := hiso k n hn; inferInstance }⟩

/-- An approximation from the degree `n ≤ b + 1` extends to one from the degree `m = n - 1`, by a
morphism that is an isomorphism in the degrees `≥ n`. -/
private lemma LocalFiniteFreeApproximation.exists_next
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] {f : ι → R}
    {K : CochainComplex (ModuleCat.{max u v} R) ℤ} {b n m : ℤ}
    (a : LocalFiniteFreeApproximation f K b n) (hnb : n ≤ b + 1) (hm : m = n - 1)
    (hK : ∀ k m, IsPseudoCoherentFrom
      ((localizationAwayFunctorAux (f k)).obj (DerivedCategory.Q.obj K)) m) :
    ∃ (a' : LocalFiniteFreeApproximation f K b m) (g : a.complex ⟶ a'.complex),
      g ≫ a'.map = a.map ∧ ∀ i, n ≤ i → IsIso (g.f i) := by
  subst hm
  have := a.ge
  have := a.le
  obtain ⟨F, g, β, hF, hge, hle, hcomm, hg, hi, he⟩ :=
    exists_next_local_approximation f a.finiteFree a.map n b hnb hK a.iso a.epi
  exact ⟨⟨F, β, hF, hge, hle, hi, he⟩, g, hcomm, hg⟩

/-- If the transition maps of a sequence of complexes are isomorphisms in the degree `i` from the
stage `k` on, then the map from the stage `k` to the colimit is an isomorphism in the degree `i`. -/
private lemma isIso_f_colimit_ι {R : Type u} [Ring R]
    (D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ) (k : ℕ) (i : ℤ)
    (h : ∀ j, k ≤ j → IsIso ((D.map (homOfLE (Nat.le_succ j))).f i)) :
    IsIso ((colimit.ι D k).f i) := by
  have hD : (D ⋙ HomologicalComplex.eval _ _ i).IsEventuallyConstantFrom k := fun l g ↦ by
    rw [Subsingleton.elim g (homOfLE (leOfHom g))]
    exact isIso_map_of_nat _ (leOfHom g) h
  exact hD.isIso_ι_of_isColimit
    (isColimitOfPreserves (HomologicalComplex.eval _ _ i) (colimit.isColimit D))

/-- A sequence of successive approximations of `K` has a colimit `F` over `K`. In each degree it is
the term of a late enough approximation. -/
private lemma exists_colimit_of_approximations
    {R : Type u} [CommRing R] {ι : Type v} {f : ι → R}
    {K : CochainComplex (ModuleCat.{max u v} R) ℤ} {b : ℤ} {d : ℕ → ℤ} (hd : Antitone d)
    (a : ∀ k, LocalFiniteFreeApproximation f K b (d k))
    (g : ∀ k, (a k).complex ⟶ (a (k + 1)).complex) (hg : ∀ k, g k ≫ (a (k + 1)).map = (a k).map)
    (hiso : ∀ k i, d k ≤ i → IsIso ((g k).f i)) :
    ∃ (F : CochainComplex (ModuleCat.{max u v} R) ℤ) (α : F ⟶ K) (φ : ∀ k, (a k).complex ⟶ F),
      (∀ k, φ k ≫ α = (a k).map) ∧ ∀ k i, d k ≤ i → IsIso ((φ k).f i) := by
  let D : ℕ ⥤ CochainComplex (ModuleCat.{max u v} R) ℤ := Functor.ofSequence g
  let c : Cocone D := ⟨K, NatTrans.ofSequence (fun k ↦ (a k).map) (fun k ↦ by
    refine Eq.trans ?_ (Category.comp_id _).symm
    exact (congrArg (· ≫ (a (k + 1)).map) (Functor.ofSequence_map_homOfLE_succ g k)).trans (hg k))⟩
  refine ⟨colimit D, colimit.desc D c, colimit.ι D, fun k ↦ colimit.ι_desc c k, fun k i hi ↦ ?_⟩
  refine isIso_f_colimit_ι D k i fun j hj ↦ ?_
  rw [show D.map (homOfLE (Nat.le_succ j)) = g j from Functor.ofSequence_map_homOfLE_succ g j]
  exact hiso j i ((hd hj).trans hi)

/-- Let `φ : E ⟶ F` be a morphism of complexes that is an isomorphism in the degrees `i - 1`, `i`
and `i + 1`. If `φ ≫ α` induces an isomorphism on `Hⁱ` after the localization at `f`, so does `α`.
-/
private lemma isIso_homology_localizationAway_of_comp {R : Type u} [CommRing R] (f : R)
    {E F K : CochainComplex (ModuleCat.{max u v} R) ℤ} (φ : E ⟶ F) (α : F ⟶ K) (i : ℤ)
    (h₁ : IsIso (φ.f (i - 1))) (h₂ : IsIso (φ.f i)) (h₃ : IsIso (φ.f (i + 1)))
    (h : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
      ((localizationAwayFunctorAux f).map (DerivedCategory.Q.map (φ ≫ α))))) :
    IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
      ((localizationAwayFunctorAux f).map (DerivedCategory.Q.map α))) := by
  have hq := quasiIsoAt_of_isIso_components φ i
  have hφ : IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).map
      (DerivedCategory.Q.map φ)) := by
    change IsIso ((DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor _ i).map _)
    rw [NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ i)]
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp hq
  have := (localizationAway_homologyMap_epi_and_isIso f (DerivedCategory.Q.map φ) i).2 inferInstance
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  exact IsIso.of_isIso_comp_left
    ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away f)) i).map
      ((localizationAwayFunctorAux f).map (DerivedCategory.Q.map φ))) _

/-- If the localizations of `K` at finitely many elements are pseudo-coherent, without cohomology
above the degree `b`, then there is a complex `F` of finite free modules in the degrees `≤ b` with a
morphism to `K` that becomes an isomorphism in the derived category after each of the localizations.
-/
private lemma exists_local_finiteFree_resolution
    {R : Type u} [CommRing R] {ι : Type v} [Finite ι] (f : ι → R)
    (K : CochainComplex (ModuleCat.{max u v} R) ℤ) (b : ℤ)
    (hK : ∀ k m, IsPseudoCoherentFrom
      ((localizationAwayFunctorAux (f k)).obj (DerivedCategory.Q.obj K)) m)
    (hvan : ∀ k i, b < i → IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} (Localization.Away (f k))) i).obj
        ((localizationAwayFunctorAux (f k)).obj (DerivedCategory.Q.obj K)))) :
    ∃ (F : CochainComplex (ModuleCat.{max u v} R) ℤ) (α : F ⟶ K),
      (∀ i, Module.Finite R (F.X i) ∧ Module.Free R (F.X i)) ∧
      F.IsStrictlyLE b ∧ ∀ k,
        IsIso ((localizationAwayFunctorAux (f k)).map (DerivedCategory.Q.map α)) := by
  let d (k : ℕ) : ℤ := b + 1 - k
  obtain ⟨a₀⟩ := nonempty_localFiniteFreeApproximation f K b (d 0) (by simp [d]) hvan
  choose next g hg hiso using fun (k : ℕ) (a : LocalFiniteFreeApproximation f K b (d k)) ↦
    a.exists_next (m := d (k + 1)) (by simp [d]) (by simp only [d]; lia) hK
  let a : ∀ k : ℕ, LocalFiniteFreeApproximation f K b (d k) := Nat.rec a₀ next
  obtain ⟨F, α, φ, hφ, hF⟩ := exists_colimit_of_approximations
    (fun k l hkl ↦ by simp only [d]; lia) a (fun k ↦ g k (a k)) (fun k ↦ hg k (a k))
    (fun k ↦ hiso k (a k))
  refine ⟨F, α, fun i ↦ ?_, ?_, fun l ↦ ?_⟩
  · have := hF (b + 1 - i).toNat i (by simp only [d]; lia)
    let e := (asIso ((φ (b + 1 - i).toNat).f i)).toLinearEquiv
    obtain ⟨h₁, h₂⟩ := (a (b + 1 - i).toNat).finiteFree.finiteFree i
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  · rw [CochainComplex.isStrictlyLE_iff]
    intro i hi
    have := hF 0 i (by simp only [d]; lia)
    have := (a 0).le
    exact ((a 0).complex.isZero_of_isStrictlyLE b i hi).of_iso (asIso ((φ 0).f i)).symm
  · rw [DerivedCategory.isIso_iff]
    intro i
    let k := (b + 2 - i).toNat
    have hk : d k ≤ i - 1 := by simp only [d, k]; lia
    exact isIso_homology_localizationAway_of_comp (f l) (φ k) α i (hF k _ hk) (hF k _ (by lia))
      (hF k _ (by lia)) (hφ k ▸ (a k).iso l i (by lia))

/-- A morphism in the derived category of modules is an isomorphism if its restrictions along a
jointly surjective family of open immersions are. -/
private lemma isIso_derived_of_restriction_cover
    {Y : Scheme.{u}} {ι : Type*} (X : ι → Scheme.{u}) (j : ∀ i, X i ⟶ Y)
    [∀ i, IsOpenImmersion (j i)] (hcover : ∀ y : Y, ∃ i x, j i x = y)
    {M N : DerivedCategory Y.Modules} (α : M ⟶ N)
    (hα : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (j i)).mapDerivedCategory.map α)) :
    IsIso α := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_stalk _ fun y ↦ ?_
  obtain ⟨i, x, rfl⟩ := hcover y
  have := ((Scheme.Modules.restrictFunctor (j i)).isIso_mapDerivedCategory_map_iff α).mp (hα i) n
  refine (NatIso.isIso_map_iff (Scheme.Modules.restrictStalkNatIso (j i) x) _).mp ?_
  exact Functor.map_isIso
    (Scheme.Modules.toPresheaf (X i) ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x) _

/-- The restriction of an `m`-pseudo-coherent object along an open immersion is `m`-pseudo-coherent.
-/
private lemma isPseudoCoherentFrom_restriction
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (E : DerivedCategory Y.Modules) (m : ℤ)
    (hE : AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) E m) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom (X := X.toRingedSpace)
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj E) m :=
  RingedSpace.IsPseudoCoherentFrom.of_iso (X := X.toRingedSpace)
    (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isPseudoCoherentFrom_derivedPullback
      j.toLRSHom.toShHom E m hE) ((Scheme.Modules.derivedRestrictIsoDerivedPullback j).app E).symm

/-- A quasi-compact open subscheme `j : Y ⟶ Spec A` is covered by finitely many principal opens
`Spec A_f` of `Spec A`. -/
private lemma exists_principal_cover_of_open_immersion
    {A : CommRingCat.{u}} {Y : Scheme.{u}} (j : Y ⟶ Spec A)
    [IsOpenImmersion j] [CompactSpace Y] :
    ∃ (ι : Type u) (_ : Finite ι) (f : ι → A)
      (l : ∀ i, Spec (.of (Localization.Away (f i))) ⟶ Y),
      (∀ i, IsOpenImmersion (l i)) ∧
      (∀ i, l i ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i))))) ∧
      (∀ y : Y, ∃ i x, l i x = y) := by
  classical
  have hc : IsCompact (Set.range j) := isCompact_range j.continuous
  obtain ⟨s, hs, heq⟩ := (isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis _
    PrimeSpectrum.isTopologicalBasis_basic_opens PrimeSpectrum.isCompact_basicOpen
    (Set.range j)).mp ⟨hc, j.isOpenEmbedding.isOpen_range⟩
  let g (a : A) := Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
  have hg (a : A) : Set.range (g a) =
      ((PrimeSpectrum.basicOpen a : Opens (PrimeSpectrum A)) : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away a) a
  have hle (i : {a : A // a ∈ s}) : Set.range (g i.1) ⊆ Set.range j := fun x hx ↦
    heq ▸ Set.mem_iUnion₂.mpr ⟨i.1, i.2, hg i.1 ▸ hx⟩
  refine ⟨{a : A // a ∈ s}, hs.to_subtype, Subtype.val,
    fun i ↦ IsOpenImmersion.lift j (g i.1) (hle i), fun i ↦ inferInstance,
    fun i ↦ IsOpenImmersion.lift_fac j (g i.1) (hle i), fun y ↦ ?_⟩
  obtain ⟨a, ha, hy⟩ := Set.mem_iUnion₂.mp (heq ▸ (⟨y, rfl⟩ : j y ∈ Set.range j) :
    j y ∈ ⋃ i ∈ s, ((PrimeSpectrum.basicOpen i : Opens (PrimeSpectrum A)) : Set (PrimeSpectrum A)))
  obtain ⟨x, hx⟩ : j y ∈ Set.range (g a) := by rwa [hg]
  refine ⟨⟨a, ha⟩, x, j.isOpenEmbedding.injective ?_⟩
  change (IsOpenImmersion.lift j (g a) (hle ⟨a, ha⟩) ≫ j) x = j y
  rw [IsOpenImmersion.lift_fac]
  exact hx

attribute [local instance] AlgebraicGeometry.tilde.preservesFiniteLimits

/-- The restriction of derived categories along a composite of open immersions is the composite of
the restrictions. -/
private noncomputable def restrictionCompIso
    {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    (Scheme.Modules.restrictFunctor (f ≫ g)).mapDerivedCategory ≅
      (Scheme.Modules.restrictFunctor g).mapDerivedCategory ⋙
        (Scheme.Modules.restrictFunctor f).mapDerivedCategory :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
    (Scheme.Modules.restrictFunctorComp f g) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso _ _

/-- For the localization `A_f` the functor `M ↦ M ⊗ A_f` is additive. -/
private local instance localization_additive (A : CommRingCat.{u}) (f : A) :
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))).Additive :=
  ModuleCat.additive_extendScalars _

/-- For the localization `A_f` the functor `M ↦ M ⊗ A_f` is left exact. -/
private local instance localization_preservesFiniteLimits
    (A : CommRingCat.{u}) (f : A) :
    PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))) :=
  ModuleCat.extendScalars_preservesFiniteLimits_of_flat' _
    (RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (Localization.Away f) (Submonoid.powers f)))

/-- For an object `M` of `D(A)` the restriction of `M^~` to `Spec A_f` is the sheaf associated to
the localization of `M` at `f`. -/
private noncomputable def localizationTildeIso (A : CommRingCat.{u}) (f : A) :
    (tilde.functor A).mapDerivedCategory ⋙
      (Scheme.Modules.restrictFunctor
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))))).mapDerivedCategory ≅
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))).mapDerivedCategory ⋙
      (tilde.functor (CommRingCat.of (Localization.Away f))).mapDerivedCategory :=
  (DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso (tilde.functor A)
    (Scheme.Modules.restrictFunctor
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))))).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _
      ((ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))) ⋙
        tilde.functor (CommRingCat.of (Localization.Away f)))
      (Functor.isoWhiskerLeft (tilde.functor A) (Scheme.Modules.restrictFunctorIsoPullback _) ≪≫
        AlgebraicGeometry.pullbackTildeIso A _
          (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f)))
      (tilde.functor (CommRingCat.of (Localization.Away f)))

/-- If the sheaf associated to an object `M` of `D(A)` is `m`-pseudo-coherent, then so is `M`. -/
private lemma isPseudoCoherentFrom_of_tildeDerived
    (A : CommRingCat.{u}) (M : DerivedCategory (ModuleCat.{u} A)) (m : ℤ)
    (hM : AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom (X := (Spec A).toRingedSpace)
      ((tilde.functor A).mapDerivedCategory.obj M) m) :
    DCAG.PseudoCoherence.IsPseudoCoherentFrom M m := by
  let e := DerivedCategory.Q.objObjPreimageIso M
  have h := RingedSpace.IsPseudoCoherentFrom.of_iso (X := (Spec A).toRingedSpace) hM
    (((tilde.functor A).mapDerivedCategory.mapIso e).symm ≪≫
      (tilde.functor A).mapDerivedCategoryFactors.app _)
  exact ((AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_tilde_iff _ m).mp h).of_iso e

/-- Every object with quasi-coherent cohomology on an open subscheme `j : Y ⟶ Spec A`, with `j`
quasi-compact, is the restriction of the complex of sheaves associated to a complex of modules. -/
private lemma exists_iso_restrict_tilde
    (A : CommRingCat.{u}) {Y : Scheme.{u}} (j : Y ⟶ Spec A) [IsOpenImmersion j] [QuasiCompact j]
    (E : AlgebraicGeometry.QuasicoherentDerivedCategory Y) :
    ∃ K : CochainComplex (ModuleCat.{u} A) ℤ, Nonempty
      ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        ((tilde.functor A).mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅ E.obj) := by
  obtain ⟨F, ⟨eF⟩⟩ := AlgebraicGeometry.exists_quasicoherentDerived_lift j E
  obtain ⟨M, ⟨eM⟩⟩ := exists_iso_tilde_mapDerivedCategory _ F.obj F.2
  exact ⟨_, ⟨(Scheme.Modules.restrictFunctor j).mapDerivedCategory.mapIso
    ((tilde.functor A).mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso M) ≪≫ eM) ≪≫
      (Scheme.Modules.derivedRestrictIsoDerivedPullback j).app F.obj ≪≫ eF⟩⟩

/-- For a principal open `l : Spec A_f ⟶ Y` of `Spec A` that lies in the open subscheme
`j : Y ⟶ Spec A`, the restriction of `(M^~)|_Y` along `l` is the sheaf associated to the
localization of `M` at `f`. -/
private noncomputable def restrictTildeRestrictIso
    {A : CommRingCat.{u}} {Y : Scheme.{u}} (j : Y ⟶ Spec A) [IsOpenImmersion j] (f : A)
    (l : Spec (.of (Localization.Away f)) ⟶ Y) [IsOpenImmersion l]
    (h : l ≫ j = Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))) :
    ((tilde.functor A).mapDerivedCategory ⋙ (Scheme.Modules.restrictFunctor j).mapDerivedCategory) ⋙
      (Scheme.Modules.restrictFunctor l).mapDerivedCategory ≅
    (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Localization.Away f))).mapDerivedCategory ⋙
      (tilde.functor (CommRingCat.of (Localization.Away f))).mapDerivedCategory :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ ((restrictionCompIso l j).symm ≪≫
    DCAG.DerivedCategoryComparisons.mapDerivedCategoryIsoOfNatIso _ _
      (Scheme.Modules.restrictFunctorCongr h)) ≪≫
    localizationTildeIso A f

/-- Every pseudo-coherent object on a quasi-compact open subscheme `j : Y ⟶ Spec A` is the
restriction of the complex of sheaves associated to a bounded-above complex of finite free
`A`-modules. -/
private lemma exists_finiteFree_resolution_on_open
    (A : CommRingCat.{u}) {Y : Scheme.{u}} (j : Y ⟶ Spec A)
    [IsOpenImmersion j] [QuasiCompact j] [CompactSpace Y]
    (E : DerivedCategory Y.Modules)
    (hE : AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := Y.toRingedSpace) E) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (b : ℤ),
      P.IsStrictlyLE b ∧ (∀ i, Module.Finite A (P.X i) ∧ Module.Free A (P.X i)) ∧
      Nonempty ((Scheme.Modules.restrictFunctor j).mapDerivedCategory.obj
        ((tilde.functor A).mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≅ E) := by
  obtain ⟨K, ⟨e⟩⟩ := exists_iso_restrict_tilde A j
    ⟨E, AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent Y E hE⟩
  obtain ⟨ι, _, f, l, _, hfac, hcover⟩ := exists_principal_cover_of_open_immersion j
  let r (i : ι) := restrictTildeRestrictIso j (f i) (l i) (hfac i)
  have hlocal (i : ι) (m : ℤ) : IsPseudoCoherentFrom
      ((localizationAwayFunctorAux (f i)).obj (DerivedCategory.Q.obj K)) m := by
    obtain ⟨L, hL, eL⟩ := hE
    have hm : AlgebraicGeometry.RingedSpace.IsPseudoCoherentFrom (X := Y.toRingedSpace) E m :=
      ⟨L, hL m, eL⟩
    exact isPseudoCoherentFrom_of_tildeDerived (.of (Localization.Away (f i))) _ m
      ((isPseudoCoherentFrom_restriction (l i) _ m (hm.of_iso e.symm)).of_iso
        ((r i).app (DerivedCategory.Q.obj K)))
  obtain ⟨b, hb⟩ := exists_uniform_local_homology_bound f (DerivedCategory.Q.obj K) 0
    (fun i ↦ hlocal i 0)
  obtain ⟨P, α, hP, hPb, hα⟩ := exists_local_finiteFree_resolution f K b hlocal
    (fun i n hn ↦ hb i n hn.le)
  have hφ : IsIso (((tilde.functor A).mapDerivedCategory ⋙
      (Scheme.Modules.restrictFunctor j).mapDerivedCategory).map (DerivedCategory.Q.map α)) := by
    refine isIso_derived_of_restriction_cover (fun i ↦ Spec (.of (Localization.Away (f i))))
      l hcover _ fun i ↦ (NatIso.isIso_map_iff (r i) (DerivedCategory.Q.map α)).mpr ?_
    have := hα i
    exact Functor.map_isIso (tilde.functor (.of (Localization.Away (f i)))).mapDerivedCategory
      ((localizationAwayFunctorAux (f i)).map (DerivedCategory.Q.map α))
  exact ⟨P, b, hPb, hP, ⟨asIso (((tilde.functor A).mapDerivedCategory ⋙
    (Scheme.Modules.restrictFunctor j).mapDerivedCategory).map (DerivedCategory.Q.map α)) ≪≫ e⟩⟩

/-- The sheaf associated to a finite free module is a finite free sheaf. -/
private lemma exists_finite_free_sheaf_iso
    {R : CommRingCat.{u}} (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Free R M] :
    ∃ I : Type u, Finite I ∧ Nonempty ((tilde.functor R).obj M ≅ SheafOfModules.free I) := by
  exact ⟨Module.Free.ChooseBasisIndex R M, inferInstance,
    ⟨(tilde.functor R).mapIso (Module.Free.chooseBasis R M).repr.toModuleIso ≪≫
      AlgebraicGeometry.tildeFinsupp _⟩⟩

/-- For an affine scheme `X`, an open `U` and a complex `F` of `Γ(X, ⊤)`-modules, the restriction to
`U` of the complex of sheaves on `X` associated to `F`, computed termwise, represents the
restriction of the object of `D(Spec Γ(X, ⊤))` associated to `F` along `U ⟶ X ≅ Spec Γ(X, ⊤)`. -/
private noncomputable def restrictModulesTildeIso
    (X : Scheme.{u}) [IsAffine X] (U : X.Opens) (F : CochainComplex (ModuleCat.{u} Γ(X, ⊤)) ℤ) :
    DerivedCategory.Q.obj (((RingedSpace.restrictModules X.toRingedSpace U).mapHomologicalComplex
      (.up ℤ)).obj
        (((Scheme.Modules.restrictFunctor X.isoSpec.hom).mapHomologicalComplex (.up ℤ)).obj
          (((tilde.functor Γ(X, ⊤)).mapHomologicalComplex (.up ℤ)).obj F))) ≅
    (Scheme.Modules.restrictFunctor (U.ι ≫ X.isoSpec.hom)).mapDerivedCategory.obj
      ((tilde.functor Γ(X, ⊤)).mapDerivedCategory.obj (DerivedCategory.Q.obj F)) :=
  let RX := Scheme.Modules.restrictFunctor X.isoSpec.hom
  let RU := Scheme.Modules.restrictFunctor U.ι
  have : (show OXMod.{u} X.toRingedSpace ⥤
      OXMod.{u} (X.toRingedSpace.restrict U.isOpenEmbedding) from RU).PreservesZeroMorphisms :=
    ⟨fun _ _ ↦ by ext V x; rfl⟩
  DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
      (AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X U) (.up ℤ)).app _) ≪≫
    (RU.mapDerivedCategoryFactors.app _).symm ≪≫
    RU.mapDerivedCategory.mapIso ((RX.mapDerivedCategoryFactors.app _).symm ≪≫
      RX.mapDerivedCategory.mapIso
        ((tilde.functor Γ(X, ⊤)).mapDerivedCategoryFactors.app F).symm) ≪≫
    ((restrictionCompIso U.ι X.isoSpec.hom).app _).symm

/-- The statement of `exists_boundedAbove_finiteFree_lift` for the standard derived category. -/
private lemma exists_boundedAbove_finiteFree_lift_standard
    (X : Scheme.{u}) [IsAffine X] (U : X.Opens) (hU : IsCompact (U : Set X))
    (E : DerivedCategory (OXMod.{u} (X.toRingedSpace.restrict U.isOpenEmbedding)))
    (hE : AlgebraicGeometry.RingedSpace.IsPseudoCoherent
      (X := X.toRingedSpace.restrict U.isOpenEmbedding) E) :
    ∃ P : CochainComplex (OXMod.{u} X.toRingedSpace) ℤ,
      (∃ b : ℤ, ∀ i : ℤ, b < i → CategoryTheory.Limits.IsZero (P.X i)) ∧
      (∀ i : ℤ, ∃ I : Type u, Finite I ∧ Nonempty
        (P.X i ≅ SheafOfModules.free (R := structureSheafOfRings X.toRingedSpace) I)) ∧
      Nonempty (DerivedCategory.Q.obj
        (((RingedSpace.restrictModules X.toRingedSpace U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≅ E) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : QuasiCompact U.ι := quasiCompact_opens_ι hU
  obtain ⟨F, b, hFb, hF, ⟨e⟩⟩ :=
    exists_finiteFree_resolution_on_open Γ(X, ⊤) (U.ι ≫ X.isoSpec.hom) E hE
  let RX := Scheme.Modules.restrictFunctor X.isoSpec.hom
  refine ⟨(RX.mapHomologicalComplex (.up ℤ)).obj
    (((tilde.functor Γ(X, ⊤)).mapHomologicalComplex (.up ℤ)).obj F), ⟨b, fun i hi ↦ ?_⟩,
    fun i ↦ ?_, ⟨restrictModulesTildeIso X U F ≪≫ e⟩⟩
  · exact RX.map_isZero ((tilde.functor _).map_isZero (F.isZero_of_isStrictlyLE b i hi))
  · obtain ⟨_, _⟩ := hF i
    obtain ⟨I, hI, ⟨ei⟩⟩ := exists_finite_free_sheaf_iso (F.X i)
    exact ⟨I, hI, ⟨RX.mapIso ei ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback X.isoSpec.hom).app _ ≪≫
      DCAG.AlgebraicGeometry.ProjTwistMono.pullbackObjFreeIso X.isoSpec.hom I⟩⟩

end PseudoCoherentOpenLift

open PseudoCoherentOpenLift

/-- [Stacks, Tag 08EE]. Let `U` be a quasi-compact open of an affine scheme `X`. Every
pseudo-coherent object of `D(𝒪_U)` is isomorphic to the restriction of a bounded-above complex of
finite free `𝒪_X`-modules. -/
@[stacks 08EE]
theorem exists_boundedAbove_finiteFree_lift
    (X : Scheme.{u}) [IsAffine X] (U : X.Opens)
    (hU : IsCompact (U : Set X))
    [HasDerivedCategory.{d} (OXMod.{u} (X.toRingedSpace.restrict U.isOpenEmbedding))]
    (E : DerivedCategory (OXMod.{u} (X.toRingedSpace.restrict U.isOpenEmbedding)))
    (hE : AlgebraicGeometry.RingedSpace.IsPseudoCoherent
      (X := X.toRingedSpace.restrict U.isOpenEmbedding) E) :
    ∃ P : CochainComplex (OXMod.{u} X.toRingedSpace) ℤ,
      (∃ b : ℤ, ∀ i : ℤ, b < i → CategoryTheory.Limits.IsZero (P.X i)) ∧
      (∀ i : ℤ, ∃ I : Type u, Finite I ∧ Nonempty
        (P.X i ≅ SheafOfModules.free (R := structureSheafOfRings X.toRingedSpace) I)) ∧
      Nonempty (DerivedCategory.Q.obj
        (((RingedSpace.restrictModules X.toRingedSpace U).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) ≅ E) := by
  let hD : HasDerivedCategory.{d} (OXMod.{u} (X.toRingedSpace.restrict U.isOpenEmbedding)) :=
    inferInstance
  let e := DCAG.Perfect.derivedEquivalence hD (HasDerivedCategory.standard _)
  let q := DCAG.Perfect.derivedEquivalenceCompQIso hD (HasDerivedCategory.standard _)
  obtain ⟨K, hK, ⟨eK⟩⟩ := hE
  obtain ⟨P, hb, hP, ⟨eP⟩⟩ := exists_boundedAbove_finiteFree_lift_standard X U hU (e.functor.obj E)
    ⟨K, hK, ⟨(q.app K).symm ≪≫ e.functor.mapIso eK⟩⟩
  exact ⟨P, hb, hP, ⟨e.functor.preimageIso (q.app _ ≪≫ eP)⟩⟩

end AlgebraicGeometry

end
