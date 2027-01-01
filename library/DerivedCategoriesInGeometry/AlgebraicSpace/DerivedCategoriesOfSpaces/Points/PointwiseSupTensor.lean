/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedFibreSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOnSites.DerivedTensor.ExistenceOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOnSites.KFlat.ResolutionsOnARingedSite
public import Preliminaries.CohomologyOnSites.KFlat.RestrictionToSlice
public import Preliminaries.CohomologyOnSites.PseudoCoherent.StrictlyPerfectApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Representatives
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.TensorOfStrictlyPerfectComplexes
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedTensorSup
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Global
public import SchemeTheory.Varieties.AmpleReducedDimensionOne.ExtensionByZero

/-!
# The pointwise supremum of a derived tensor product

Let $X$ be a Noetherian algebraic space and let $K$, $L$ be objects of
$D^-_{\operatorname{coh}}(X)$.  The support of $K \otimes^{\mathbf L} L$ is the intersection of the
supports of $K$ and $L$, and on it the pointwise suprema add.

## Main results

* `DCAG.AlgebraicSpace.isZero_homology_localization_iff`: the localization at a prime
  $\mathfrak p$ of an object `M` of $D(R)$ has nonzero cohomology in the degrees `i` with
  $\mathfrak p \in \operatorname{Supp} H^i(M)$.
* `DCAG.AlgebraicSpace.derivedLocalization_tensor`: localization commutes with the derived
  tensor product.
* `DCAG.AlgebraicSpace.chartSectionsTensorIso`: the derived sections over an affine étale
  chart commute with the derived tensor product on $D_{\operatorname{qc}}$.
* `DCAG.AlgebraicSpace.supp_tensorObj_and_supAt_tensorObj`: the support of `K ⊗^L L` is the
  intersection of the supports, and the pointwise suprema add up there (Lemma 3.8).

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 3.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 068I, 06Z0, 08IK, 09J9.

## Tags

algebraic space, support, derived tensor product
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicSpace

open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
  DCAG.AlgebraicSpace.DerivedNakayama
open _root_.DerivedCategory (isZero_iff_forall_isZero_homology)

attribute [-instance] CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Localization at a prime -/

section Localization

variable {R : Type u} [CommRing R] (p : PrimeSpectrum R)

/-- The cohomology of $M_{\mathfrak p}$ in degree `i` is nonzero exactly when $\mathfrak p$ is in
the support of $H^i(M)$. -/
theorem isZero_homology_localization_iff (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime p.asIdeal)) i).obj
      ((derivedLocalization p.asIdeal).obj M)) ↔ p ∉ Module.support R
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  rw [(homologyLocalizationIso p.asIdeal M i).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    Module.notMem_support_iff]
  exact (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M)).toEquiv.subsingleton_congr
    |>.symm

/-- The object $M_{\mathfrak p}$ is zero exactly when $\mathfrak p$ is in the support of no
$H^i(M)$. -/
theorem isZero_derivedLocalization_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    IsZero ((derivedLocalization p.asIdeal).obj M) ↔ ∀ i,
      p ∉ Module.support R ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).obj M) := by
  rw [isZero_iff_forall_isZero_homology]
  exact forall_congr' (isZero_homology_localization_iff p M)

/-- The localization of a bounded above object is bounded above. -/
theorem minus_derivedLocalization {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : DerivedCategory.TStructure.t.minus M) :
    DerivedCategory.TStructure.t.minus ((derivedLocalization p.asIdeal).obj M) := by
  obtain ⟨n, hn⟩ := hM
  have : M.IsLE n := hn
  refine ⟨n, (DerivedCategory.isLE_iff _ n).2 fun i hi ↦ ?_⟩
  rw [isZero_homology_localization_iff, Module.notMem_support_iff]
  have := ModuleCat.isZero_iff_subsingleton.1 (M.isZero_of_isLE n i hi)
  infer_instance

/-- The localization of an object with finite cohomology has finite cohomology. -/
theorem fgHomology_derivedLocalization {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : FGHomology M) : FGHomology ((derivedLocalization p.asIdeal).obj M) := fun i ↦
  have := hM i
  Module.Finite.equiv (homologyLocalizationIso p.asIdeal M i).toLinearEquiv.symm

/-- **The supports of the cohomology of a derived tensor product at a prime.**  Let `M` and `N` be
bounded above objects of $D(R)$ with finite cohomology, and let $\mathfrak p$ be a prime of `R`.
Then $(M \otimes^{\mathbf L}_R N)_{\mathfrak p}$ is zero if and only if $M_{\mathfrak p}$ or
$N_{\mathfrak p}$ is, and otherwise its top degree is the sum of their top degrees
(`CochainComplex.DerivedTensor.sup_derivedTensor` over the local ring $R_{\mathfrak p}$;
localization commutes with the derived tensor product, by AxiomMath's base change isomorphism). -/
theorem derivedLocalization_tensor {M N : TorAmplitudeTriangle.DerivedCat R}
    (hM : DerivedCategory.TStructure.t.minus M)
    (hN : DerivedCategory.TStructure.t.minus N) (hM' : FGHomology M) (hN' : FGHomology N) :
    (IsZero ((derivedLocalization p.asIdeal).obj
        (((canonicalDerivedTensorProductFunctor R).obj M).obj N)) ↔
      IsZero ((derivedLocalization p.asIdeal).obj M) ∨
        IsZero ((derivedLocalization p.asIdeal).obj N)) ∧
    (¬ IsZero ((derivedLocalization p.asIdeal).obj M) →
      ¬ IsZero ((derivedLocalization p.asIdeal).obj N) →
      ((derivedLocalization p.asIdeal).obj
          (((canonicalDerivedTensorProductFunctor R).obj M).obj N)).sup =
        ((derivedLocalization p.asIdeal).obj M).sup +
          ((derivedLocalization p.asIdeal).obj N).sup) := by
  let e := RingTheory.TorProducts.derivedTensorBaseChangeIso
    (algebraMap R (Localization.AtPrime p.asIdeal)) (totalDerivedExtensionScalars.{u, u, u} _) M N
  have h (h₁ : ¬ IsZero ((derivedLocalization p.asIdeal).obj M))
      (h₂ : ¬ IsZero ((derivedLocalization p.asIdeal).obj N)) :=
    have := fgHomology_derivedLocalization p hM' ((derivedLocalization p.asIdeal).obj M).sup
    have := fgHomology_derivedLocalization p hN' ((derivedLocalization p.asIdeal).obj N).sup
    sup_derivedTensor h₁ (minus_derivedLocalization p hM) h₂ (minus_derivedLocalization p hN)
  refine ⟨⟨fun h₀ ↦ or_iff_not_imp_left.2 fun h₁ ↦ not_not.1 fun h₂ ↦ ?_, ?_⟩, fun h₁ h₂ ↦
    (DerivedCategory.sup_eq_of_iso e).symm.trans (h h₁ h₂).2.2⟩
  · obtain ⟨hi, hne, -⟩ := h h₁ h₂
    exact hne ((asIso (RingTheory.TorProducts.cohomologyTensorProduct _ _ _ _).map).isZero_iff.2
      ((DerivedCategory.homologyFunctor _ _).map_isZero (e.isZero_iff.2 h₀)))
  · refine fun h₀ ↦ e.isZero_iff.1 (h₀.elim (fun h₁ ↦ ?_) fun h₂ ↦ ?_)
    · exact ((canonicalDerivedTensorProduct _).tensor.flip.obj _).map_isZero h₁
    · exact ((canonicalDerivedTensorProductFunctor _).obj _).map_isZero h₂

end Localization

/-! ### Derived sections over an affine étale chart -/

section Chart

open DCAG.PseudoCoherence

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- The point of `X` below a point `z` of the scheme of an étale chart `U`. -/
def chartImage (z : chartScheme U) : Pts X :=
  pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
    ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z)

omit [IsAffine (chartScheme U)] in
/-- Every point of `X` lies below a point of an affine étale chart. -/
theorem exists_chartImage_eq (x : Pts X) :
    ∃ (U : SmallEtale B S hS X.1) (_ : IsAffine (chartScheme U)) (z : chartScheme U),
      chartImage U z = x :=
  exists_chart_at X x

/-- **The degrees of nonzero cohomology at a point, on an affine étale chart**: for `E` with
quasi-coherent cohomology and a point `z` of an affine étale chart `U` with prime $\mathfrak p$,
they are the degrees of nonzero cohomology of the localization at $\mathfrak p$ of the derived
sections of `E` over `U`. -/
theorem cohomologyDegrees_chartImage {E : D B S hS X} (hE : Dqc X E) (z : chartScheme U) :
    cohomologyDegrees E (chartImage U z) = {i | ¬ IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedLocalization ((chartScheme U).isoSpec.hom z).asIdeal).obj
        (chartSections U E)))} := by
  ext i
  refine (mem_supportOfSheaf_iff_mem_support_sections X U ‹_› _ (hE i) z).trans ?_
  refine Iff.trans ?_ (isZero_homology_localization_iff ((chartScheme U).isoSpec.hom z)
    (chartSections U E) i).not.symm
  exact (Set.ext_iff.1 (chartSectionsHomologyEquiv U E hE i).support_eq _).symm.trans not_not.symm

/-- A point below `z` is in the support of `E` exactly when the localization of the derived sections
of `E` is nonzero. -/
theorem chartImage_mem_supp_iff {E : D B S hS X} (hE : Dqc X E) (z : chartScheme U) :
    chartImage U z ∈ supp X E ↔
      ¬ IsZero ((derivedLocalization ((chartScheme U).isoSpec.hom z).asIdeal).obj
        (chartSections U E)) := by
  rw [mem_supp_iff_nonempty_cohomologyDegrees, cohomologyDegrees_chartImage U hE,
    isZero_iff_forall_isZero_homology, not_forall]
  rfl

/-- The derived sections of `E` over an affine étale chart are bounded above if `E` is. -/
theorem minus_chartSections {E : D B S hS X} (hE : Dqc X E)
    (hE' : DerivedCategory.TStructure.t.minus E) :
    DerivedCategory.TStructure.t.minus (chartSections U E) := by
  obtain ⟨n, hn⟩ := hE'
  have : E.IsLE n := hn
  refine ⟨n, (DerivedCategory.isLE_iff _ n).2 fun i hi ↦ ModuleCat.isZero_iff_subsingleton.2 ?_⟩
  exact (chartSectionsHomologyEquiv U E hE i).toEquiv.subsingleton_congr.2
    (DCAG.subsingleton_of_isZero (E.isZero_of_isLE n i hi) (Opposite.op U))

/-- An object with quasi-coherent cohomology is, on an affine étale chart, the object associated to
its derived sections (Stacks 06Z0). -/
def associatedChartSectionsIso {E : D B S hS X} (hE : Dqc X E) :
    (representedAffineDerivedAssociated B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
      (chartSections U E) ≅ (pull (representedChartToSpace X U)).obj E :=
  let e := (smallEtaleDerivedModulePullbackIsoEtale B S hS (representedChartToSpace X U)
    (isEtale_representedChartToSpace X U)).app E
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS
    ((SmallEtale.toOver B S hS X.1).obj U) _ ((QcohDerived B S hS _).prop_of_iso e
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (representedChartToSpace X U)
        E hE))
  asIso ((representedAffineDerivedAdjunction B S hS _).counit.app _) ≪≫ e.symm

/-- **The derived sections over an affine étale chart commute with the derived tensor product** of
objects with quasi-coherent cohomology.  Pullback to the chart commutes with the derived tensor
product (Stacks 07A4), and so does the functor from modules to associated modules (AxiomMath's
`AlgebraicGeometry.Space.representedAffineDerivedTensorBifunctorIso`), which is fully faithful. -/
def chartSectionsTensorIso {K L : D B S hS X} (hK : Dqc X K) (hL : Dqc X L) :
    chartSections U (tensorObj K L) ≅
      ((canonicalDerivedTensorProductFunctor Γ(chartScheme U, ⊤)).obj (chartSections U K)).obj
        (chartSections U L) :=
  (representedAffineDerivedAssociatedFullyFaithful B S hS _).preimageIso
    (associatedChartSectionsIso U (qcohDerived_smallEtaleDerivedTensor X K L hK hL) ≪≫
      (smallEtaleDerivedPullbackTensorIso (representedChartToSpace X U)).app (K, L) ≪≫
      ((tensor _).mapIso (associatedChartSectionsIso U hK).symm).app _ ≪≫
      ((tensor _).obj _).mapIso (associatedChartSectionsIso U hL).symm ≪≫
      ((representedAffineDerivedTensorBifunctorIso B S hS _).app (chartSections U K)).app
        (chartSections U L))

/-- The ring of an affine étale chart of a locally Noetherian algebraic space is Noetherian. -/
theorem isNoetherianRing_chartScheme
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :
    IsNoetherianRing Γ(chartScheme U, ⊤) :=
  have : IsLocallyNoetherian (chartScheme U) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) X.2).1 hX
      _ U.obj.hom U.property
  IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩

end Chart

/-! ### Supports and top degrees of a derived tensor product -/

section Main

open DCAG.PseudoCoherence

/-- Let `X` be locally Noetherian and `U` an affine étale chart.  The complex of sections on `U` of
an object of $D^-_{\operatorname{coh}}(X)$ is pseudo-coherent (Stacks 066E). -/
private lemma isPseudoCoherent_chartSections {X : AlgebraicSpaces B S hS}
    (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
    (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)] {E : D B S hS X}
    (hE : DminusCoh X E) :
    DCAG.PseudoCoherence.IsPseudoCoherent (chartSections U E) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
    ⟨hX⟩
  have := isNoetherianRing_chartScheme U hX
  have hEq : Dqc X E := fun j ↦ (hE.2 j).1
  obtain ⟨n, hn⟩ := hE.1
  obtain ⟨m, hm⟩ := minus_chartSections U hEq ⟨n, (DerivedCategory.isLE_iff E n).2 hn⟩
  exact (pseudoCoherent_iff_boundedAbove_finite_homology.{u, u} _ 0 PUnit.{u + 1}).2.1.2
    ⟨⟨m, (DerivedCategory.isLE_iff _ m).1 hm⟩, fgHomology_chartSections U E hEq hE.2⟩

variable {X : AlgebraicSpaces B S hS}
  (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
  {K L : D B S hS X} (hK : DminusCoh X K) (hL : DminusCoh X L)

include hX hK hL

/-- On a locally Noetherian algebraic space $D^-_{\operatorname{coh}}(X)$ is closed under the
derived tensor product.  On an affine étale chart the sections of an object of
$D^-_{\operatorname{coh}}(X)$ form a pseudo-coherent complex, and the derived tensor product of
pseudo-coherent complexes of modules is pseudo-coherent ([Stacks, Tag 0DJE]). -/
theorem dminusCoh_tensorObj : DminusCoh X (tensorObj K L) := by
  have hKq : Dqc X K := fun i ↦ (hK.2 i).1
  have hLq : Dqc X L := fun i ↦ (hL.2 i).1
  have hq := qcohDerived_smallEtaleDerivedTensor X K L hKq hLq
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)) :=
    ⟨hX⟩
  obtain ⟨a, ha⟩ := hK.1
  obtain ⟨b, hb⟩ := hL.1
  have : K.IsLE a := (DerivedCategory.isLE_iff K a).2 ha
  have : L.IsLE b := (DerivedCategory.isLE_iff L b).2 hb
  have := isLE_tensorObj K L a b
  refine ⟨⟨a + b, fun i hi ↦ (tensorObj K L).isZero_of_isLE (a + b) i hi⟩, fun i ↦ ?_⟩
  have h := (isCoherent_iff_isQuasicoherentOnSite_and_isFiniteType B S hS X.1 X.2 _).2 ⟨hq i,
    DCAG.SheafOfModules.presheaf_isFiniteType_of_isFiniteTypeOnSite _
      ((isFiniteTypeOnSite_iff_forall_affine_moduleFinite B S hS X.1 X.2 _
        (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 _ (hq i))).2 ?_)⟩
  · exact ⟨h.toIsQuasicoherentOnSite, h.toIsCoherentOnSite⟩
  intro (U : SmallEtale B S hS X.1) hU
  have : IsAffine (chartScheme U) := hU
  have := isNoetherianRing_chartScheme U hX
  have hfin : Module.Finite Γ(chartScheme U, ⊤)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) i).obj
        (((canonicalDerivedTensorProductFunctor Γ(chartScheme U, ⊤)).obj (chartSections U K)).obj
          (chartSections U L))) :=
    ((pseudoCoherent_iff_boundedAbove_finite_homology.{u, u} _ 0 PUnit.{u + 1}).2.1.1
      ((pseudoCoherent_canonicalDerivedTensorProduct (chartSections U K) (chartSections U L)).2
        (isPseudoCoherent_chartSections hX U hK) (isPseudoCoherent_chartSections hX U hL))).2 i
  have hfin' := Module.Finite.equiv ((DerivedCategory.homologyFunctor _ i).mapIso
    (chartSectionsTensorIso U hKq hLq)).toLinearEquiv.symm
  have := Module.Finite.equiv (chartSectionsHomologyEquiv U (tensorObj K L) hq i)
  exact this

/-- **Lemma 3.8** (`lem:pointwise_tensor`).  Let `X` be a locally Noetherian algebraic space, and
let `K` and `L` be objects of $D^-_{\operatorname{coh}}(X)$.  Then $K \otimes^{\mathbf L} L$ is in
$D^-_{\operatorname{coh}}(X)$, its support is the intersection of the supports of `K` and `L`, and
at every point of the intersection its pointwise supremum is the sum of those of `K` and `L`.

Source statement: Let $X$ be a Noetherian algebraic space.  Choose
$K,L\in D^-_{\operatorname{coh}}(X)$.  Then
$K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L \in D^-_{\operatorname{coh}}(X)$, and
$\operatorname{Supp}(K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L)
=\operatorname{Supp}(K)\cap\operatorname{Supp}(L)$.  Moreover, for every point $x$ in this
intersection, $\operatorname{sup}_x(K\otimes^{\mathbf{L}}_{\mathcal{O}_X}L)
=\operatorname{sup}_x(K)+\operatorname{sup}_x(L)$.

A Noetherian algebraic space is locally Noetherian, so the statement implies the printed one. -/
@[paper Lan26k "lem:pointwise_tensor"]
theorem supp_tensorObj_and_supAt_tensorObj :
    DminusCoh X (tensorObj K L) ∧ supp X (tensorObj K L) = supp X K ∩ supp X L ∧
      ∀ x ∈ supp X K ∩ supp X L, supAt (tensorObj K L) x = supAt K x + supAt L x := by
  have hKq : Dqc X K := fun i ↦ (hK.2 i).1
  have hLq : Dqc X L := fun i ↦ (hL.2 i).1
  have hq := qcohDerived_smallEtaleDerivedTensor X K L hKq hLq
  have key (x : Pts X) : (x ∈ supp X (tensorObj K L) ↔ x ∈ supp X K ∧ x ∈ supp X L) ∧
      (x ∈ supp X K → x ∈ supp X L → supAt (tensorObj K L) x = supAt K x + supAt L x) := by
    obtain ⟨U, hU, z, rfl⟩ := exists_chartImage_eq x
    let p := (chartScheme U).isoSpec.hom z
    have hsup {E : D B S hS X} (hE : Dqc X E) : supAt E (chartImage U z) =
        ((derivedLocalization p.asIdeal).obj (chartSections U E)).sup :=
      congrArg sSup (cohomologyDegrees_chartImage U hE z)
    have hminus {E : D B S hS X} (hE : DminusCoh X E) :
        DerivedCategory.TStructure.t.minus (chartSections U E) := by
      obtain ⟨n, hn⟩ := hE.1
      exact minus_chartSections U (fun j ↦ (hE.2 j).1) ⟨n, (DerivedCategory.isLE_iff E n).2 hn⟩
    let e := (totalDerivedExtensionScalars.{u, u, u} (algebraMap Γ(chartScheme U, ⊤)
      (Localization.AtPrime p.asIdeal))).functor.mapIso (chartSectionsTensorIso U hKq hLq)
    obtain ⟨h₀, hs⟩ := derivedLocalization_tensor p (hminus hK) (hminus hL)
      (fgHomology_chartSections U K hKq hK.2) (fgHomology_chartSections U L hLq hL.2)
    refine ⟨?_, fun h₁ h₂ ↦ ?_⟩
    · exact (chartImage_mem_supp_iff U hq z).trans ((not_congr (e.isZero_iff.trans h₀)).trans
        (not_or.trans (and_congr (chartImage_mem_supp_iff U hKq z)
          (chartImage_mem_supp_iff U hLq z)).symm))
    · exact (hsup hq).trans (((DerivedCategory.sup_eq_of_iso e).trans
        (hs ((chartImage_mem_supp_iff U hKq z).1 h₁)
          ((chartImage_mem_supp_iff U hLq z).1 h₂))).trans
            (congrArg₂ (· + ·) (hsup hKq) (hsup hLq)).symm)
  exact ⟨dminusCoh_tensorObj hX hK hL, Set.ext fun x ↦ (key x).1, fun x hx ↦ (key x).2 hx.1 hx.2⟩

end Main

end DCAG.AlgebraicSpace
