/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.DerivedFibreSupport
import FourierMukai.AlgebraicSpace.Points.PointwiseSup
import FourierMukai.ForStacks.Homology.Tor.DerivedTensorSup
import FourierMukai.Invariance.PseudoCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedAffineDerivedTensor
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.DerivedTensorProduct
import StacksFrontier.Homology.Tor.DerivedObjectProduct

/-!
# The pointwise supremum of a derived tensor product

Let $X$ be a Noetherian algebraic space and let $K$, $L$ be objects of
$D^-_{\operatorname{coh}}(X)$.  The support of $K \otimes^{\mathbf L} L$ is the intersection of the
supports of $K$ and $L$, and on it the pointwise suprema add.

## Main results

* `FourierMukai.AlgebraicSpace.isZero_homology_localization_iff`: the localization at a prime
  $\mathfrak p$ of an object `M` of $D(R)$ has nonzero cohomology in the degrees `i` with
  $\mathfrak p \in \operatorname{Supp} H^i(M)$.
* `FourierMukai.AlgebraicSpace.derivedLocalization_tensor`: localization commutes with the derived
  tensor product.
* `FourierMukai.AlgebraicSpace.chartSectionsTensorIso`: the derived sections over an affine étale
  chart commute with the derived tensor product on $D_{\operatorname{qc}}$.
* `FourierMukai.AlgebraicSpace.supp_tensorObj_and_supAt_tensorObj`: Lemma 3.8.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 3.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 068I, 06Z0, 08IK, 09J9.

## Tags

algebraic space, support, derived tensor product
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped TensorProduct

universe u

namespace FourierMukai.AlgebraicSpace

open CochainComplex.DerivedExtensionScalars CochainComplex.DerivedTensor
  FourierMukai.AlgebraicSpace.DerivedNakayama

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
  CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Localization at a prime -/

section Localization

variable {R : Type u} [CommRing R] (p : PrimeSpectrum R)

/-- The localization $M_{\mathfrak p} = M \otimes^{\mathbf L}_R R_{\mathfrak p}$ of an object of
$D(R)$. -/
abbrev derivedLocalization (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (ModuleCat.{u} (Localization.AtPrime p.asIdeal)) :=
  (totalDerivedExtensionScalars.{u, u, u}
    (algebraMap R (Localization.AtPrime p.asIdeal))).functor.obj M

/-- The cohomology of $M_{\mathfrak p}$ in degree `i` is nonzero exactly when $\mathfrak p$ is in
the support of $H^i(M)$. -/
theorem isZero_homology_localization_iff (M : DerivedCategory (ModuleCat.{u} R)) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime p.asIdeal)) i).obj
      (derivedLocalization p M)) ↔ p ∉ Module.support R (H i M) := by
  rw [(homologyLocalizationIso p.asIdeal M i).isZero_iff, ModuleCat.isZero_iff_subsingleton,
    Module.notMem_support_iff]
  exact (LocalizedModule.equivTensorProduct p.asIdeal.primeCompl (H i M)).toEquiv.subsingleton_congr
    |>.symm

/-- The object $M_{\mathfrak p}$ is zero exactly when $\mathfrak p$ is in the support of no
$H^i(M)$. -/
theorem isZero_derivedLocalization_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    IsZero (derivedLocalization p M) ↔ ∀ i, p ∉ Module.support R (H i M) := by
  rw [isZero_iff_forall_isZero_homology]
  exact forall_congr' (isZero_homology_localization_iff p M)

/-- The localization of a bounded above object is bounded above. -/
theorem minus_derivedLocalization {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : DerivedCategory.TStructure.t.minus M) :
    DerivedCategory.TStructure.t.minus (derivedLocalization p M) := by
  obtain ⟨n, hn⟩ := hM
  have : M.IsLE n := hn
  refine ⟨n, (DerivedCategory.isLE_iff _ n).2 fun i hi ↦ ?_⟩
  rw [isZero_homology_localization_iff, Module.notMem_support_iff]
  have := ModuleCat.isZero_iff_subsingleton.1 (M.isZero_of_isLE n i hi)
  infer_instance

/-- The localization of an object with finite cohomology has finite cohomology. -/
theorem fgHomology_derivedLocalization {M : DerivedCategory (ModuleCat.{u} R)}
    (hM : FGHomology M) : FGHomology (derivedLocalization p M) := fun i ↦
  have := hM i
  Module.Finite.equiv (homologyLocalizationIso p.asIdeal M i).toLinearEquiv.symm

/-- **The supports of the cohomology of a derived tensor product at a prime.**  Let `M` and `N` be
bounded above objects of $D(R)$ with finite cohomology, and let $\mathfrak p$ be a prime of `R`.
Then $(M \otimes^{\mathbf L}_R N)_{\mathfrak p}$ is zero if and only if $M_{\mathfrak p}$ or
$N_{\mathfrak p}$ is, and otherwise its top degree is the sum of their top degrees
(`CochainComplex.DerivedTensor.sup_derivedTensor` over the local ring $R_{\mathfrak p}$, with
AxiomMath's base change isomorphism of Stacks 068I). -/
theorem derivedLocalization_tensor {M N : DObj R} (hM : DerivedCategory.TStructure.t.minus M)
    (hN : DerivedCategory.TStructure.t.minus N) (hM' : FGHomology M) (hN' : FGHomology N) :
    (IsZero (derivedLocalization p (((canonicalDerivedTensorProductFunctor R).obj M).obj N)) ↔
      IsZero (derivedLocalization p M) ∨ IsZero (derivedLocalization p N)) ∧
    (¬ IsZero (derivedLocalization p M) → ¬ IsZero (derivedLocalization p N) →
      (derivedLocalization p (((canonicalDerivedTensorProductFunctor R).obj M).obj N)).sup =
        (derivedLocalization p M).sup + (derivedLocalization p N).sup) := by
  let e := RingTheory.TorProducts.derivedTensorBaseChangeIso
    (algebraMap R (Localization.AtPrime p.asIdeal)) (totalDerivedExtensionScalars.{u, u, u} _) M N
  have h (h₁ : ¬ IsZero (derivedLocalization p M)) (h₂ : ¬ IsZero (derivedLocalization p N)) :=
    have := fgHomology_derivedLocalization p hM' (derivedLocalization p M).sup
    have := fgHomology_derivedLocalization p hN' (derivedLocalization p N).sup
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

open StacksDraft.PseudoCoherence

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- The point of `X` below a point `z` of the scheme of an étale chart `U`. -/
abbrev chartImage (z : chartScheme U) : Pts X :=
  pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.obj.hom
    ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm z)

/-- **The degrees of nonzero cohomology at a point, on an affine étale chart**: for `E` with
quasi-coherent cohomology and a point `z` of an affine étale chart `U` with prime $\mathfrak p$,
they are the degrees of nonzero cohomology of the localization at $\mathfrak p$ of the derived
sections of `E` over `U`. -/
theorem cohomologyDegrees_chartImage {E : D B S hS X} (hE : Dqc X E) (z : chartScheme U) :
    cohomologyDegrees E (chartImage U z) = {i | ¬ IsZero ((DerivedCategory.homologyFunctor _ i).obj
      (derivedLocalization ((chartScheme U).isoSpec.hom z) (chartSections U E)))} := by
  ext i
  refine (mem_supportOfSheaf_iff_mem_support_sections X U ‹_› _ (hE i) z).trans ?_
  refine Iff.trans ?_ (isZero_homology_localization_iff ((chartScheme U).isoSpec.hom z)
    (chartSections U E) i).not.symm
  exact (Set.ext_iff.1 (chartSectionsHomologyEquiv U E hE i).support_eq _).symm.trans not_not.symm

/-- A point below `z` is in the support of `E` exactly when the localization of the derived sections
of `E` is nonzero. -/
theorem chartImage_mem_supp_iff {E : D B S hS X} (hE : Dqc X E) (z : chartScheme U) :
    chartImage U z ∈ supp X E ↔
      ¬ IsZero (derivedLocalization ((chartScheme U).isoSpec.hom z) (chartSections U E)) := by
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
    (Stacks.subsingleton_of_isZero (E.isZero_of_isLE n i hi) (Opposite.op U))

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

/-! ### Lemma 3.8 -/

section Main

open StacksDraft.PseudoCoherence

variable {X : AlgebraicSpaces B S hS}
  (hX : HasEtaleLocalProperty B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T))
  {K L : D B S hS X} (hK : DminusCoh X K) (hL : DminusCoh X L)

include hX hK hL

/-- On a locally Noetherian algebraic space $D^-_{\operatorname{coh}}(X)$ is closed under the
derived tensor product.  On an affine étale chart this is the statement that the derived tensor
product of pseudo-coherent complexes of modules is pseudo-coherent (Stacks 0DJE), with Stacks 066E.
-/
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
    Stacks.SheafOfModules.presheafIsFiniteType_of_isFiniteTypeOnSite _
      ((isFiniteTypeOnSite_iff_forall_affine_moduleFinite B S hS X.1 X.2 _
        (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X.1 X.2 _ (hq i))).2 ?_)⟩
  · exact ⟨h.toIsQuasicoherentOnSite, h.toIsCoherentOnSite⟩
  intro (U : SmallEtale B S hS X.1) hU
  have : IsAffine (chartScheme U) := hU
  have := isNoetherianRing_chartScheme U hX
  have hpc {E : D B S hS X} (hE : DminusCoh X E) :
      StacksDraft.PseudoCoherence.IsPseudoCoherent (chartSections U E) := by
    have hEq : Dqc X E := fun j ↦ (hE.2 j).1
    obtain ⟨n, hn⟩ := hE.1
    obtain ⟨m, hm⟩ := minus_chartSections U hEq ⟨n, (DerivedCategory.isLE_iff E n).2 hn⟩
    exact (pseudoCoherent_iff_boundedAbove_finite_homology.{u, u} _ 0 PUnit.{u + 1}).2.1.2
      ⟨⟨m, (DerivedCategory.isLE_iff _ m).1 hm⟩, fgHomology_chartSections U E hEq hE.2⟩
  have hfin : Module.Finite Γ(chartScheme U, ⊤)
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(chartScheme U, ⊤)) i).obj
        (((canonicalDerivedTensorProductFunctor Γ(chartScheme U, ⊤)).obj (chartSections U K)).obj
          (chartSections U L))) :=
    ((pseudoCoherent_iff_boundedAbove_finite_homology.{u, u} _ 0 PUnit.{u + 1}).2.1.1
      ((pseudoCoherent_canonicalDerivedTensorProduct (chartSections U K) (chartSections U L)).2
        (hpc hK) (hpc hL))).2 i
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
    obtain ⟨U, hU, z, rfl⟩ := exists_chart_at X x
    let p := (chartScheme U).isoSpec.hom z
    have hsup {E : D B S hS X} (hE : Dqc X E) : supAt E (chartImage U z) =
        (derivedLocalization p (chartSections U E)).sup :=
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
    · rw [chartImage_mem_supp_iff U hq, chartImage_mem_supp_iff U hKq,
        chartImage_mem_supp_iff U hLq, ← not_or]
      exact not_congr (e.isZero_iff.trans h₀)
    · rw [hsup hq, hsup hKq, hsup hLq]
      exact (DerivedCategory.sup_eq_of_iso e).trans (hs ((chartImage_mem_supp_iff U hKq z).1 h₁)
        ((chartImage_mem_supp_iff U hLq z).1 h₂))
  exact ⟨dminusCoh_tensorObj hX hK hL, Set.ext fun x ↦ (key x).1, fun x hx ↦ (key x).2 hx.1 hx.2⟩

end Main

end FourierMukai.AlgebraicSpace
