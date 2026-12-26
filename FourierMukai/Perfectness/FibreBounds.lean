/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Conservative.NonVacuity
public import FourierMukai.RelativelyQuasiPerfect.Bounded
public import StacksFrontier.AlgebraicGeometry.DerivedTildePerfect
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.SingleDegreeFreeFieldPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedPerfectPseudoCoherentTransport

/-!
# Stacks 068W on a quasi-compact algebraic space: pointwise bounds on the derived fibres

Guisado Villalgordo–Lank (GL26), §3, the step of **Proposition 3.12** (`prop:perfectness`),
(4) ⇒ (1), that AxiomMath's Stacks 068V on spaces does not give: there the derived fibres `Ly^*E`
of a pseudo-coherent `E` at the field-valued points `y` are assumed to vanish outside one window
`[a, b]` (`Space.isPerfect_of_isPseudoCoherent_of_forall_fieldValuedPoint_isZero_homology`);
In (4) each `Ly^*E` is bounded, with bounds that may depend on `y`.

## Main results

* **Theorem** (`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint`).  Let `Y` be
  a quasi-compact algebraic space and `E ∈ D(𝒪_Y)` pseudo-coherent and bounded below.  If for
  every field-valued point `y` there is `c` with `Hⁱ(Ly^*E) = 0` for `i < c`, then `E` is
  perfect.
* `perf_of_fibreBounded`, `perf_iff_fibreBounded`, `perf_of_tensorPointBounded`: Proposition 3.12,
  (4) ⇒ (1), (1) ↔ (4) and (3) ⇒ (1).
* `homBounded_of_fibreBounded`: **Lemma 3.4** (`lem:45`).

## Implementation notes

The proof follows AxiomMath's proof of 068V on spaces, with the ring-level Stacks 068W
(`StacksDraft.Perfect.isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria`)
in place of the ring-level 068V: on a surjective étale chart `φ : h_{Spec A} ⟶ Y`,
`φ^*E ≅ ε^*(P~)` for a bounded above complex `P` of finite free `A`-modules; the derived fibre of
`P` at a prime `𝔮` of `A` is a derived fibre of `E` at a field-valued point, so it vanishes in
low degrees; `P` is bounded below since `E` is and `ε^*((-)~)` reflects vanishing of cohomology;
so `P` is perfect by 068W, and then perfect on the chart (Stacks 08HG) and on `Y` (perfectness
is étale local).

The boundedness of `E` from below is needed: it is part of GL26's hypothesis `E ∈ D^b_qc(X)`.

Everything used is an AxiomMath theorem.

## References

* GL26 §3, Proposition 3.12; Stacks Project, Tags 068V, 068W, 08HG.

## Tags

perfect complex, pseudo-coherent, derived fibre, field-valued point, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace FourierMukai.Perfectness

section FieldValuedPoints

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open scoped Stacks.StandardDerivedModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

section Chart

variable {A : Type u} [CommRing A] (hA : B.Contains (Spec (CommRingCat.of A)))
  (g : B.obj hA ⟶ B.obj hS)
  (φ : (schemeSpace (specFppfOver B S hS hA g) : AlgebraicSpaces B S hS) ⟶ Y)
  (hφ : IsEtale B S hS φ.hom) (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
  (P : CochainComplex (ModuleCat.{u} A) ℤ)

/-- **The derived fibre of the chart model at a prime is a derived fibre of `E`.**  Let
`φ : h_{Spec A} ⟶ Y` be étale with `φ^*E ≅ ε^*(P~)` for a bounded above complex `P` of finite free
`A`-modules.  For a prime `𝔮` of `A` there is a field-valued point `y : Spec κ(𝔮) ⟶ Y`, the image
under `φ` of the point `𝔮`, such that `H^i(κ(𝔮) ⊗_A P) = 0` whenever `H^i(Ly^*E) = 0`. -/
private theorem exists_fieldValuedPoint_isZero_homology_extendScalars
    (hP : StacksDraft.PseudoCoherence.IsBoundedAboveFiniteFree P)
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (p : PrimeSpectrum A) :
    ∃ y : FieldValuedPoint B S hS Y.1, ∀ i : ℤ,
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS y.toSpace).obj E)) →
      IsZero (((CochainComplex.extendScalars (algebraMap A p.asIdeal.ResidueField)).obj
        P).homology i) := by
  let κ := p.asIdeal.ResidueField
  have hκ : B.Contains (Spec (CommRingCat.of κ)) :=
    BigFppfSite.contains_spec_residueField_atPrime B hA p.asIdeal
  let gκ : B.obj hκ ⟶ B.obj hS :=
    (ObjectProperty.homMk (Spec.map (CommRingCat.ofHom (algebraMap A κ))) :
      B.obj hκ ⟶ B.obj hA) ≫ g
  let j := specFppfOverMap B S hS hA g hκ gκ rfl
  obtain ⟨e₆⟩ := nonempty_smallEtaleDerivedModulePullback_chartModel_iso B S hS hA g hκ gκ rfl
    P hP
  obtain ⟨e₅⟩ := nonempty_etaleModulePullback_mapDerivedCategory_iso φ hφ E
  let r : FieldValuedPoint B S hS (yoneda.obj (specFppfOver B S hS hA g)) :=
    ⟨κ, hκ, gκ.hom, j⟩
  have hr : FieldValuedPoint.toSpace (Y := schemeSpace (specFppfOver B S hS hA g)) r =
      schemeSpaceMap j :=
    ObjectProperty.hom_ext _ (yonedaEquiv.symm_apply_eq.2 (yonedaEquiv_yoneda_map j).symm)
  have ht : (r.map B S hS _ φ.hom).toSpace = schemeSpaceMap j ≫ φ := by
    rw [FieldValuedPoint.toSpace_map (Y := Y) φ r, hr]
  let e := ((smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS (schemeSpaceMap j) φ).app E).symm ≪≫
    (smallEtaleDerivedModulePullback B S hS (schemeSpaceMap j)).mapIso (e₅.symm ≪≫ eP) ≪≫ e₆
  refine ⟨r.map B S hS _ φ.hom, fun i hi ↦ ?_⟩
  rw [ht] at hi
  exact isZero_homology_of_isZero_homology_chartModel hκ gκ _ i
    (hi.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm))

/-- **The derived fibres of the chart model vanish in low degrees, prime by prime.**  Let
`φ : h_{Spec A} ⟶ Y` be étale with `φ^*E ≅ ε^*(P~)` for a bounded above complex `P` of finite
free `A`-modules.  If every derived fibre `Ly^*E` at a field-valued point vanishes below some
degree, then so does every `κ(𝔮) ⊗_A P`.  (AxiomMath's
`isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint`, degree by degree, with the
hypothesis read at the one field-valued point its proof uses.) -/
theorem exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint
    (hP : StacksDraft.PseudoCoherence.IsBoundedAboveFiniteFree P)
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E)))
    (p : PrimeSpectrum A) :
    ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero (((CochainComplex.extendScalars (algebraMap A p.asIdeal.ResidueField)).obj
        P).homology i) := by
  obtain ⟨y, hy⟩ :=
    exists_fieldValuedPoint_isZero_homology_extendScalars hA g φ hφ E P hP eP p
  obtain ⟨c, hc⟩ := h y
  exact ⟨c, fun i hi ↦ hy i (hc i hi)⟩

/-- **The chart model is bounded below when `E` is.**  If `φ^*E ≅ ε^*(P~)` and `E ∈ D^{≥ a}`,
then `P ∈ D^{≥ a}(A)`: `φ^*` is exact and `ε^*((-)~)` reflects vanishing of cohomology. -/
theorem isGE_Q_of_isGE_of_etaleModulePullback_iso
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (a : ℤ) (hE : E.IsGE a) : (DerivedCategory.Q.obj P).IsGE a := by
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  refine (DerivedCategory.isGE_iff _ a).2 fun i hi ↦ ?_
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctorFactors _ i).app P)
  refine isZero_homology_of_isZero_homology_chartModel hA g P i ?_
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso eP.symm)
  refine IsZero.of_iso ?_ ((StacksDraft.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (etaleModulePullback.{u, u} B S hS φ hφ) i).app E)
  exact (etaleModulePullback.{u, u} B S hS φ hφ).map_isZero
    ((DerivedCategory.isGE_iff E a).1 hE i hi)

/-- **The chart model is perfect** (Stacks 068W): let `φ^*E ≅ ε^*(P~)` for a bounded above complex
`P` of finite free `A`-modules with `P ∈ D^{≥ a}(A)`.  If every derived fibre `Ly^*E` at a
field-valued point vanishes below some degree, then `P` is perfect in `D(A)`. -/
private theorem isPerfect_Q_of_forall_fieldValuedPoint
    (hP : StacksDraft.PseudoCoherence.IsBoundedAboveFiniteFree P)
    (eP : letI := etaleModulePullback_additive.{u, u} B S hS φ hφ
      letI := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
      letI := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
      (etaleModulePullback.{u, u} B S hS φ hφ).mapDerivedCategory.obj E ≅
        (representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
          ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
            (Iso.refl ((BigFppfOver.toScheme B S hS).obj
              (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)))
    (a : ℤ) (hge : (DerivedCategory.Q.obj P).IsGE a)
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E))) :
    StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj P) := by
  have hK : StacksDraft.PseudoCoherence.IsPseudoCoherent (DerivedCategory.Q.obj P) :=
    ⟨P, hP, ⟨Iso.refl _⟩⟩
  have hvan : ∀ q : PrimeSpectrum A, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} q.asIdeal.ResidueField) i).obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap A q.asIdeal.ResidueField)).functor.obj (DerivedCategory.Q.obj P))) := by
    intro q
    obtain ⟨c, hc⟩ :=
      exists_isZero_homology_extendScalars_residueField_of_forall_fieldValuedPoint hA g φ hφ E P
        hP eP h q
    exact ⟨c, fun i hi ↦
      (StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology.{u, u} q.asIdeal _ hK
        i).1 ⟨P, hP, ⟨Iso.refl _⟩, hc i hi⟩⟩
  open StacksDraft.Perfect in
  have h068W := isPerfect_iff_isPerfect_at_primes_of_isBoundedBelow_and_stalkwise_criteria.{u, u}
    (DerivedCategory.Q.obj P) hK
  exact (h068W.2.2.2.2 ⟨a, hge⟩).2 (h068W.2.2.1.2 hvan)

/-- **`ε^*((-)~)` preserves perfect complexes** (Stacks 08HG): if `P` is perfect in `D(A)`, then
`ε^*(P~)` is perfect on `h_{Spec A}` (AxiomMath's `isPerfect_tildeComplex_iff`, Stacks 08EB, and
`isPerfect_representedDerivedAssociatedModule`). -/
private theorem isPerfect_chartModel_of_isPerfect_Q
    (hperf : StacksDraft.Perfect.IsPerfect (DerivedCategory.Q.obj P)) :
    (smallEtaleRingedSite B S hS (yoneda.obj (specFppfOver B S hS hA g))
      (isAlgebraicSpace_yoneda B S hS _)).IsPerfect
      ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).obj
        ((tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.restrictFunctor
          (Iso.refl ((BigFppfOver.toScheme B S hS).obj
            (specFppfOver B S hS hA g))).hom).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P))) := by
  have h := (isPerfect_tildeComplex_iff (R := CommRingCat.of A) P).2 hperf
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g) _ h)
    ((representedDerivedAssociatedModule B S hS (specFppfOver B S hS hA g)).mapIso
      (chartModelTildeIso B S hS hA g P).symm)

end Chart

/-- **Stacks 068W on a quasi-compact algebraic space, pointwise form.**  A pseudo-coherent,
bounded below `E ∈ D(𝒪_Y)` on a quasi-compact algebraic space `Y`, whose derived fibre `Ly^*E` at
each field-valued point `y` vanishes below a degree depending on `y`, is perfect. -/
theorem isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint
    (Y : AlgebraicSpaces B S hS) (hqc : IsQuasiCompactSpace B S hS Y.1)
    (E : DerivedCategory (Space.Modules.{u, u} B S hS Y.1 Y.2))
    (hE : (smallEtaleRingedSite B S hS Y.1 Y.2).IsPseudoCoherent E) (a : ℤ) (hEa : E.IsGE a)
    (h : ∀ p : FieldValuedPoint B S hS Y.1, ∃ c : ℤ, ∀ i : ℤ, i < c →
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((smallEtaleDerivedModulePullback B S hS p.toSpace).obj E))) :
    (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect E := by
  obtain ⟨A, _, hA, g, φ, hφ, hφs⟩ := exists_specFppfOver_surjective_etale_chart B S hS Y hqc
  let := etaleModulePullback_additive.{u, u} B S hS φ hφ
  let := preservesFiniteLimits_etaleModulePullback B S hS φ hφ
  let := preservesFiniteColimits_etaleModulePullback B S hS φ hφ
  obtain ⟨P, hP, ⟨eP⟩⟩ := exists_isBoundedAboveFiniteFree_etaleModulePullback_iso B S hS hA g φ hφ
    E hE
  have hperf := isPerfect_Q_of_forall_fieldValuedPoint hA g φ hφ E P hP eP a
    (isGE_Q_of_isGE_of_etaleModulePullback_iso hA g φ hφ E P eP a hEa) h
  exact isPerfect_of_isPerfect_etaleModulePullback B S hS (ι := PUnit.{1}) (fun _ ↦ φ)
    (fun _ ↦ hφ) (fun x ↦ ⟨⟨⟩, hφs x⟩) E fun _ ↦ RingedSite.IsPerfect.of_iso _
      (isPerfect_chartModel_of_isPerfect_Q hA g P hperf) eP.symm

end FieldValuedPoints

open FourierMukai.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {E : D B S hS X}

/-! ### Proposition 3.12, (4) ⇒ (1), and Lemma 3.4 as stated -/

/-- **Proposition 3.12** (`prop:perfectness`), (4) ⇒ (1) (`prop:perfectness4` ⇒
`prop:perfectness1`), as stated: on a quasi-compact `X`, a pseudo-coherent `E ∈ D^b_qc(X)` with
`Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point is perfect.  The bounds may
depend on `i`; the proof is Stacks 068W on `X`
(`isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint`,
`FourierMukai/Perfectness/FibreBounds.lean`).  This is also the "Moreover" clause of Proposition
3.12, for `X` quasi-compact only.

Source statement: Moreover, $\eqref{prop:perfectness4} \implies \eqref{prop:perfectness1}$ holds for
every quasi-compact algebraic space $X$ and every pseudocoherent $E\in D^b_{\operatorname{qc}}(X)$.
-/
@[paper GL26 "prop:perfectness" "(moreover)"]
theorem perf_of_fibreBounded (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E)
    (h : FibreBounded X E) : AlgebraicSpace.Perf X E := by
  obtain ⟨⟨a, -, ha, -⟩, -⟩ := (dbqc_iff E).1 hE
  refine isPerfect_of_isPseudoCoherent_of_isGE_of_forall_fieldValuedPoint X hXqc E hpc a ha
    fun p ↦ ?_
  obtain ⟨⟨c, -, hc, -⟩, -⟩ := (dbqc_iff _).1 (h p)
  exact ⟨c, fun i hi ↦ DerivedCategory.isZero_of_isGE _ c i hi (hX := hc)⟩

/-- **Proposition 3.12, (1) ↔ (4)** (`prop:perfectness1` ↔ `prop:perfectness4`), as stated: for `X`
quasi-compact and quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent, `E` is perfect iff
`Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point. -/
theorem perf_iff_fibreBounded
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E) : AlgebraicSpace.Perf X E ↔
      FibreBounded X E :=
  ⟨fun hP ↦ fibreBounded_of_tensorPointBounded hXqs ((dbqc_iff E).1 hE).2
      (tensorPointBounded_of_hasFiniteFlatDimension hXqs
          (FourierMukai.Perfectness.hasFiniteFlatDimension_of_perf hXqc hP)),
    perf_of_fibreBounded hXqc hE hpc⟩

/-- **Proposition 3.12, (3) ⇒ (1)** (`prop:perfectness3` ⇒ `prop:perfectness1`), as stated: for `X`
quasi-compact and quasi-separated and `E ∈ D^b_qc(X)` pseudo-coherent with
`E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative `i` of every point, `E` is perfect ((3)
⇒ (4) by Lemma 3.3, then (4) ⇒ (1)).  This is the step GL26 Lemma 5.7 uses. -/
theorem perf_of_tensorPointBounded
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hE : Dbqc X E) (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : TensorPointBounded X E) :
    AlgebraicSpace.Perf X E :=
  perf_of_fibreBounded hXqc hE hpc
    (fibreBounded_of_tensorPointBounded hXqs ((dbqc_iff E).1 hE).2 h)

/-- **Lemma 3.4** (`lem:45`), on a quasi-compact `X`, a pseudo-coherent `E ∈ D^b_qc(X)` with
`Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point satisfies
`R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`.  The proof is GL26's: `E` is perfect
(Proposition 3.12, `prop:perfectness`, (4) ⇒ (1), by Stacks 068W), then (1) ⇒ (8).

The statement does not need `X` to be quasi-separated, which the source assumes.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Choose $E\in
D^b_{\operatorname{qc}}(X)$ pseudocoherent. If $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all $i\colon \operatorname{Spec}(k) \to X$ that
represents any $p\in |X|$, then $\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E,A)\in
D^b_{\operatorname{qc}}(X)$ for all $A\in D^b_{\operatorname{qc}}(X)$. -/
@[paper GL26 "lem:45"]
theorem homBounded_of_fibreBounded (hXqc : IsQuasiCompactSpace B S hS X.1) (hE : Dbqc
    X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) (h : FibreBounded X E) : HomBounded X E :=
  FourierMukai.Perfectness.homBounded_of_perf hXqc (perf_of_fibreBounded hXqc hE hpc h)

end FourierMukai.Perfectness
