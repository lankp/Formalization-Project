/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/CodimensionOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
public import Mathlib.RingTheory.Localization.AtPrime.Extension
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.GenericFibre
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.Varieties.Defs.Dimension.Components

/-!
# Fibres over points of codimension at most one

Let `f : X ⟶ Y` be locally of finite type, and let the local ring of `Y` at the image of a point `x`
be Noetherian of dimension at most one.

## Main results

* `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_zero_of_ringKrullDim_stalk_le_one`: if the
  fibres have dimension zero at the generic points of the irreducible components through `x`, the
  fibre has dimension zero at `x`.
* `AlgebraicGeometry.finite_residueField_of_quasiFiniteAt_specializes`: if `f` is quasi-finite at a
  generalization of `x`, the residue field extension at `x` is finite.

## References

* [Stacks Project, Tag 00PG](https://stacks.math.columbia.edu/tag/00PG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- Evaluation at `x` of the pullback of a section is the image under the map of residue fields of
its value at `f x`. -/
private lemma appLE_comp_evaluation (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (x : V) :
    f.appLE U V h ≫ X.evaluation V x x.2 =
      Y.evaluation U (f x) (h x.2) ≫ f.residueFieldMap x := by
  simp only [Scheme.evaluation, Scheme.Hom.appLE, Category.assoc,
    TopCat.Presheaf.germ_res_assoc, Scheme.residue_residueFieldMap]
  exact (f.germ_stalkMap_assoc U x (h x.2) (X.residue x)).symm

/-- Two ring homomorphisms from the residue field of a prime of `R` that agree on `R` are equal. -/
private lemma ringHom_ext_residueField {R K : Type*} [CommRing R] [Field K] (Q : Ideal R)
    [Q.IsPrime] {g₁ g₂ : Q.ResidueField →+* K}
    (h : ∀ r, g₁ (algebraMap R Q.ResidueField r) = g₂ (algebraMap R Q.ResidueField r)) :
    g₁ = g₂ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (R ⧸ Q)) (RingHom.ext fun a => ?_)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  simpa [Ideal.algebraMap_quotient_residueField_mk] using h a

/-- For affine opens `V` of `X` over `U` of `Y`, the extension of residue fields at a point `η` of
`V` is finite if that of the corresponding primes of `Γ(X, V)` and `Γ(Y, U)` is. -/
private lemma finite_residueField_of_finite_residueField_primeIdealOf (f : X ⟶ Y) {U : Y.Opens}
    {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U) {η : X}
    (hηV : η ∈ V) [Algebra Γ(Y, U) Γ(X, V)]
    (halg : algebraMap Γ(Y, U) Γ(X, V) = (f.appLE U V hVU).hom)
    [(hV.primeIdealOf ⟨η, hηV⟩).asIdeal.LiesOver (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal]
    [Algebra (Localization.AtPrime (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal)
      (Localization.AtPrime (hV.primeIdealOf ⟨η, hηV⟩).asIdeal)]
    [IsScalarTower Γ(Y, U) (Localization.AtPrime (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal)
      (Localization.AtPrime (hV.primeIdealOf ⟨η, hηV⟩).asIdeal)]
    [Module.Finite (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal.ResidueField
      (hV.primeIdealOf ⟨η, hηV⟩).asIdeal.ResidueField] :
    letI := (f.residueFieldMap η).hom.toAlgebra
    Module.Finite (Y.residueField (f η)) (X.residueField η) := by
  let _ := (f.residueFieldMap η).hom.toAlgebra
  set P : Ideal Γ(X, V) := (hV.primeIdealOf ⟨η, hηV⟩).asIdeal
  set Q : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal
  let algYrf : Algebra Γ(Y, U) (Y.residueField (f η)) :=
    (Y.evaluation U (f η) (hVU hηV)).hom.toAlgebra
  let algXrf : Algebra Γ(X, V) (X.residueField η) := (X.evaluation V η hηV).hom.toAlgebra
  let eY := hU.residueFieldAlgEquivIdealResidueField (hVU hηV) Q rfl
  let eX := hV.residueFieldAlgEquivIdealResidueField hηV P rfl
  refine Module.Finite.of_equiv_equiv eY.toRingEquiv.symm eX.toRingEquiv.symm
    (ringHom_ext_residueField Q fun s => ?_)
  have hY1 : eY.toRingEquiv.symm (algebraMap Γ(Y, U) Q.ResidueField s)
      = algebraMap Γ(Y, U) (Y.residueField (f η)) s := eY.symm.commutes s
  have hX1 : eX.toRingEquiv.symm
        (algebraMap Γ(X, V) P.ResidueField (algebraMap Γ(Y, U) Γ(X, V) s))
      = algebraMap Γ(X, V) (X.residueField η) (algebraMap Γ(Y, U) Γ(X, V) s) :=
    eX.symm.commutes _
  have hQP : algebraMap Q.ResidueField P.ResidueField
        (algebraMap Γ(Y, U) Q.ResidueField s)
      = algebraMap Γ(X, V) P.ResidueField (algebraMap Γ(Y, U) Γ(X, V) s) := by
    rw [← IsScalarTower.algebraMap_apply Γ(Y, U) Q.ResidueField P.ResidueField,
      ← IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) P.ResidueField]
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [hY1, hQP, hX1, halg]
  exact (DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (appLE_comp_evaluation f hVU ⟨η, hηV⟩)) s).symm

/-- In an affine open, the prime of a generalization of `η` is contained in the prime of `η`. -/
private lemma asIdeal_primeIdealOf_le_of_specializes {V : X.Opens} (hV : IsAffineOpen V) {ν η : X}
    (hνη : ν ⤳ η) (hνV : ν ∈ V) (hηV : η ∈ V) :
    (hV.primeIdealOf ⟨ν, hνV⟩).asIdeal ≤ (hV.primeIdealOf ⟨η, hηV⟩).asIdeal := by
  have h1 : (⟨ν, hνV⟩ : ↥V) ⤳ ⟨η, hηV⟩ := by
    rw [← Topology.IsInducing.subtypeVal.specializes_iff]; exact hνη
  have h2 : hV.primeIdealOf ⟨ν, hνV⟩ ⤳ hV.primeIdealOf ⟨η, hηV⟩ :=
    h1.map hV.isoSpec.hom.continuous
  exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr
    ((PrimeSpectrum.le_iff_specializes _ _).mpr h2)

/-- Let `S` be an `R`-algebra, `P₀ ≤ P` primes of `S` and `Q` the prime of `R` below `P`. If the
local ring of `R` at `Q` is Noetherian of dimension at most one and `S` is quasi-finite over `R` at
`P₀`, then the extension of residue fields at `P` is finite. -/
private lemma finite_residueField_of_quasiFiniteAt_le {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (Q : Ideal R) [Q.IsPrime] (P : Ideal S) [P.IsPrime] [P.LiesOver Q] {P₀ : Ideal S}
    [P₀.IsPrime] (hP₀P : P₀ ≤ P) [Algebra.QuasiFiniteAt R P₀]
    [Algebra (Localization.AtPrime Q) (Localization.AtPrime P)]
    [IsScalarTower R (Localization.AtPrime Q) (Localization.AtPrime P)]
    [IsNoetherianRing (Localization.AtPrime Q)] (hdim : ringKrullDim (Localization.AtPrime Q) ≤ 1) :
    Module.Finite Q.ResidueField P.ResidueField := by
  let A := Localization.AtPrime Q
  let B := Localization.AtPrime P
  have : IsLocalHom (algebraMap A B) := by infer_instance
  let q : Ideal B := Ideal.map (algebraMap S B) P₀
  have : q.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime P (S := B) hP₀P
  have hq : Ideal.under S q = P₀ := Ideal.under_map_of_isLocalizationAtPrime P (S := B) hP₀P
  have : IsScalarTower R S B := by infer_instance
  have : Algebra.QuasiFiniteAt R q :=
    Algebra.QuasiFiniteAt.of_surjectiveOnStalks P₀ (IsScalarTower.toAlgHom R S B)
      (RingHom.surjectiveOnStalks_of_isLocalization P.primeCompl B) _ hq.symm
  have : IsScalarTower R A B := by infer_instance
  have : IsScalarTower R A (Localization.AtPrime q) := by infer_instance
  have : Algebra.QuasiFiniteAt A q := Algebra.QuasiFinite.of_restrictScalars R A _
  exact IsLocalRing.finite_residueField_of_quasiFiniteAt q hdim

/-- Let `f : X ⟶ Y` be locally of finite type and quasi-finite at a generalization of `η`, and let
the local ring of `Y` at `f η` be Noetherian of dimension at most one. Then `κ(η)` is finite over
`κ(f η)`. -/
public theorem finite_residueField_of_quasiFiniteAt_specializes
    (f : X ⟶ Y) [LocallyOfFiniteType f] {ν η : X} (hνη : ν ⤳ η)
    (hY : IsNoetherianRing (Y.presheaf.stalk (f η)))
    (hYdim : ringKrullDim (Y.presheaf.stalk (f η)) ≤ 1)
    (hqf : quasiFiniteAt f ν) :
    letI := (f.residueFieldMap η).hom.toAlgebra
    Module.Finite (Y.residueField (f η)) (X.residueField η) := by
  let _ := (f.residueFieldMap η).hom.toAlgebra
  obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hfη, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f η)) isOpen_univ
  obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hηV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hfη (f ⁻¹ᵁ U).2
  have hνV : ν ∈ V := hνη.mem_open V.2 hηV
  let _ : Algebra Γ(Y, U) Γ(X, V) := (f.appLE U V hVU).hom.toAlgebra
  set P : Ideal Γ(X, V) := (hV.primeIdealOf ⟨η, hηV⟩).asIdeal
  set Q : Ideal Γ(Y, U) := (hU.primeIdealOf ⟨f η, hVU hηV⟩).asIdeal
  have : P.LiesOver Q := ⟨(congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE U hU V hV hVU hηV)).symm⟩
  let _ : Algebra (Localization.AtPrime Q) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver Q P
  have htfae := (quasiFiniteAt_tfae f ν).out 1 4
  have : Algebra.QuasiFiniteAt Γ(Y, U) (hV.primeIdealOf ⟨ν, hνV⟩).asIdeal :=
    htfae.mp hqf ⟨U, hU⟩ ⟨V, hV⟩ hνV hVU
  let _ : Algebra Γ(Y, U) (Y.presheaf.stalk (f η)) :=
    Y.presheaf.algebra_section_stalk (⟨f η, hVU hηV⟩ : U)
  have : IsLocalization.AtPrime (Y.presheaf.stalk (f η)) Q :=
    hU.isLocalization_stalk ⟨f η, hVU hηV⟩
  let e : Y.presheaf.stalk (f η) ≃ₐ[Γ(Y, U)] Localization.AtPrime Q :=
    IsLocalization.algEquiv Q.primeCompl _ _
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    isNoetherianRing_of_ringEquiv _ e.toRingEquiv
  have : Module.Finite Q.ResidueField P.ResidueField :=
    finite_residueField_of_quasiFiniteAt_le Q P
      (asIdeal_primeIdealOf_le_of_specializes hV hνη hνV hηV)
      ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans_le hYdim)
  exact finite_residueField_of_finite_residueField_primeIdealOf f hU hV hVU hηV rfl

/-- If `η` is closed in the fibre over `f η`, it is closed in the fibre over any point equal to `f
η`. -/
private lemma isClosed_singleton_fiberHomeo_symm (f : X ⟶ Y) {η : X} {y : Y} (hy : f η = y)
    (h : IsClosed ({f.asFiber η} : Set (f.fiber (f η)))) :
    IsClosed ({(f.fiberHomeo y).symm ⟨η, hy⟩} : Set (f.fiber y)) := by
  subst hy
  exact h

/-- Let the fibres of `f` have dimension zero at the generic points of the irreducible components
of `X` through `x`. Every generalization of `x` is a specialization of a point at which `f` is
quasi-finite. -/
private lemma exists_specializes_and_quasiFiniteAt (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hgen : ∀ η : X, closure {η} ∈ irreducibleComponents X → x ∈ closure {η} →
      topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) = 0) {z : X} (hz : x ∈ closure {z}) :
    ∃ w : X, w ⤳ z ∧ quasiFiniteAt f w := by
  let Z : irreducibleComponents X :=
    ⟨irreducibleComponent z, irreducibleComponent_mem_irreducibleComponents z⟩
  have hZ := genericPoints.isGenericPoint_ofComponent Z
  refine ⟨genericPoints.ofComponent Z, hZ.specializes mem_irreducibleComponent,
    (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f _).mpr
      (hgen _ (genericPoints.ofComponent Z).2 ?_)⟩
  rw [hZ.def]
  exact closure_minimal (Set.singleton_subset_iff.mpr mem_irreducibleComponent)
    isClosed_irreducibleComponent hz

/-- Let `f : X ⟶ Y` be locally of finite type and let the local ring of `Y` at `f x` be Noetherian
of dimension at most one. If every generalization of `x` is a specialization of a point at which `f`
is quasi-finite, the irreducible components through `x` of the fibre are points. -/
private lemma topologicalKrullDim_le_zero_of_mem_irreducibleComponents_fiber
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (hY : IsNoetherianRing (Y.presheaf.stalk (f x)))
    (hYdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ 1)
    (hspec : ∀ z : X, x ∈ closure {z} → ∃ w : X, w ⤳ z ∧ quasiFiniteAt f w)
    {C : Set (f.fiber (f x))} (hCcomp : C ∈ irreducibleComponents (f.fiber (f x)))
    (hzC : f.asFiber x ∈ C) : topologicalKrullDim C ≤ 0 := by
  set ξ : f.fiber (f x) := hCcomp.1.genericPoint
  have hξC : IsGenericPoint ξ C :=
    hCcomp.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hCcomp)
  set η : X := f.fiberι (f x) ξ
  have hηy : f η = f x := (f.range_fiberι (f x)).subset ⟨ξ, rfl⟩
  have hηx : η ⤳ x := by
    have h := (hξC.specializes hzC).map (f.fiberι (f x)).continuous
    rwa [Scheme.Hom.fiberι_asFiber] at h
  obtain ⟨v, hvη, hqfv⟩ := hspec η (specializes_iff_mem_closure.mp hηx)
  have hfin := finite_residueField_of_quasiFiniteAt_specializes f hvη
    (hηy ▸ hY) (hηy ▸ hYdim) hqfv
  have hclosed : IsClosed ({(f.fiberHomeo (f x)).symm ⟨η, hηy⟩} : Set (f.fiber (f x))) :=
    isClosed_singleton_fiberHomeo_symm f hηy
      ((isClosed_asFiber_iff_finite_residueField f η).mpr hfin)
  have hξeq : (f.fiberHomeo (f x)).symm ⟨η, hηy⟩ = ξ :=
    (f.fiberι (f x)).isEmbedding.injective (Scheme.Hom.fiberι_fiberHomeo_symm f (f x) _)
  rw [hξeq] at hclosed
  have hCsingle : C = {ξ} := by rw [← hξC.def, hclosed.closure_eq]
  have : Subsingleton (C : Type u) := by rw [hCsingle]; infer_instance
  exact topologicalKrullDim_zero_of_discreteTopology _

/-- Let `f : X ⟶ Y` be locally of finite type and let the local ring of `Y` at `f x` be Noetherian
of dimension at most one. If the fibres of `f` have dimension zero at the generic points of the
irreducible components of `X` through `x`, the fibre through `x` has dimension zero at `x`. -/
public theorem topologicalKrullDimAt_fiber_eq_zero_of_ringKrullDim_stalk_le_one
    (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (hY : IsNoetherianRing (Y.presheaf.stalk (f x)))
    (hYdim : ringKrullDim (Y.presheaf.stalk (f x)) ≤ 1)
    (hgen : ∀ η : X, closure {η} ∈ irreducibleComponents X → x ∈ closure {η} →
      topologicalKrullDimAt (f.fiber (f η)) (f.asFiber η) = 0) :
    topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) = 0 := by
  obtain ⟨w, hwx, hqfw⟩ := exists_specializes_and_quasiFiniteAt f hgen (subset_closure rfl)
  refine le_antisymm ?_ ?_
  · have hft : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
      change LocallyOfFiniteType (Limits.pullback.snd f (Y.fromSpecResidueField (f x)))
      infer_instance
    rw [topologicalKrullDimAt_eq_iSup_irreducibleComponents (Y.residueField (f x))
      (f.fiber (f x)) (f.fiberToSpecResidueField (f x)) (f.asFiber x)]
    exact iSup_le fun C => iSup_le fun hC =>
      topologicalKrullDim_le_zero_of_mem_irreducibleComponents_fiber f x hY hYdim
        (fun _ => exists_specializes_and_quasiFiniteAt f hgen) hC.1 hC.2
  · rw [← (quasiFiniteAt_iff_fiberDimensionAt_eq_zero f w).mp hqfw]
    exact fiberDimensionAt_le_of_specializes f hwx

end AlgebraicGeometry

end
