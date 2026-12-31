/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GeometricallyRegular/FormalSmoothness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Preliminaries.MoreOnAlgebra.Topological
import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
import Preliminaries.MoreOnAlgebra.GeometricallyRegular.AdicLifting
import Preliminaries.MoreOnAlgebra.LocalRings.AdicFormalSmoothness
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Formally smooth local homomorphisms are flat

## Main results

* `flat_of_isFormallySmooth_maximalIdeal_adic`: a local homomorphism of Noetherian local rings which
  is formally smooth for the topology of the maximal ideal is flat

## References

* [Stacks Project, Tag 07NP](https://stacks.math.columbia.edu/tag/07NP)
-/

public section

open IsLocalRing

universe v w

/-- Let `A → C` be flat, with `C` a Noetherian complete local ring which maps onto `B` over `A`.  If
`A → B` is formally smooth for the topology of the maximal ideal, then it is flat. -/
private theorem flat_of_surjective_of_formallySmoothNAdic {A : Type*} {B : Type*} {C : Type v}
    [CommRing A] [CommRing B] [IsLocalRing B] [CommRing C] [IsNoetherianRing C] [IsLocalRing C]
    [IsAdicComplete (maximalIdeal C) C] {f : A →+* B} {a : A →+* C} {p : C →+* B} (ha : a.Flat)
    (hp : Function.Surjective p) (hpa : p.comp a = f)
    (hf : RingHom.FormallySmoothNAdic.{v} f (maximalIdeal B)) : f.Flat := by
  let e : C ⧸ RingHom.ker p ≃+* B := RingHom.quotientKerEquivOfSurjective hp
  have : IsLocalRing (C ⧸ RingHom.ker p) := e.symm.isLocalRing
  have : IsLocalHom e.symm.toRingHom := isLocalHom_toRingHom e.symm
  obtain ⟨s, -, hsf, hs⟩ := hf.exists_isLocalHom_lift a e.symm.toRingHom (by
    rw [← hpa, ← RingHom.comp_assoc]
    exact congrArg (·.comp a) (RingHom.quotientKerEquivOfSurjective_symm_comp hp))
  let : Algebra A B := f.toAlgebra
  let : Algebra A C := a.toAlgebra
  have : Module.Flat A C := ha
  let s' : B →ₐ[A] C := { s with commutes' := RingHom.congr_fun hsf }
  let p' : C →ₐ[A] B := { p with commutes' := RingHom.congr_fun hpa }
  exact Module.Flat.of_retract s'.toLinearMap p'.toLinearMap (LinearMap.ext fun b ↦
    (congrArg e (RingHom.congr_fun hs b)).trans (e.apply_symm_apply b))

/-- A local homomorphism of Noetherian complete local rings which is formally smooth for the
topology of the maximal ideal is flat. -/
private theorem flat_of_formallySmoothNAdic_of_isAdicComplete {A : Type v} {B : Type w}
    [CommRing A] [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [IsAdicComplete (maximalIdeal A) A] [IsAdicComplete (maximalIdeal B) B]
    (f : A →+* B) [IsLocalHom f]
    (hf : RingHom.FormallySmoothNAdic.{max v w} f (maximalIdeal B)) : f.Flat := by
  obtain ⟨R, S, _, _, _, _, _, _, g, qA, qB, hqA, hqB, hg, hqAloc, hqBloc,
    hcomm, _, hflat⟩ := exists_powerSeries_presentation_of_isLocalHom f
  let : Algebra R S := g.toAlgebra
  have : Module.Flat R S := hflat.1
  let I := RingHom.ker qA
  let J := I.map g
  have hJ : J ≤ RingHom.ker qB := Ideal.map_le_iff_le_comap.mpr fun r hr ↦
    (RingHom.congr_fun hcomm r).symm.trans ((congrArg f hr).trans (map_zero f))
  let p : S ⧸ J →+* B := Ideal.Quotient.lift J qB hJ
  have : Nontrivial (S ⧸ J) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top qB) hJ)
  have : IsLocalRing (S ⧸ J) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal (S ⧸ J)) (S ⧸ J) :=
    isAdicComplete_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective
  let : Algebra (R ⧸ I) (S ⧸ J) :=
    inferInstanceAs (Algebra (R ⧸ I) (S ⧸ I.map (algebraMap R S)))
  let e : R ⧸ I ≃+* A := RingHom.quotientKerEquivOfSurjective hqA
  refine flat_of_surjective_of_formallySmoothNAdic
    (a := (algebraMap (R ⧸ I) (S ⧸ J)).comp e.symm.toRingHom)
    (.comp (.of_bijective (f := e.symm.toRingHom) e.symm.bijective)
      (RingHom.flat_algebraMap_iff.mpr (flat_quotient_map I)))
    (Ideal.Quotient.lift_surjective_of_surjective J hJ hqB) (RingHom.ext fun x ↦ ?_) hf
  obtain ⟨r, rfl⟩ := hqA x
  have he : e.symm (qA r) = Ideal.Quotient.mk I r := e.symm_apply_apply (Ideal.Quotient.mk I r)
  change p (algebraMap (R ⧸ I) (S ⧸ J) (e.symm (qA r))) = f (qA r)
  rw [he]
  exact (RingHom.congr_fun hcomm r).symm

/-- The completions of a Noetherian ring are Noetherian. -/
private theorem isNoetherianRing_adicCompletion {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) :=
  (isNoetherianRing_and_isAdicComplete_adicCompletion R I inferInstance I.fg_of_isNoetherianRing).1

/-- A local homomorphism of Noetherian local rings which is formally smooth for the topology of the
maximal ideal is flat. -/
@[stacks 07NP, sga "1 III 1.7" "only if, flatness"]
theorem flat_of_isFormallySmooth_maximalIdeal_adic {A : Type v} {B : Type w} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f]
    (hf : RingHom.FormallySmoothNAdic.{max v w} f (maximalIdeal B)) :
    letI : Algebra A B := f.toAlgebra
    Module.Flat A B := by
  let A' := AdicCompletion (maximalIdeal A) A
  let B' := AdicCompletion (maximalIdeal B) B
  have hA := InfinitesimalLifting.bijectiveModPow_adicCompletion (maximalIdeal A)
    (maximalIdeal A).fg_of_isNoetherianRing
  have hB := InfinitesimalLifting.bijectiveModPow_adicCompletion (maximalIdeal B)
    (maximalIdeal B).fg_of_isNoetherianRing
  rw [← AdicCompletion.maximalIdeal_eq_map] at hA hB
  have : IsNoetherianRing A' := isNoetherianRing_adicCompletion (maximalIdeal A)
  have : IsNoetherianRing B' := isNoetherianRing_adicCompletion (maximalIdeal B)
  have hfB : maximalIdeal A ≤ (maximalIdeal B').comap ((algebraMap B B').comp f) := fun x hx ↦
    map_nonunit ((algebraMap B B').comp f) x hx
  obtain ⟨q, hq⟩ := AdicCompletion.exists_comp_algebraMap_eq (maximalIdeal A) (maximalIdeal B')
    ((algebraMap B B').comp f) hfB
  have hmap : (maximalIdeal A').map q ≤ maximalIdeal B' := by
    rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_map, hq]
    exact Ideal.map_le_iff_le_comap.mpr hfB
  have : IsLocalHom q := ((local_hom_TFAE q).out 1 3).mpr hmap
  have hflat : q.Flat := flat_of_formallySmoothNAdic_of_isAdicComplete q
    (hA.formallySmoothNAdic_of_comp hmap (hq ▸ hB.formallySmoothNAdic hf))
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat B B' :=
    AdicCompletion.faithfullyFlat_of_le_ringJacobson _
      (IsLocalRing.ringJacobson_eq_maximalIdeal B).ge
  let : Algebra A B' := ((algebraMap B B').comp f).toAlgebra
  have : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' rfl
  have hflat' : ((algebraMap B B').comp f).Flat := by
    rw [← hq]
    exact .comp (RingHom.flat_algebraMap_iff.mpr inferInstance) hflat
  have : Module.Flat A B' := hflat'
  exact DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat B'
