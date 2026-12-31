/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/LocusBaseChangeAtPrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Weakly
public import Preliminaries.CommutativeAlgebra.FinitePresentation.FiniteTypeDescent
public import Preliminaries.CommutativeAlgebra.LocalRing.ResidueField.FiberBaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Smooth.SmoothAt

/-!
# Smoothness at a prime and base change

Let `A` be of finite presentation over `R`, let `A' = R' ⊗_R A` and let `q'` be a prime of `A'` over
the prime `q` of `A`.

## Main results

* `Algebra.isSmoothAt_of_isSmoothAt_of_isPushout`: if `A` is smooth at `q`, then `A'` is smooth at
  `q'`.
* `Algebra.isSmoothAt_iff_isSmoothAt_fiber`: for `A` flat over `R`, smoothness at `q` is smoothness
  of the fibre.
* `Algebra.isSmoothAt_iff_isSmoothAt_of_isPushout_of_flat`: for `A` or `R'` flat over `R`, `A` is
  smooth at `q` if and only if `A'` is smooth at `q'`.

## References

* [Stacks Project, Tag 00TF](https://stacks.math.columbia.edu/tag/00TF), flat with a smooth fibre
  implies smooth at a prime.
* [Stacks Project, Tag 00TG](https://stacks.math.columbia.edu/tag/00TG), the smooth locus of a
  flat base change.
* [Stacks Project, Tag 02UQ](https://stacks.math.columbia.edu/tag/02UQ), smoothness at a prime
  under extension of the base field.
-/

@[expose] public section

open Algebra TensorProduct

namespace Algebra

/-- Finite presentation is inherited by the base change `A'` of `A` along `R → R'`. -/
private theorem finitePresentation_of_isPushout (R A R' A' : Type*) [CommRing R] [CommRing A]
    [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra A A'] [Algebra R' A']
    [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R A R' A'] [Algebra.FinitePresentation R A] :
    Algebra.FinitePresentation R' A' :=
  have : Algebra.IsPushout R R' A A' := Algebra.IsPushout.symm inferInstance
  .equiv (Algebra.IsPushout.equiv R R' A A')

/-- Let `A` be of finite presentation over `R`, let `A' = R' ⊗_R A` and let `q'` be a prime of `A'`
over `q`. If `A` is smooth over `R` at `q`, then `A'` is smooth over `R'` at `q'`. -/
theorem isSmoothAt_of_isSmoothAt_of_isPushout (R A R' A' : Type*) [CommRing R] [CommRing A]
    [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra A A'] [Algebra R' A']
    [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R A R' A'] [Algebra.FinitePresentation R A]
    (q : Ideal A) (q' : Ideal A') [q.IsPrime] [q'.IsPrime] [q'.LiesOver q]
    [Algebra.IsSmoothAt R q] : Algebra.IsSmoothAt R' q' := by
  obtain ⟨g, hgq, hg⟩ := Algebra.IsSmoothAt.exists_notMem_smooth R q
  have hgq' : algebraMap A A' g ∉ q' := fun hmem ↦ hgq (by rw [q'.over_def q]; exact hmem)
  have := finitePresentation_of_isPushout R A R' A'
  let B := Localization.Away g
  let B' := Localization.Away (algebraMap A A' g)
  let φ : B →+* B' := IsLocalization.Away.map _ _ (algebraMap A A') g
  let _ : Algebra B B' := φ.toAlgebra
  have hφ : φ.comp (algebraMap A B) = (algebraMap A' B').comp (algebraMap A A') :=
    IsLocalization.map_comp (M := Submonoid.powers g) _
  have : IsScalarTower A B B' := .of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra, hφ, ← IsScalarTower.algebraMap_eq])
  have : IsScalarTower R B B' := .to₁₃₄ R A _ _
  have : IsLocalization (Algebra.algebraMapSubmonoid A' (Submonoid.powers g)) B' := by
    rw [show Algebra.algebraMapSubmonoid A' (Submonoid.powers g)
        = Submonoid.powers (algebraMap A A' g) from Submonoid.map_powers _ _]
    infer_instance
  have : Algebra.IsPushout A B A' B' :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers g) B A' B').symm
  have : Algebra.IsPushout R R' B B' :=
    ((Algebra.IsPushout.comp_iff R A R' A' (T' := B')).mpr inferInstance).symm
  have : Algebra.Smooth R' B' := .of_equiv (Algebra.IsPushout.equiv R R' B B')
  exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr ‹_›
    (show (⟨q', ‹_›⟩ : PrimeSpectrum A') ∈ PrimeSpectrum.basicOpen _ from hgq')

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Let `A` be flat and of finite presentation over `R`, let `q` be a prime of `A` over `p` and let
`Q` be the prime of `κ(p) ⊗_R A` over `q`. Then `A` is smooth at `q` if and only if the fibre is
smooth at `Q`. See also [SGA, 3 VIB 3.10]. -/
theorem isSmoothAt_iff_isSmoothAt_fiber (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [Module.Flat R A]
    (p : Ideal R) [p.IsPrime] (q : Ideal A) [q.IsPrime] [q.LiesOver p]
    (Q : Ideal (p.Fiber A)) [Q.IsPrime]
    (hQ : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A) = q) :
    Algebra.IsSmoothAt R q ↔ Algebra.IsSmoothAt p.ResidueField Q := by
  have hpo : Algebra.IsPushout R A p.ResidueField (p.Fiber A) :=
    (TensorProduct.isPushout (R := R) (S := p.ResidueField) (T := A)).symm
  have hlo : Q.LiesOver q := ⟨hQ.symm⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have := h
    exact isSmoothAt_of_isSmoothAt_of_isPushout R A p.ResidueField (p.Fiber A) q Q
  · have := h
    have : Module.Flat R (Localization.AtPrime q) := Module.Flat.trans R A _
    obtain ⟨g, hgq, hsm⟩ := Algebra.exists_notMem_smooth_of_isSmoothAt_fiber p Q q hQ
      ⟨1, (Ideal.ne_top_iff_one _).mp ‹q.IsPrime›.ne_top, inferInstance⟩
    exact Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr hsm
      (show (⟨q, ‹_›⟩ : PrimeSpectrum A) ∈ PrimeSpectrum.basicOpen g from hgq)

/-- Let `A` be flat and of finite presentation over `R`, let `A' = R' ⊗_R A` and let `q'` be a prime
of `A'` over `q`. If `A'` is smooth over `R'` at `q'`, then `A` is smooth over `R` at `q`. -/
private theorem isSmoothAt_of_isPushout_of_flat (R A R' A' : Type*) [CommRing R]
    [CommRing A] [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra A A']
    [Algebra R' A'] [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R A R' A'] [Algebra.FinitePresentation R A] [Module.Flat R A]
    (q' : Ideal A') [q'.IsPrime] (h : Algebra.IsSmoothAt R' q') :
    Algebra.IsSmoothAt R (q'.under A) := by
  have : Algebra.IsPushout R R' A A' := .symm inferInstance
  have := finitePresentation_of_isPushout R A R' A'
  have : Module.Flat R' A' := .of_linearEquiv (Algebra.IsPushout.equiv R R' A A').toLinearEquiv.symm
  let p := (q'.under A).under R
  let p' := q'.under R'
  have : p'.LiesOver p := ⟨(Ideal.under_under q').trans (Ideal.under_under q').symm⟩
  obtain ⟨Q', _, hQ'⟩ := Ideal.Fiber.exists_comap_includeRight_eq q' p' rfl
  let := Ideal.residueFieldAlgebra p p'
  have := Ideal.isScalarTower_residueField p p'
  let := Ideal.Fiber.baseChangeAlgebra R R' A A' p p'
  have := Ideal.Fiber.isScalarTower_baseChange R R' A A' p p'
  have := (Ideal.Fiber.isPushout_baseChange R R' A A' p p').symm
  have : Algebra.FinitePresentation p.ResidueField (p.Fiber A) := .baseChange _
  -- compare at the prime of the fibre of `A` under the one of the fibre of `A'`
  let Q := Q'.under (p.Fiber A)
  have hQ : Q.comap (Algebra.TensorProduct.includeRight : A →ₐ[R] p.Fiber A) = q'.under A := by
    change (Q'.comap (algebraMap _ _)).comap (Algebra.TensorProduct.includeRight :
      A →ₐ[R] p.Fiber A).toRingHom = _
    rw [Ideal.comap_comap, Ideal.Fiber.algebraMap_baseChange_comp_includeRight R R' A A' p p',
      ← Ideal.comap_comap]
    exact congrArg (Ideal.comap (algebraMap A A')) hQ'
  exact (isSmoothAt_iff_isSmoothAt_fiber R A p _ Q hQ).mpr <|
    (Algebra.isSmoothAt_iff_isSmoothAt_of_isPushout (k := p.ResidueField) (K := p'.ResidueField)
      Q Q').mpr <| (isSmoothAt_iff_isSmoothAt_fiber R' A' p' q' Q' hQ').mp h

/-- Let `A` be of finite presentation over `R`, let `A' = R' ⊗_R A` and let `q'` be a prime of `A'`
over `q`. If `A` or `R'` is flat over `R`, then `A` is smooth at `q` if and only if `A'` is smooth
at `q'`. See also [EGA, IV 17.7.2], [SGA, 3 VIB 3.10]. -/
theorem isSmoothAt_iff_isSmoothAt_of_isPushout_of_flat (R A R' A' : Type*) [CommRing R]
    [CommRing A] [CommRing R'] [CommRing A'] [Algebra R A] [Algebra R R'] [Algebra A A']
    [Algebra R' A'] [Algebra R A'] [IsScalarTower R R' A'] [IsScalarTower R A A']
    [Algebra.IsPushout R A R' A'] [Algebra.FinitePresentation R A]
    (hflat : Module.Flat R A ∨ Module.Flat R R')
    (q : Ideal A) (q' : Ideal A') [q.IsPrime] [q'.IsPrime] [q'.LiesOver q] :
    Algebra.IsSmoothAt R q ↔ Algebra.IsSmoothAt R' q' := by
  obtain rfl : q = q'.under A := q'.over_def q
  refine ⟨fun _ ↦ isSmoothAt_of_isSmoothAt_of_isPushout R A R' A' (q'.under A) q', fun h ↦ ?_⟩
  rcases hflat with _ | _
  · exact isSmoothAt_of_isPushout_of_flat R A R' A' q' h
  · have : Algebra.IsPushout R R' A A' := .symm inferInstance
    exact (Set.ext_iff.mp (Algebra.smoothLocus_comap_of_isPushout R A R' A') ⟨q', ‹_›⟩).mpr h

end Algebra
