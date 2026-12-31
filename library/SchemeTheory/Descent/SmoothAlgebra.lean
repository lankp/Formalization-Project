/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/SmoothAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Etale.Descent
public import Preliminaries.CommutativeAlgebra.RegularRing.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import SchemeTheory.MorphismsOfSchemes.Etale.Descent

/-!
# Descent of smoothness along a faithfully flat algebra of finite presentation

Let $R \to A \to B$ be ring maps with $B$ faithfully flat and of finite presentation over $A$. If
$B$ is smooth over $R$, then so is $A$.

## Main results

* `DCAG.RingTheory.SmoothDescent.isRegularRing_of_smooth`: a smooth algebra over a field is regular.
* `DCAG.RingTheory.SmoothDescent.smooth_of_isRegularRing`: over a perfect field, a regular algebra
  of finite presentation is smooth.
* `DCAG.RingTheory.SmoothDescent.finitePresentation_of_faithfullyFlat`: descent of finite
  presentation.
* `DCAG.RingTheory.SmoothDescent.smooth_of_faithfullyFlat`: descent of smoothness.

## References

* [Stacks Project, Tag 00TT](https://stacks.math.columbia.edu/tag/00TT)
* [Stacks Project, Tag 00TV](https://stacks.math.columbia.edu/tag/00TV)
* [Stacks Project, Tag 02KK](https://stacks.math.columbia.edu/tag/02KK)
* [Stacks Project, Tag 05B5](https://stacks.math.columbia.edu/tag/05B5)
* [Stacks Project, Tag 07NG](https://stacks.math.columbia.edu/tag/07NG)
* [Stacks Project, Tag 07NH](https://stacks.math.columbia.edu/tag/07NH)
-/

@[expose] public section

open TensorProduct

universe u v

namespace DCAG.RingTheory.SmoothDescent

/-- A smooth algebra over a field is a regular ring. -/
theorem isRegularRing_of_smooth (k S : Type*) [Field k] [CommRing S] [Algebra k S]
    [Algebra.Smooth k S] : IsRegularRing S := by
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  rw [isRegularRing_iff]
  intro p _
  refine (Algebra.isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing (k := k)
    ⟨p, ‹_›⟩ (Localization.AtPrime p)).2 ?_
  exact (Algebra.smoothLocus_eq_univ_iff.mpr
    (inferInstanceAs (Algebra.FormallySmooth k S))).ge (Set.mem_univ (⟨p, ‹_›⟩ : PrimeSpectrum S))

/-- Over a perfect field, an algebra of finite presentation that is a regular ring is smooth. See
also [EGA, 0 20.6.26], [EGA, IV 17.15.1]. -/
@[ega "IV 17.15.9" "a ⇒ b", sga "1 II 5.10" "regular implies smooth"]
theorem smooth_of_isRegularRing (k S : Type*) [Field k] [PerfectField k] [CommRing S] [Algebra k S]
    [Algebra.FinitePresentation k S] [IsRegularRing S] : Algebra.Smooth k S := by
  refine ⟨Algebra.smoothLocus_eq_univ_iff.mp (Set.eq_univ_iff_forall.mpr fun x ↦ ?_), ‹_›⟩
  have := Algebra.isSeparableExtension_of_perfectField k x.asIdeal.ResidueField
  exact (Algebra.isSmoothAt_iff_isRegularLocalRing x.asIdeal (Localization.AtPrime x.asIdeal)).mpr
    inferInstance

/-- Let `k → A → B` be ring maps with `B` faithfully flat over `A`, and let `K` be a `k`-algebra. If
`K ⊗[k] B` is regular, then so is `K ⊗[k] A`. -/
private theorem isRegularRing_tensorProduct_of_faithfullyFlat (k A B K : Type*) [CommRing k]
    [CommRing A] [CommRing B] [CommRing K] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra k K] [Module.FaithfullyFlat A B] [IsRegularRing (K ⊗[k] B)] :
    IsRegularRing (K ⊗[k] A) := by
  have e : (A ⊗[k] K) ⊗[A] B ≃+* K ⊗[k] B :=
    ((Algebra.TensorProduct.comm A (A ⊗[k] K) B).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange k A A B K).toRingEquiv).trans
        (Algebra.TensorProduct.comm k B K).toRingEquiv
  have : IsRegularRing ((A ⊗[k] K) ⊗[A] B) := IsRegularRing.of_ringEquiv e.symm
  have : IsRegularRing (A ⊗[k] K) := IsRegularRing.of_faithfullyFlat ((A ⊗[k] K) ⊗[A] B)
  exact IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k A K).toRingEquiv

/-- Let `A → B` be a faithfully flat map of algebras over a field `k`, with `A` of finite
presentation. If `B` is smooth over `k`, then so is `A`. See also [SGA, 3 XIX 2.1]. -/
theorem smooth_of_faithfullyFlat_of_field {k : Type u} {A B : Type v} [Field k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation k A] [Algebra.Smooth k B] :
    Algebra.Smooth k A := by
  have : IsRegularRing (AlgebraicClosure k ⊗[k] B) :=
    isRegularRing_of_smooth (AlgebraicClosure k) _
  have : IsRegularRing (AlgebraicClosure k ⊗[k] A) :=
    isRegularRing_tensorProduct_of_faithfullyFlat k A B (AlgebraicClosure k)
  have : Algebra.Smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A) :=
    smooth_of_isRegularRing _ _
  exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat (AlgebraicClosure k)

/-- Let `R → A → B` be ring maps with `B` faithfully flat and of finite presentation over `A`. If
`B` is of finite presentation over `R`, then so is `A`. See also [EGA, IV 11.3.16],
[SGA, 3 XIX 2.1]. -/
@[ega "IV 11.3.17"]
theorem finitePresentation_of_faithfullyFlat {R : Type v} {A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation A B]
    [Algebra.FinitePresentation R B] : Algebra.FinitePresentation R A := by
  obtain ⟨A₀, B₀, _, _, _, _, _, _, _, _, _, _, hA₀, hB₀ff, hB₀fp, hpush⟩ :=
    Algebra.exists_faithfullyFlat_finitePresentation_model (R := R) (A := A) (B := B)
  have : IsScalarTower R A₀ B := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R A₀ A,
      IsScalarTower.algebraMap_apply A₀ A B]
  have : Algebra.FinitePresentation R A₀ := hA₀
  have : Module.FaithfullyFlat A₀ B₀ := hB₀ff
  have : Algebra.FinitePresentation A₀ B₀ := hB₀fp
  have : Algebra.FinitePresentation A₀ B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation R A₀ B
  have : Algebra.FinitePresentation B₀ B :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation A₀ B₀ B
  have : Algebra.IsPushout A₀ B₀ A B := hpush.symm
  have : Algebra.FinitePresentation B₀ (B₀ ⊗[A₀] A) :=
    Algebra.FinitePresentation.equiv (Algebra.IsPushout.equiv A₀ B₀ A B).symm
  have : Algebra.FinitePresentation A₀ A :=
    Algebra.FinitePresentation.of_finitePresentation_tensorProduct_of_faithfullyFlat B₀
  exact Algebra.FinitePresentation.trans R A₀ A

/-- Let `R → A → B` be ring maps with `B` faithfully flat over `A` and smooth over `R`, and `A` of
finite presentation over `R`. For every field `T` over `R`, the algebra `T ⊗[R] A` is formally
smooth over `T`. -/
private theorem formallySmooth_tensorProduct {R A B : Type u} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Module.FaithfullyFlat A B] [Algebra.FinitePresentation R A] [Algebra.Smooth R B]
    (T : Type u) [Field T] [Algebra R T] :
    Algebra.FormallySmooth T (T ⊗[R] A) := by
  let _ : Algebra A (T ⊗[R] A) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra B (T ⊗[R] B) := Algebra.TensorProduct.rightAlgebra
  let _ : Algebra (T ⊗[R] A) (T ⊗[R] B) :=
    (Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R A B)).toRingHom.toAlgebra
  let _ : Algebra A (T ⊗[R] B) := ((algebraMap B (T ⊗[R] B)).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B (T ⊗[R] B) := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower T (T ⊗[R] A) (T ⊗[R] B) := .of_algebraMap_eq fun t ↦
    ((Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R A B)).commutes t).symm
  have : IsScalarTower A (T ⊗[R] A) (T ⊗[R] B) := .of_algebraMap_eq fun a ↦ by
    change (1 : T) ⊗ₜ[R] (algebraMap A B a) =
      Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R A B) (1 ⊗ₜ[R] a)
    simp
  have : IsScalarTower R (T ⊗[R] A) (T ⊗[R] B) := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R T (T ⊗[R] B),
      IsScalarTower.algebraMap_apply R T (T ⊗[R] A),
      ← IsScalarTower.algebraMap_apply T (T ⊗[R] A) (T ⊗[R] B)]
  have : Algebra.IsPushout A (T ⊗[R] A) B (T ⊗[R] B) :=
    ((Algebra.IsPushout.comp_iff R A T (T ⊗[R] A) (T := B) (T' := T ⊗[R] B)).mp
      inferInstance).symm
  have : Module.FaithfullyFlat (T ⊗[R] A) (T ⊗[R] B) :=
    Module.FaithfullyFlat.of_linearEquiv (T ⊗[R] A) ((T ⊗[R] A) ⊗[A] B)
      (Algebra.IsPushout.equiv A (T ⊗[R] A) B (T ⊗[R] B)).symm.toLinearEquiv
  exact (smooth_of_faithfullyFlat_of_field (k := T) (A := T ⊗[R] A) (B := T ⊗[R] B)).1

/-- Let `R → A → B` be ring maps with `B` faithfully flat and of finite presentation over `A`. If
`B` is smooth over `R`, then so is `A`. See also [SGA, 3 XIX 2.1], [SGA, 4 IV 8.5.5]. -/
theorem smooth_of_faithfullyFlat {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Module.FaithfullyFlat A B]
    [Algebra.FinitePresentation A B] [Algebra.Smooth R B] : Algebra.Smooth R A := by
  have : Module.Flat R B :=
    RingHom.flat_algebraMap_iff.mp (RingHom.smooth_algebraMap.mpr inferInstance).flat
  have : Algebra.FinitePresentation R A := finitePresentation_of_faithfullyFlat (B := B)
  have : Module.Flat R A :=
    DCAG.Flatness.NilpotentFibreCriterion.flat_of_flat_of_faithfullyFlat B
  exact Algebra.Smooth.of_formallySmooth_fiber fun p _ =>
    formallySmooth_tensorProduct (A := A) (B := B) p.ResidueField

/-- Let `φ : R →+* A` and `ψ : A →+* B` be ring maps with `ψ` faithfully flat and of finite
presentation. If `ψ.comp φ` is smooth, then so is `φ`. See also [SGA, 3 XIX 2.1],
[SGA, 4 IV 8.5.5]. -/
theorem ringHom_smooth_of_faithfullyFlat {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    (φ : R →+* A) (ψ : A →+* B) (hcomp : (ψ.comp φ).Smooth) (hff : ψ.FaithfullyFlat)
    (hfp : ψ.FinitePresentation) : φ.Smooth := by
  let _ : Algebra R A := φ.toAlgebra
  let _ : Algebra A B := ψ.toAlgebra
  let _ : Algebra R B := (ψ.comp φ).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.FaithfullyFlat A B := RingHom.faithfullyFlat_algebraMap_iff.mp hff
  have : Algebra.FinitePresentation A B := RingHom.finitePresentation_algebraMap.mp hfp
  have : Algebra.Smooth R B := RingHom.smooth_algebraMap.mp hcomp
  exact RingHom.smooth_algebraMap.mpr (smooth_of_faithfullyFlat (B := B))

end DCAG.RingTheory.SmoothDescent
