/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/RegularLocalRing/LocalDimensionCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.Smooth.Local
import Mathlib.Tactic.Monotonicity.Lemmas

import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
import Preliminaries.CommutativeAlgebra.Smooth.CotangentAtMaximalIdeal
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity

/-!
# Smoothness at a point over a field

## Main results

* `Algebra.isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing`: let `S` be of finite type
  over a field `k` and `x` a point of `Spec S`. Then `S` is smooth at `x` if and only if
  `dim_{κ(x)} (Ω_{S/k} ⊗ κ(x)) = dim_x Spec S`; the local ring at `x` is then regular.

## References

* [Stacks Project, Tag 00TT](https://stacks.math.columbia.edu/tag/00TT)
-/

@[expose] public section

@[expose] public section

namespace DCAG.Smooth.LocalDimensionCriterion

open TensorProduct TopologicalSpace

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A base change of a flat algebra is flat: if `k → K`, `k → A`, `A → B` is a pushout square of
`k`-algebras with `K` flat over `k`, then `B` is flat over `A`. -/
private lemma flat_of_isPushout (k : Type*) [CommRing k] (K : Type*) [CommRing K] [Algebra k K]
    (A B : Type*) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra K B]
    [Algebra A B] [IsScalarTower k K B] [IsScalarTower k A B] [Algebra.IsPushout k K A B]
    [Module.Flat k K] : Module.Flat A B :=
  have : Algebra.IsPushout k A K B := Algebra.IsPushout.symm ‹_›
  have : Module.Flat A (A ⊗[k] K) := Module.Flat.baseChange k A K
  Module.Flat.of_linearEquiv (Algebra.IsPushout.equiv k A K B).symm.toLinearEquiv

/-- **The closed-point case of Stacks 00OU.** For a finite type algebra `T` over a field `K` and a
point `y` of `Spec T` whose prime is maximal, the dimension of `Spec T` at `y` is the Krull
dimension of `T_y`. This is Lemma 00OT (2): the only maximal ideal containing `y` is `y`. -/
private lemma topologicalKrullDimAt_eq_ringKrullDim_atPrime (K : Type*) [Field K] {T : Type*}
    [CommRing T]
    [Algebra K T] [Algebra.FiniteType K T] (y : PrimeSpectrum T) (hy : y.asIdeal.IsMaximal) :
    topologicalKrullDimAt (PrimeSpectrum T) y = ringKrullDim (Localization.AtPrime y.asIdeal) := by
  have hset : {I : Ideal T | I.IsMaximal ∧ y.asIdeal ≤ I} = {y.asIdeal} :=
    Set.eq_singleton_iff_unique_mem.mpr
      ⟨⟨hy, le_rfl⟩, fun _ h => (hy.eq_of_le h.1.ne_top h.2).symm⟩
  rw [(PrimeSpectrum.topologicalKrullDimAt_eq_iSup_irreducibleComponents_and_eq_iInf_height K y).2,
    hset]
  simp only [Set.mem_singleton_iff, iInf_iInf_eq_left]
  exact (IsLocalization.AtPrime.ringKrullDim_eq_height y.asIdeal _).symm

/-- **Regularity descends from a flat extension to the local rings below.** Let `S → T` be flat
with `S` Noetherian, let `𝔪` be a prime of `T` lying over the prime `𝔮` of `S`, and let `Sq` be a
model of `S_𝔮`. If `T_𝔪` is a regular local ring then so is `Sq`.

This is Lemma 00OF (`IsRegularLocalRing.of_flat_of_isLocalHom`) applied to the flat local
homomorphism `S_𝔮 → T_𝔪`, which is `Localization.AtPrime.algebraOfLiesOver`. -/
private lemma isRegularLocalRing_of_flat_of_liesOver {S T : Type*} [CommRing S] [CommRing T]
    [IsNoetherianRing S] [Algebra S T] [Module.Flat S T] (𝔮 : Ideal S) [𝔮.IsPrime] (𝔪 : Ideal T)
    [𝔪.IsPrime] [𝔪.LiesOver 𝔮] [IsRegularLocalRing (Localization.AtPrime 𝔪)] (Sq : Type*)
    [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq 𝔮] : IsRegularLocalRing Sq := by
  let _ := Localization.AtPrime.algebraOfLiesOver 𝔮 𝔪
  have : IsNoetherianRing (Localization.AtPrime 𝔮) :=
    IsLocalization.isNoetherianRing 𝔮.primeCompl _ ‹_›
  have : IsRegularLocalRing (Localization.AtPrime 𝔮) :=
    .of_flat_of_isLocalHom (Localization.AtPrime 𝔪)
  exact .of_ringEquiv (IsLocalization.algEquiv 𝔮.primeCompl (Localization.AtPrime 𝔮) Sq).toRingEquiv

/-- **The fibre of the differentials is unchanged by a base change realizing it.** Let `k → K`,
`k → S`, `S → T` be a pushout square of `k`-algebras, let `κ` be a field which is an `S`-algebra,
and let `F` be a nontrivial ring which is both a `T`-algebra and a `κ`-algebra, compatibly with
`S`. Then the `F`-fibre of `Ω_{T/K}` and the `κ`-fibre of `Ω_{S/k}` have the same dimension.

`Ω_{T/K} = T ⊗_S Ω_{S/k}` is `KaehlerDifferential.tensorKaehlerEquiv` (Lemma 00RV); the two
`cancelBaseChange`s rewrite `F ⊗_T (T ⊗_S Ω_{S/k})` as `F ⊗_κ (κ ⊗_S Ω_{S/k})`, and taking the
dimension of a base change over a field is `Module.finrank_baseChange`. -/
private lemma finrank_tensorKaehler_eq (k S K T : Type*) [Field k] [CommRing S] [Algebra k S]
    [Field K] [Algebra k K] [CommRing T] [Algebra k T] [Algebra K T] [Algebra S T]
    [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T] (κ F : Type*)
    [Field κ] [CommRing F] [Nontrivial F] [Algebra S κ] [Algebra κ F] [Algebra T F] [Algebra S F]
    [IsScalarTower S T F] [IsScalarTower S κ F] :
    Module.finrank F (F ⊗[T] Ω[T⁄K]) = Module.finrank κ (κ ⊗[S] Ω[S⁄k]) := by
  rw [(TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl F F)
        (KaehlerDifferential.tensorKaehlerEquiv k K S T).symm).trans
      ((TensorProduct.AlgebraTensorModule.cancelBaseChange S T F F Ω[S⁄k]).trans
        (TensorProduct.AlgebraTensorModule.cancelBaseChange S κ F F Ω[S⁄k]).symm) |>.finrank_eq,
    Module.finrank_baseChange]

/-- The dimension of the fibre of the differentials does not change under a base change to an
extension field which realizes the residue field: if `k → K`, `k → S`, `S → T` is a pushout square
of `k`-algebras, `𝔪 ⊆ T` is an ideal identified with `K` by `e : (T ⧸ 𝔪) ≃ₐ[K] K` and
`ψ : κ(𝔮) → K` is a `k`-algebra map with `e ∘ (S → T ⧸ 𝔪) = ψ ∘ (S → κ(𝔮))`, then the fibre of
`Ω_{T/K}` at `𝔪` and the fibre of `Ω_{S/k}` at `𝔮` have the same dimension. -/
private lemma finrank_tensor_quotient_eq (k S K T : Type*) [Field k] [CommRing S] [Algebra k S]
    [Field K] [Algebra k K] [CommRing T] [Algebra k T] [Algebra K T] [Algebra S T]
    [IsScalarTower k K T] [IsScalarTower k S T] [Algebra.IsPushout k K S T] (q : Ideal S)
    [q.IsPrime] (𝔪 : Ideal T) (e : (T ⧸ 𝔪) ≃ₐ[K] K) (ψ : q.ResidueField →ₐ[k] K)
    (hcomm : ∀ s : S, e (algebraMap S (T ⧸ 𝔪) s) = ψ (algebraMap S q.ResidueField s)) :
    Module.finrank (T ⧸ 𝔪) ((T ⧸ 𝔪) ⊗[T] Ω[T⁄K])
      = Module.finrank q.ResidueField (q.ResidueField ⊗[S] Ω[S⁄k]) := by
  have : Nontrivial (T ⧸ 𝔪) := e.symm.injective.nontrivial
  let _ : Algebra q.ResidueField (T ⧸ 𝔪) := (e.symm.toRingHom.comp ψ.toRingHom).toAlgebra
  have : IsScalarTower S q.ResidueField (T ⧸ 𝔪) :=
    IsScalarTower.of_algebraMap_eq fun s => e.injective <| by
      rw [hcomm s]; exact (e.apply_symm_apply _).symm
  exact finrank_tensorKaehler_eq k S K T q.ResidueField (T ⧸ 𝔪)

/-- The heart of Stacks 00TT: the three conditions and the regularity of `S_𝔮`, given an abstract
base change of `S` to an algebraically closed field `K` and a closed point `𝔪` of it over `𝔮`. -/
private lemma key_of_pushout (k S K T : Type*) [Field k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [IsAlgClosed K] [Algebra k K] [CommRing T] [Algebra k T]
    [Algebra K T] [Algebra S T] [IsScalarTower k K T] [IsScalarTower k S T]
    [Algebra.IsPushout k K S T] [Algebra.FiniteType K T] (x : PrimeSpectrum S) (𝔪 : Ideal T)
    [h𝔪 : 𝔪.IsMaximal] [𝔪.LiesOver x.asIdeal]
    (hfin : Module.finrank (T ⧸ 𝔪) ((T ⧸ 𝔪) ⊗[T] Ω[T⁄K])
      = Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]))
    (Sq : Type*) [CommRing Sq] [Algebra S Sq] [IsLocalization.AtPrime Sq x.asIdeal] :
    List.TFAE
      [Algebra.IsSmoothAt k x.asIdeal,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) ≤
         topologicalKrullDimAt (PrimeSpectrum S) x,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) =
         topologicalKrullDimAt (PrimeSpectrum S) x] ∧
      (Algebra.IsSmoothAt k x.asIdeal → IsRegularLocalRing Sq) := by
  have : Algebra.FinitePresentation k S := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  have : Algebra.IsPushout k S K T := Algebra.IsPushout.symm ‹_›
  have : Module.Flat S T := flat_of_isPushout k K S T
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing k S
  -- the local dimension of `Spec S` at `x` is the Krull dimension of `T_𝔪`
  have hdim : topologicalKrullDimAt (PrimeSpectrum S) x =
      ringKrullDim (Localization.AtPrime 𝔪) := by
    rw [show x = PrimeSpectrum.comap (algebraMap S T) ⟨𝔪, h𝔪.isPrime⟩ from
        PrimeSpectrum.ext (𝔪.over_def x.asIdeal),
          Algebra.IsPushout.topologicalKrullDimAt_comap_eq k K S T]
    exact topologicalKrullDimAt_eq_ringKrullDim_atPrime K _ h𝔪
  -- smoothness at `𝔮` over `k` and smoothness at `𝔪` over `K` agree
  have hsm : Algebra.IsSmoothAt k x.asIdeal ↔ Algebra.IsSmoothAt K 𝔪 :=
    FieldExtensionInvariance.isSmoothAt_iff_isSmoothAt_of_isPushout k S K T x.asIdeal 𝔪
  have hts := Algebra.isSmoothAt_tfae_of_isAlgClosed (k := K) (S := T) 𝔪 (Localization.AtPrime 𝔪)
  refine ⟨?_, fun hsmooth => ?_⟩
  · rw [hdim, ← hfin]
    tfae_have 1 ↔ 2 := hsm.trans (hts.out 5 2)
    tfae_have 2 ↔ 3 := hts.out 2 3
    tfae_finish
  · have : IsRegularLocalRing (Localization.AtPrime 𝔪) := (hts.out 5 1).mp (hsm.mp hsmooth)
    exact isRegularLocalRing_of_flat_of_liesOver x.asIdeal 𝔪 Sq

/-- Stacks 00TT, given an algebraically closed field `K/k` and a `k`-embedding of `κ(𝔮)` into it:
the base change is `T = K ⊗[k] S` and the closed point is the kernel of `T → K`. -/
private lemma key_of_algClosed (k S K : Type*) [Field k] [CommRing S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [IsAlgClosed K] [Algebra k K] (x : PrimeSpectrum S)
    (ψ : x.asIdeal.ResidueField →ₐ[k] K) (Sq : Type*) [CommRing Sq] [Algebra S Sq]
    [IsLocalization.AtPrime Sq x.asIdeal] :
    List.TFAE
      [Algebra.IsSmoothAt k x.asIdeal,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) ≤
         topologicalKrullDimAt (PrimeSpectrum S) x,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) =
         topologicalKrullDimAt (PrimeSpectrum S) x] ∧
      (Algebra.IsSmoothAt k x.asIdeal → IsRegularLocalRing Sq) := by
  set φ : (K ⊗[k] S) →ₐ[K] K :=
    Algebra.TensorProduct.lift (AlgHom.id K K)
      (ψ.comp (IsScalarTower.toAlgHom k S x.asIdeal.ResidueField))
      (fun _ _ => Commute.all _ _) with hφdef
  have hφ : Function.Surjective φ := fun a => ⟨a ⊗ₜ 1, by simp [hφdef]⟩
  have hcomm : ∀ s : S, φ (algebraMap S (K ⊗[k] S) s)
      = ψ (algebraMap S x.asIdeal.ResidueField s) := fun s => by
    simp [hφdef, Algebra.TensorProduct.right_algebraMap_apply]
  have : (RingHom.ker (φ : (K ⊗[k] S) →+* K)).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (φ : (K ⊗[k] S) →+* K) hφ
  have hcomap : (RingHom.ker (φ : (K ⊗[k] S) →+* K)).comap (algebraMap S (K ⊗[k] S))
      = x.asIdeal := by
    have hinj : Function.Injective ψ := ψ.toRingHom.injective
    ext s
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change φ (algebraMap S (K ⊗[k] S) s) = 0 ↔ s ∈ x.asIdeal
    rw [hcomm s, ← map_zero ψ, hinj.eq_iff, ← RingHom.mem_ker,
      Ideal.ker_algebraMap_residueField]
  have : (RingHom.ker (φ : (K ⊗[k] S) →+* K)).LiesOver x.asIdeal := ⟨hcomap.symm⟩
  exact key_of_pushout k S K (K ⊗[k] S) x (RingHom.ker (φ : (K ⊗[k] S) →+* K))
    (finrank_tensor_quotient_eq k S K (K ⊗[k] S) x.asIdeal _
      (Ideal.quotientKerAlgEquivOfSurjective hφ) ψ fun s => by rw [← hcomm s]; rfl) Sq

open TensorProduct TopologicalSpace in
/-- **Smoothness at a point is the differential fibre having the local dimension**
(Stacks 00TT). Let `k` be a field, let `S` be a finite type `k`-algebra, let `X = Spec S`, let
`x ∈ X` be a point with prime ideal `𝔮 = x.asIdeal`, and let `Sq` be a model of `S_𝔮`. The
following are equivalent: (1) `S` is smooth at `𝔮` over `k`; (2)
`dim_{κ(𝔮)} Ω_{S/k} ⊗_S κ(𝔮) ≤ dim_x X`; (3) the same with equality. Moreover, in this case the
local ring `S_𝔮` is regular. -/
@[stacks 00TT "`𝔮` and `x` are one datum `x : PrimeSpectrum S` with `𝔮 = x.asIdeal`; `dim_x X` is
`topologicalKrullDimAt`, Topology Definition 0055 (4); `κ(𝔮)` is
`Ideal.ResidueField x.asIdeal` and the fibre `Ω_{S/k} ⊗_S κ(𝔮)` is the base change
`κ(𝔮) ⊗[S] Ω[S⁄k]`, whose factors are transposed so that the left one carries the scalar action
making it a `κ(𝔮)`-vector space; `S_𝔮` is an arbitrary model `Sq`. The source's `moreover` is the
final conjunct and not a fourth equivalent item, regularity being strictly weaker than smoothness
over a nonperfect field.",
  sga "1 II 5.3" "first assertion",
  ega "IV 17.15.5" "affine case", sga "1 II 5.5" "affine (i)<=>(ii bis)"]
public theorem _root_.Algebra.isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing
    {k S : Type*} [Field k] [CommRing S] [Algebra k S] [Algebra.FiniteType k S]
    (x : PrimeSpectrum S) (Sq : Type*) [CommRing Sq] [Algebra S Sq]
    [IsLocalization.AtPrime Sq x.asIdeal] :
    List.TFAE
      [Algebra.IsSmoothAt k x.asIdeal,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) ≤
         topologicalKrullDimAt (PrimeSpectrum S) x,
       (Module.finrank x.asIdeal.ResidueField (x.asIdeal.ResidueField ⊗[S] Ω[S⁄k]) : WithBot ℕ∞) =
         topologicalKrullDimAt (PrimeSpectrum S) x] ∧
      (Algebra.IsSmoothAt k x.asIdeal → IsRegularLocalRing Sq) :=
  key_of_algClosed k S (AlgebraicClosure x.asIdeal.ResidueField) x
    (IsScalarTower.toAlgHom k x.asIdeal.ResidueField
      (AlgebraicClosure x.asIdeal.ResidueField)) Sq

end DCAG.Smooth.LocalDimensionCriterion

end

@[expose] public section

end
