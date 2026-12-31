/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteLocalRing/PowerSeriesFormallySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Exactness
import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.RingTheory.Noetherian.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Fibre products of complete local rings

The fibre product of two surjections onto a Noetherian complete local ring, from Noetherian complete
local rings, is a Noetherian complete local ring.

As a module over the fibre product `P` of `f : S → R` and `g : T → R`, the ring `S × T` is
Noetherian and complete, and `P` is the kernel of the difference map `S × T → R`.

## Main results

* `RingHom.isNoetherianRing_pullback`: the fibre product of two surjections from Noetherian rings
  is Noetherian.
* `IsAdicComplete.of_exact`: over a Noetherian ring, the kernel of a map from a finite complete
  module to a complete module is complete.
* `isNoetherianCompleteLocalRing_pullback`: the theorem.

## References

* [Stacks Project, Tag 09Q8](https://stacks.math.columbia.edu/tag/09Q8)
-/

public section

open IsLocalRing

universe u

/-- Over a Noetherian ring, the kernel of a map from a finite complete module to a complete module
is complete. -/
theorem IsAdicComplete.of_exact {A : Type u} [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    {M N : Type u} {Q : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [Module.Finite A N] [AddCommGroup Q] [Module A Q] [IsAdicComplete I N] [IsAdicComplete I Q]
    {f : M →ₗ[A] N} {g : N →ₗ[A] Q} (hf : Function.Injective f) (hfg : Function.Exact f g) :
    IsAdicComplete I M := by
  refine AdicCompletion.of_bijective_iff.1 ⟨fun x y hxy ↦ hf ?_, fun x ↦ ?_⟩
  · apply AdicCompletion.of_injective I N
    simpa only [AdicCompletion.map_of] using congr(AdicCompletion.map I f $hxy)
  · obtain ⟨y, hy⟩ := AdicCompletion.of_surjective I N (AdicCompletion.map I f x)
    obtain ⟨z, rfl⟩ := (hfg y).1 <| AdicCompletion.of_injective I Q <| by
      rw [← AdicCompletion.map_of, hy, ← LinearMap.comp_apply, AdicCompletion.map_comp,
        hfg.linearMap_comp_eq_zero]
      simp
    exact ⟨z, AdicCompletion.map_injective I hf (by rw [AdicCompletion.map_of, hy])⟩

/-- A product of two complete modules is complete. -/
private theorem isAdicComplete_prod {A : Type*} [CommRing A] (I : Ideal A) {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [IsAdicComplete I M]
    [IsAdicComplete I N] : IsAdicComplete I (M × N) := by
  have h (n : ℕ) (x y : M × N) : x ≡ y [SMOD (I ^ n • ⊤ : Submodule A (M × N))] ↔
      x.1 ≡ y.1 [SMOD (I ^ n • ⊤ : Submodule A M)] ∧
        x.2 ≡ y.2 [SMOD (I ^ n • ⊤ : Submodule A N)] := by
    rw [← Submodule.prod_top, LinearMap.prod_eq_sup_map, Submodule.smul_sup,
      ← Submodule.map_smul'', ← Submodule.map_smul'', ← LinearMap.prod_eq_sup_map]
    simp [SModEq.sub_mem]
  exact
    { haus' x hx := Prod.ext (IsHausdorff.haus inferInstance _ fun n ↦ ((h n x 0).1 (hx n)).1)
        (IsHausdorff.haus inferInstance _ fun n ↦ ((h n x 0).1 (hx n)).2)
      prec' a ha := by
        obtain ⟨x, hx⟩ := IsPrecomplete.prec inferInstance fun {_ _} hmn ↦ ((h _ _ _).1 (ha hmn)).1
        obtain ⟨y, hy⟩ := IsPrecomplete.prec inferInstance fun {_ _} hmn ↦ ((h _ _ _).1 (ha hmn)).2
        exact ⟨(x, y), fun n ↦ (h n _ _).2 ⟨hx n, hy n⟩⟩ }

section Pullback

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] (f : S →+* R) (g : T →+* R)

/-- Along a surjection `P → S`, a Noetherian ring `S` is a Noetherian `P`-module. -/
private lemma isNoetherian_of_surjective_algebraMap {P S : Type*} [CommRing P] [CommRing S]
    [Algebra P S] [IsNoetherianRing S] (h : Function.Surjective (algebraMap P S)) :
    IsNoetherian P S :=
  have : RingHomSurjective (algebraMap P S) := ⟨h⟩
  (LinearMap.isNoetherian_iff_of_bijective
    ({ AddMonoidHom.id S with map_smul' := Algebra.smul_def } : S →ₛₗ[algebraMap P S] S)
    Function.bijective_id).2 inferInstance

/-- The fibre product of two surjections from Noetherian rings is Noetherian. -/
theorem RingHom.isNoetherianRing_pullback [IsNoetherianRing S] [IsNoetherianRing T]
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    IsNoetherianRing (f.pullback g) := by
  let : Algebra (f.pullback g) S := (f.pullbackFst g).toAlgebra
  let : Algebra (f.pullback g) T := (f.pullbackSnd g).toAlgebra
  have := isNoetherian_of_surjective_algebraMap (P := f.pullback g) (S := S)
    (RingHom.surjective_pullbackFst_of_surjective f g hg)
  have := isNoetherian_of_surjective_algebraMap (P := f.pullback g) (S := T)
    (RingHom.surjective_pullbackSnd_of_surjective f g hf)
  exact isNoetherian_of_injective (Algebra.linearMap (f.pullback g) (S × T)) Subtype.val_injective

/-- Along a surjection `P → X` of local rings, a complete local ring `X` is complete for the maximal
ideal of `P`. -/
private lemma isAdicComplete_of_surjective_algebraMap {P X : Type*} [CommRing P] [IsLocalRing P]
    [CommRing X] [IsLocalRing X] [IsAdicComplete (maximalIdeal X) X] [Algebra P X]
    (h : Function.Surjective (algebraMap P X)) : IsAdicComplete (maximalIdeal P) X :=
  (IsAdicComplete.map_algebraMap_iff (maximalIdeal P) X).1 <| by
    rwa [map_maximalIdeal_of_surjective _ h]

/-- The fibre product of two surjections of complete local rings, the sources Noetherian, is
complete. -/
private theorem isAdicComplete_pullback [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [IsLocalRing T] [IsNoetherianRing T] [IsAdicComplete (maximalIdeal T) T]
    [IsLocalHom g] (hf : Function.Surjective f) (hg : Function.Surjective g) :
    letI : IsLocalRing (f.pullback g) := RingHom.isLocalRing_pullback f g
    IsAdicComplete (maximalIdeal (f.pullback g)) (f.pullback g) := by
  let : IsLocalRing (f.pullback g) := RingHom.isLocalRing_pullback f g
  have := f.isNoetherianRing_pullback g hf hg
  let : Algebra (f.pullback g) S := (f.pullbackFst g).toAlgebra
  let : Algebra (f.pullback g) T := (f.pullbackSnd g).toAlgebra
  let : Algebra (f.pullback g) R := (f.comp (f.pullbackFst g)).toAlgebra
  have hS := RingHom.surjective_pullbackFst_of_surjective f g hg
  have hT := RingHom.surjective_pullbackSnd_of_surjective f g hf
  have := isAdicComplete_of_surjective_algebraMap (P := f.pullback g) hS
  have := isAdicComplete_of_surjective_algebraMap (P := f.pullback g) hT
  have := isAdicComplete_of_surjective_algebraMap (P := f.pullback g) (X := R) (hf.comp hS)
  have := isAdicComplete_prod (maximalIdeal (f.pullback g)) (M := S) (N := T)
  have := isNoetherian_of_surjective_algebraMap (P := f.pullback g) hS
  have := isNoetherian_of_surjective_algebraMap (P := f.pullback g) hT
  let f' : S →ₐ[f.pullback g] R := { f with commutes' _ := rfl }
  let g' : T →ₐ[f.pullback g] R := { g with commutes' a := a.2.symm }
  refine .of_exact _ (f := Algebra.linearMap (f.pullback g) (S × T))
    (g := f'.toLinearMap ∘ₗ .fst _ _ _ - g'.toLinearMap ∘ₗ .snd _ _ _) Subtype.val_injective
    fun x ↦ ⟨fun hx ↦ ⟨⟨x, sub_eq_zero.1 hx⟩, rfl⟩, ?_⟩
  rintro ⟨y, rfl⟩
  exact sub_eq_zero.2 y.2

end Pullback

/-- **Stacks 09Q8.**  The fibre product of two surjections of Noetherian complete local rings is a
Noetherian complete local ring. -/
@[stacks 09Q8, ega "IV 19.3.2.1" "(iii)"]
theorem isNoetherianCompleteLocalRing_pullback {R S S' : Type*}
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsAdicComplete (maximalIdeal S) S]
    [CommRing S'] [IsLocalRing S'] [IsNoetherianRing S'] [IsAdicComplete (maximalIdeal S') S']
    (f : S →+* R) (f' : S' →+* R) (hf : Function.Surjective f) (hf' : Function.Surjective f') :
    ∃ hlocal : IsLocalRing (f.pullback f'),
      letI := hlocal
      IsNoetherianRing (f.pullback f') ∧
        IsAdicComplete (maximalIdeal (f.pullback f')) (f.pullback f') :=
  have : IsLocalHom f' := .of_surjective f' hf'
  ⟨RingHom.isLocalRing_pullback f f', f.isNoetherianRing_pullback f' hf hf',
    isAdicComplete_pullback f f' hf hf'⟩
