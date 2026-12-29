/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Coherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Coherent.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Pseudo-coherence over Noetherian and coherent rings

Let `R` be a ring and let `K` be an object of the derived category `D(R)`. When `R` is
Noetherian, `m`-pseudo-coherence of `K` says exactly that the cohomology of `K` vanishes in all
sufficiently large degrees and that `Hⁱ(K)` is a finite `R`-module for every `i ≥ m`;
pseudo-coherence says the same with finiteness in every degree; and a module is pseudo-coherent
exactly when it is finite. When `R` is a coherent commutative ring and the cohomology of `K`
vanishes in all sufficiently large degrees, `m`-pseudo-coherence says exactly that `Hᵐ(K)` is
finite and `Hⁱ(K)` is coherent — equivalently finitely presented — for every `i > m`, and
pseudo-coherence says exactly that every cohomology module of `K` is coherent.

## Main results

* `DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology`: the three
  Noetherian characterizations of pseudo-coherence, Stacks 066E.

## Implementation notes

Complexes are represented by objects of the derived category, and membership in the
bounded-above derived category is expressed by eventual vanishing of the homology objects.
In both characterizations the interesting direction is reduced to Stacks 066B, so the work is
to show that each individual cohomology module is pseudo-coherent in the relevant degree. That
is done once, by a syzygy induction over a class of modules which consists of finite modules
and is closed under kernels of finite free covers: finite modules over a Noetherian ring for
Stacks 066E, coherent modules over a coherent ring for Stacks 0EWZ. Rings are commutative in
Stacks 0EWZ, following the convention of Stacks 05CX.

## References

* [Stacks Project, Tag 066E](https://stacks.math.columbia.edu/tag/066E)
* [Stacks Project, Tag 0EWZ](https://stacks.math.columbia.edu/tag/0EWZ)
-/

@[expose] public section

-- Needed so that the `singleFunctor` and `HomologicalComplex.sc` normalisations below close
-- by `rfl`.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

-- We use the standard construction of the derived category of an abelian category, which
-- supplies the triangulated structure and the cohomology functors `Hⁱ`.
attribute [local instance] HasDerivedCategory.standard

namespace DCAG.PseudoCoherence

universe u v

/-! ### A syzygy induction shared by the Noetherian and the coherent case -/

/-- A finite free module is `m`-pseudo-coherent for every `m`: it is its own finite free
approximation. -/
private theorem modulePseudoCoherentFrom_finiteFree {R : Type u} [Ring R]
    (N : ModuleCat.{v} R) [Module.Finite R N] [Module.Free R N] (m : ℤ) :
    IsModulePseudoCoherentFrom (R := R) N m := by
  refine ⟨(CochainComplex.singleFunctor _ 0).obj N, isBoundedFiniteFree_single N 0,
    𝟙 _, ?_, ?_⟩
  · intro i _
    change IsIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map (𝟙 _))
    infer_instance
  · change Epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) m).map (𝟙 _))
    infer_instance

/-- Let `Q` be a class of `R`-modules consisting of finite modules and closed under taking the
kernel of a surjection from a finite free module. Then every module in `Q` is
`(-n)`-pseudo-coherent, for every natural number `n`: iterate the syzygy construction and use
the two-out-of-three property of Stacks 064R (3) in the form of Stacks 064R (1). -/
private theorem modulePseudoCoherentFrom_neg_natCast {R : Type u} [Ring R] [Small.{v} R]
    {Q : ModuleCat.{v} R → Prop}
    (hfinite : ∀ M : ModuleCat.{v} R, Q M → Module.Finite R M)
    (hkernel : ∀ (M N : ModuleCat.{v} R) (p : N ⟶ M), Q M → Module.Finite R N →
      Module.Free R N → Q (kernel p))
    (n : ℕ) :
    ∀ M : ModuleCat.{v} R, Q M → IsModulePseudoCoherentFrom (R := R) M (-(n : ℤ)) := by
  induction n with
  | zero =>
    intro M hM
    have := hfinite M hM
    change IsModulePseudoCoherentFrom (R := R) M (0 : ℤ)
    exact (modulePseudoCoherent_iff_finiteness_and_resolutions_of_small
      (R := R) (M : Type v)).1.mpr inferInstance
  | succ n ih =>
    intro M hM
    have := hfinite M hM
    obtain ⟨N, hNfin, hNfree, p, hp⟩ := exists_finite_free_epi M
    have := hNfin
    have := hNfree
    have := hp
    let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
    have hS : S.ShortExact := ⟨ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p)⟩
    apply _root_.PseudoCoherence.isPseudoCoherent_of_distinguished_one (-(↑(n + 1)))
      hS.singleTriangle hS.singleTriangle_distinguished
    · rw [show -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) by omega]
      exact ih (kernel p) (hkernel M N p hM hNfin hNfree)
    · exact modulePseudoCoherentFrom_finiteFree N _

/-- A module concentrated in degree `0` is `m`-pseudo-coherent for every `m > 0`, because its
cohomology vanishes in all degrees at least `m`. -/
private theorem modulePseudoCoherentFrom_of_pos {R : Type u} [Ring R]
    (M : Type v) [AddCommGroup M] [Module R M] (m : ℤ) (hm : 0 < m) :
    IsModulePseudoCoherentFrom (R := R) M m :=
  isPseudoCoherentFrom_of_homology_isZero
    ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj (ModuleCat.of R M)) m
    fun i hi => DerivedCategory.isZero_of_isLE _ 0 i (by omega)

/-- An object with bounded-above cohomology is `n`-pseudo-coherent as soon as `Hⁱ` is
`(n - i)`-pseudo-coherent for every `i ≥ n`; below `n` this is automatic. -/
private theorem pseudoCoherentFrom_of_forall_le {R : Type u} [Ring R] [Small.{v} R]
    (K : DerivedCategory (ModuleCat.{v} R))
    (hK : ∃ b : ℤ, ∀ i : ℤ, b < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K))
    (n : ℤ) (h : ∀ i : ℤ, n ≤ i → IsModulePseudoCoherentFrom (R := R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K) (n - i)) :
    IsPseudoCoherentFrom K n :=
  (pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology K hK).1 n fun i => by
    by_cases hi : n ≤ i
    · exact h i hi
    · exact modulePseudoCoherentFrom_of_pos _ (n - i) (by omega)

/-- The target of an epimorphism from a finite module is finite. -/
private theorem finite_of_epi {R : Type u} [Ring R] {A B : ModuleCat.{v} R}
    [Module.Finite R A] (f : A ⟶ B) [Epi f] : Module.Finite R B :=
  Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)

/-- Over a Noetherian ring, the source of a monomorphism into a finite module is finite. -/
private theorem finite_of_mono {R : Type u} [Ring R] [IsNoetherianRing R] {A B : ModuleCat.{v} R}
    [Module.Finite R B] (f : A ⟶ B) [Mono f] : Module.Finite R A :=
  Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective _).mp inferInstance)

/-! ### Pseudo-coherence over a Noetherian ring -/

/-- Over a Noetherian ring, the cohomology of a cochain complex in a degree whose term is
finite is finite.

Published rather than sealed: five further modules had each re-declared this, and this is the
most general of the six statements -- the others all assume `CommRing`. -/
public theorem finite_homology_of_finite_X {R : Type u} [Ring R] [IsNoetherianRing R]
    (E : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ) [Module.Finite R (E.X i)] :
    Module.Finite R
      ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R)
        (ComplexShape.up ℤ) i).obj E) := by
  change Module.Finite R (E.homology i)
  have : Module.Finite R (E.cycles i) := finite_of_mono (E.iCycles i)
  exact finite_of_epi (E.homologyπ i)

/-- Over a Noetherian ring, every cohomology module of a bounded complex of finite free modules
is finite. -/
private theorem finite_homology_of_isBoundedFiniteFree {R : Type u} [Ring R]
    [IsNoetherianRing R] (E : CochainComplex (ModuleCat.{v} R) ℤ)
    (hE : IsBoundedFiniteFree E) (i : ℤ) :
    Module.Finite R
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
        (DerivedCategory.Q.obj E)) := by
  have : Module.Finite R (E.X i) := (hE.finiteFree i).1
  have := finite_homology_of_finite_X E i
  exact Module.Finite.equiv (bridgeIso E i).symm.toLinearEquiv

/-- Over a Noetherian ring, a finite module is `(-n)`-pseudo-coherent for every natural number
`n`: the syzygies of a finite module are finite. -/
@[sga "6 I 5.0" "partial"]
private theorem modulePseudoCoherentFrom_neg_natCast_of_finite {R : Type u} [Ring R]
    [IsNoetherianRing R] [Small.{v} R] (n : ℕ) (M : ModuleCat.{v} R) [Module.Finite R M] :
    IsModulePseudoCoherentFrom (R := R) M (-(n : ℤ)) := by
  refine modulePseudoCoherentFrom_neg_natCast (Q := fun N => Module.Finite R N)
    (fun _ h => h) ?_ n M inferInstance
  intro _ N p _ hN _
  have := hN
  exact finite_of_mono (kernel.ι p)

/-- Over a Noetherian ring, a module is pseudo-coherent exactly when it is finite. -/
@[sga "6 I 5.0" "more general"]
private theorem modulePseudoCoherent_iff_finite {R : Type u} [Ring R] [IsNoetherianRing R]
    [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M] :
    IsModulePseudoCoherent (R := R) M ↔ Module.Finite R M := by
  constructor
  · intro h
    exact (modulePseudoCoherent_iff_finiteness_and_resolutions_of_small (R := R) M).1.1
      ((pseudoCoherent_iff_all ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R M))).1 h 0)
  · intro hM
    have := hM
    refine (pseudoCoherent_iff_all ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R M))).2 fun m => ?_
    exact IsPseudoCoherentFrom.mono
      (modulePseudoCoherentFrom_neg_natCast_of_finite (-m).toNat (ModuleCat.of R M)) (by omega)

/-- Over a Noetherian ring, pseudo-coherence from degree `n` means bounded-above cohomology which
is finite in degrees at least `n`. -/
private theorem pseudoCoherentFrom_iff_boundedAbove_finite_homology_of_noetherian
    {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R]
    (K : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) :
    IsPseudoCoherentFrom K n ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
      ∀ i : ℤ, n ≤ i →
        Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K) := by
  constructor
  · rintro ⟨E, hE, α, hiso, hepi⟩
    obtain ⟨b, _⟩ := hE.upperBound
    refine ⟨⟨max b n, ?_⟩, ?_⟩
    · intro i hi
      have := hiso i (lt_of_le_of_lt (le_max_right _ _) hi)
      have hEi : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj
          (DerivedCategory.Q.obj E)) :=
        DerivedCategory.isZero_of_isLE _ b i (lt_of_le_of_lt (le_max_left _ _) hi)
      exact hEi.of_iso (asIso ((DerivedCategory.homologyFunctor
        (ModuleCat.{v} R) i).map α)).symm
    · intro i hi
      have := finite_homology_of_isBoundedFiniteFree E hE i
      rcases hi.eq_or_lt with rfl | hi
      · exact finite_of_epi ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) n).map α)
      · have := hiso i hi
        exact Module.Finite.equiv
          (asIso ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).map α)).toLinearEquiv
  · rintro ⟨hbounded, hfinite⟩
    refine pseudoCoherentFrom_of_forall_le K hbounded n fun i hi => ?_
    have hp := (modulePseudoCoherent_iff_finite (R := R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)).2 (hfinite i hi)
    exact (pseudoCoherent_iff_all
      ((DerivedCategory.singleFunctor (ModuleCat.{v} R) 0).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K))).1 hp (n - i)

/-- **Stacks 066E.** Over a Noetherian ring, pseudo-coherence from degree `m` means
bounded-above finite homology in degrees at least `m`; pseudo-coherence means bounded-above
finite homology in all degrees; and pseudo-coherence of a module is equivalent to its
finiteness. -/
@[stacks 066E]
theorem pseudoCoherent_iff_boundedAbove_finite_homology
    {R : Type u} [Ring R] [IsNoetherianRing R] [Small.{v} R]
    (K : DerivedCategory (ModuleCat.{v} R)) (m : ℤ)
    (M : Type v) [AddCommGroup M] [Module R M] :
    (IsPseudoCoherentFrom K m ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
      ∀ i : ℤ, m ≤ i →
        Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
    (IsPseudoCoherent K ↔
      (∃ b : ℤ, ∀ i : ℤ, b < i →
        IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
      ∀ i : ℤ,
        Module.Finite R ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) ∧
    (IsModulePseudoCoherent (R := R) M ↔ Module.Finite R M) := by
  have hfrom := pseudoCoherentFrom_iff_boundedAbove_finite_homology_of_noetherian K
  refine ⟨hfrom m, ?_, modulePseudoCoherent_iff_finite (R := R) M⟩
  constructor
  · intro hK
    have hall := (pseudoCoherent_iff_all K).1 hK
    obtain ⟨E, hE, ⟨e⟩⟩ := hK
    obtain ⟨b, _⟩ := hE.upperBound
    refine ⟨⟨b, ?_⟩, fun i ↦ ((hfrom i).mp (hall i)).2 i le_rfl⟩
    intro i hi
    exact (DerivedCategory.isZero_of_isLE _ b i hi).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).mapIso e).symm
  · rintro ⟨hbounded, hfinite⟩
    exact (pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove_cohomology
      K hbounded).2 (fun i ↦ (modulePseudoCoherent_iff_finite
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)).2 (hfinite i))

end DCAG.PseudoCoherence
