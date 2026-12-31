/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/ProjectiveAdicCompletionInjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.CommutativeAlgebra.Depth.FlatFibreAssociatedPrime
public import Preliminaries.CommutativeAlgebra.Flat.TensorProductFiniteness
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatTensorProduct
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Noetherian.ArtinRees
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Universally injective maps to an adic completion

Let $R → S$ be a map of Noetherian rings, let $I$ be an ideal of $R$ and let $N$ be a finite
$S$-module. The map from $N$ to its $I$-adic completion is universally injective over $R$ if
$IS + \mathfrak q$ is proper for all associated primes $\mathfrak q$ of the modules $N ⊗_R Q$. If
$N$ is flat over $R$, the associated primes of the fibres $N ⊗_R κ(\mathfrak p)$ suffice.

## Main results

* `AdicCompletion.universallyInjective_of_associatedPrimes`: the criterion with the modules
  $N ⊗_R Q$
* `AdicCompletion.universallyInjective_of_flat_of_fibre_associatedPrimes`: the criterion with the
  fibres

## References

* [Stacks Project, Tag 05DL](https://stacks.math.columbia.edu/tag/05DL)
* [Stacks Project, Tag 05DM](https://stacks.math.columbia.edu/tag/05DM)
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace AdicCompletion

/-- For a module `M` over an `R`-algebra `S`, the kernel of the map to the `I`-adic completion is
contained in the intersection of the submodules `(IS)ⁿ M`. -/
private theorem mem_krullIntersection_of_mem_ker_of {R : Type u} [CommRing R] {I : Ideal R}
    {S : Type v} [CommRing S] [Algebra R S] {M : Type w} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] {x : M}
    (hx : x ∈ LinearMap.ker (AdicCompletion.of I M)) :
    x ∈ krullIntersection M (I.map (algebraMap R S)) := by
  rw [krullIntersection, Submodule.mem_iInf]
  intro n
  have hv := congrArg (fun z : AdicCompletion I M ↦ z.val n) (LinearMap.mem_ker.mp hx)
  simp only [AdicCompletion.of_apply] at hv
  have hn : x ∈ I ^ n • (⊤ : Submodule R M) := (Submodule.Quotient.mk_eq_zero _).mp hv
  have hrestrict : I ^ n • (⊤ : Submodule R M) =
      (I.map (algebraMap R S) ^ n • (⊤ : Submodule S M)).restrictScalars R := by
    simpa [← Ideal.map_pow] using
      (Ideal.smul_restrictScalars (I := I ^ n) (N := (⊤ : Submodule S M))).symm
  rwa [hrestrict] at hn

/-- Let `M` be a finite module over a Noetherian ring and let `p` be a prime with `J + p` proper.
The intersection of the submodules `Jⁿ M` vanishes in the localization at `p`. -/
private theorem mkLinearMap_eq_zero_of_mem_krullIntersection {S : Type v} [CommRing S]
    [IsNoetherianRing S] {M : Type w} [AddCommGroup M] [Module S M] [Module.Finite S M]
    {J p : Ideal S}
    [hp : p.IsPrime] (h : J ⊔ p ≠ ⊤) {x : M} (hx : x ∈ krullIntersection M J) :
    LocalizedModule.mkLinearMap p.primeCompl M x = 0 := by
  obtain ⟨q, hqmax, hpq⟩ := Ideal.exists_le_maximal (J ⊔ p) h
  have : q.IsPrime := hqmax.isPrime
  obtain ⟨f, hfq, hloc⟩ :=
    exists_notMem_localized_krullIntersection_eq_bot (M := M) J q (le_sup_left.trans hpq)
  have hmem : LocalizedModule.mkLinearMap (Submonoid.powers f) M x ∈
      (krullIntersection M J).localized (Submonoid.powers f) :=
    (Submodule.mem_localized' ..).mpr ⟨x, hx, 1, by simp⟩
  rw [hloc, Submodule.mem_bot] at hmem
  obtain ⟨r, hrpow, hr⟩ := LocalizedModule.mem_ker_mkLinearMap_iff.mp (LinearMap.mem_ker.mpr hmem)
  refine LinearMap.mem_ker.mp
    (LocalizedModule.mem_ker_mkLinearMap_iff.mpr ⟨r, fun hrp ↦ ?_, hr⟩)
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff r f).mp hrpow
  exact hfq (le_sup_right.trans hpq (hp.mem_of_pow_mem n (hn ▸ hrp)))

/-- Let `M` be a finite module over a Noetherian `R`-algebra `S`. If `IS + q` is proper for every
associated prime `q` of `M`, then the map to the `I`-adic completion is injective. -/
private theorem injective_of_associatedPrimes {R : Type u} [CommRing R] (I : Ideal R)
    {S : Type v} [CommRing S] [Algebra R S] {M : Type w} [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [IsNoetherianRing S] [Module.Finite S M]
    (h : ∀ q : Ideal S, IsStrictlyAssociatedPrime S M q → I.map (algebraMap R S) ⊔ q ≠ ⊤) :
    Function.Injective (AdicCompletion.of I M) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ toPiLocalizedModuleAssociatedPrimes_injective
    S M ?_
  suffices toPiLocalizedModuleAssociatedPrimes S M x = 0 by simpa using this
  ext p
  have hp := (DCAG.Depth.isAssociatedPrimeStacks_iff_mem_associatedPrimes _).mpr p.2
  have : p.1.IsPrime := hp.1
  simpa [toPiLocalizedModuleAssociatedPrimes] using mkLinearMap_eq_zero_of_mem_krullIntersection
    (h p.1 hp)
    (mem_krullIntersection_of_mem_ker_of hx)

/-- If an element of `N ⊗ Q` comes from `N ⊗ K₁` and `K₁ ≤ K₂`, then it comes from `N ⊗ K₂`. -/
private theorem range_lTensor_subtype_mono {R : Type u} [CommRing R] {N Q : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] {K₁ K₂ : Submodule R Q}
    (hK : K₁ ≤ K₂) {x : N ⊗[R] Q} (hx : x ∈ LinearMap.range (K₁.subtype.lTensor N)) :
    x ∈ LinearMap.range (K₂.subtype.lTensor N) := by
  rw [← Submodule.subtype_comp_inclusion _ _ hK, LinearMap.lTensor_comp] at hx
  exact LinearMap.range_comp_le_range _ _ hx

/-- An element of `N ⊗ Q` that comes from `N ⊗ K` comes from `N ⊗ K'` for a finitely generated
submodule `K'` of `K`. -/
private theorem exists_fg_le_of_mem_range_lTensor {R : Type u} [CommRing R] {N Q : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] (K : Submodule R Q)
    {x : N ⊗[R] Q} (hx : x ∈ LinearMap.range (K.subtype.lTensor N)) :
    ∃ K' : Submodule R Q, K' ≤ K ∧ K'.FG ∧
      x ∈ LinearMap.range (K'.subtype.lTensor N) := by
  obtain ⟨x, rfl⟩ := hx
  induction x using TensorProduct.inductionOn with
  | tmul m k =>
      refine ⟨Submodule.span R {(k : Q)}, ?_, Submodule.fg_span_singleton _, ?_⟩
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr k.2)
      · exact ⟨m ⊗ₜ ⟨k, Submodule.mem_span_singleton_self _⟩, by simp⟩
  | add x y hx hy =>
      obtain ⟨K₁, hK₁, hfg₁, h₁⟩ := hx
      obtain ⟨K₂, hK₂, hfg₂, h₂⟩ := hy
      refine ⟨K₁ ⊔ K₂, sup_le hK₁ hK₂, hfg₁.sup hfg₂, ?_⟩
      rw [map_add]
      exact add_mem (range_lTensor_subtype_mono le_sup_left h₁)
        (range_lTensor_subtype_mono le_sup_right h₂)

/-- `TensorProduct.comm` intertwines `lTensor` and `rTensor`. -/
private theorem comm_lTensor {R : Type u} [CommRing R] {N P Q : Type*} [AddCommGroup N]
    [Module R N] [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] (g : P →ₗ[R] Q)
    (x : N ⊗[R] P) :
    TensorProduct.comm R N Q (g.lTensor N x) = g.rTensor N (TensorProduct.comm R N P x) := by
  induction x using TensorProduct.inductionOn with
  | tmul n p => simp
  | add x y hx hy => simp [hx, hy]

/-- `lTensor` and `rTensor` in the two factors of a tensor product commute. -/
private theorem lTensor_rTensor_comm {R : Type u} [CommRing R] {M N P Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup Q] [Module R Q] (f : M →ₗ[R] N) (g : P →ₗ[R] Q) (x : M ⊗[R] P) :
    g.lTensor N (f.rTensor P x) = f.rTensor Q (g.lTensor M x) := by
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
    LinearMap.lTensor_comp_rTensor]

/-- Let `Q₀` be a finitely generated submodule of `Q`. Two elements of `N ⊗ Q₀` with the same image
in `N ⊗ Q` have the same image in `N ⊗ Q₁` for some finitely generated `Q₁` containing `Q₀`. -/
private theorem exists_fg_lTensor_inclusion_eq {R : Type u} [CommRing R] {N Q : Type*}
    [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q] {Q₀ : Submodule R Q}
    (h₀ : Q₀.FG) {x y : N ⊗[R] Q₀} (hxy : Q₀.subtype.lTensor N x = Q₀.subtype.lTensor N y) :
    ∃ Q₁ : Submodule R Q, Q₁.FG ∧ ∃ h : Q₀ ≤ Q₁,
      (Submodule.inclusion h).lTensor N x = (Submodule.inclusion h).lTensor N y := by
  obtain ⟨Q₁, hfg, hle, heq⟩ := h₀.exists_rTensor_fg_inclusion_eq (M := N)
    (x := TensorProduct.comm R N Q₀ x) (y := TensorProduct.comm R N Q₀ y)
    (by rw [← comm_lTensor, ← comm_lTensor, hxy])
  refine ⟨Q₁, hfg, hle, (TensorProduct.comm R N Q₁).injective ?_⟩
  rw [comm_lTensor, comm_lTensor, heq]

/-- If `f ⊗ id_Q` is injective for all finite modules `Q`, then it is injective for all modules `Q`.
-/
private theorem injective_rTensor_of_finite_test {R : Type u} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N)
    (hfinite : ∀ (Q : Type w) [AddCommGroup Q] [Module R Q] [Module.Finite R Q],
      Function.Injective (f.rTensor Q))
    (Q : Type w) [AddCommGroup Q] [Module R Q] : Function.Injective (f.rTensor Q) := by
  classical
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => ?_)
  have htop : Function.Surjective ((⊤ : Submodule R Q).subtype) := fun q => ⟨⟨q, trivial⟩, rfl⟩
  obtain ⟨Q₀, -, hQ₀fg, z₀, hz₀⟩ :=
    exists_fg_le_of_mem_range_lTensor (N := M) (Q := Q) (⊤ : Submodule R Q) (x := z)
      (LinearMap.mem_range.mpr (LinearMap.lTensor_surjective M htop z))
  have : Module.Finite R Q₀ := Module.Finite.iff_fg.mpr hQ₀fg
  obtain ⟨Q₁, hQ₁fg, hle, heq⟩ := exists_fg_lTensor_inclusion_eq (N := N) hQ₀fg
    (x := f.rTensor Q₀ z₀) (y := 0) (by rw [_root_.map_zero, lTensor_rTensor_comm, hz₀, hz])
  have : Module.Finite R Q₁ := Module.Finite.iff_fg.mpr hQ₁fg
  have h₁ : (Submodule.inclusion hle).lTensor M z₀ = 0 := by
    refine hfinite Q₁ ?_
    rw [← lTensor_rTensor_comm f (Submodule.inclusion hle), heq]
    simp
  rw [← hz₀, ← Submodule.subtype_comp_inclusion _ _ hle, LinearMap.lTensor_comp,
    LinearMap.comp_apply, h₁, _root_.map_zero]

/-- Let `S` be a Noetherian `R`-algebra, let `I` be an ideal of `R` and let `N` be a finite
`S`-module. If `IS + q` is proper for every finite `R`-module `Q` and every associated prime `q` of
`N ⊗[R] Q`, then the map from `N` to its `I`-adic completion is universally injective over `R`. -/
@[stacks 05DL]
theorem universallyInjective_of_associatedPrimes {R : Type u} [CommRing R] (I : Ideal R)
    {S : Type v} [CommRing S] [Algebra R S] {N : Type w} [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [IsNoetherianRing S] [Module.Finite S N]
    (h : ∀ (Q : Type w) [AddCommGroup Q] [Module R Q] [Module.Finite R Q] (q : Ideal S),
      IsStrictlyAssociatedPrime S (N ⊗[R] Q) q → I.map (algebraMap R S) ⊔ q ≠ ⊤) :
    UniversallyInjective (AdicCompletion.of I N) := by
  classical
  have hfinite : ∀ (Q : Type w) [AddCommGroup Q] [Module R Q] [Module.Finite R Q],
      Function.Injective ((AdicCompletion.of I N).rTensor Q) := by
    intro Q _ _ _
    have : Module.Finite S (N ⊗[R] Q) := Module.Finite.tensorProduct_right R S N Q
    have hOf : Function.Injective (AdicCompletion.of I (N ⊗[R] Q)) :=
      injective_of_associatedPrimes I fun q hq => h Q q hq
    have hcomp : adicCompletionTensorMap I N Q ∘ₗ (AdicCompletion.of I N).rTensor Q =
        AdicCompletion.of I (N ⊗[R] Q) := by
      refine LinearMap.ext fun z => ?_
      induction z using TensorProduct.inductionOn with
      | tmul n q => simp [adicCompletionTensorMap_tmul, AdicCompletion.map_of]
      | add z₁ z₂ hz₁ hz₂ => rw [map_add, map_add, hz₁, hz₂]
    exact fun x y hxy => (hcomp ▸ hOf) (congrArg (adicCompletionTensorMap I N Q) hxy)
  exact fun Q _ _ => injective_rTensor_of_finite_test (AdicCompletion.of I N) hfinite Q

/-- Let `N` be flat over `R`. If `IS + q` is proper for the associated primes `q` of the fibres
`N ⊗[R] κ(p)`, then it is proper for the associated primes of the modules `N ⊗[R] Q`. -/
private theorem proper_of_fibre_associatedPrimes {R S N : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    [IsNoetherianRing R] [IsNoetherianRing S] [Module.Flat R N] (I : Ideal R)
    (h : ∀ q : PrimeSpectrum S, q.asIdeal ∈ associatedPrimes S
        (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) →
      I.map (algebraMap R S) ⊔ q.asIdeal ≠ ⊤) :
    ∀ (Q : Type*) [AddCommGroup Q] [Module R Q] (q : Ideal S),
      IsStrictlyAssociatedPrime S (N ⊗[R] Q) q → I.map (algebraMap R S) ⊔ q ≠ ⊤ := by
  intro Q _ _ q hq
  have hqa : q ∈ associatedPrimes S (N ⊗[R] Q) :=
    (DCAG.Depth.isAssociatedPrimeStacks_iff_mem_associatedPrimes _).mp hq
  let qs : PrimeSpectrum S := ⟨q, (AssociatedPrimes.mem_iff.mp hqa).1⟩
  have hq' : qs ∈ (⋃ p ∈ {p : PrimeSpectrum R | p.asIdeal ∈ associatedPrimes R Q},
      PrimeSpectrum.comap (algebraMap S (S ⊗[R] p.asIdeal.ResidueField)) ''
        {Q' | Q'.asIdeal ∈ associatedPrimes (S ⊗[R] p.asIdeal.ResidueField)
          ((S ⊗[R] p.asIdeal.ResidueField) ⊗[S] N)}) := by
    rw [← (associatedPrimes.tensorProduct_of_flat_fiberRing
      (R := R) (S := S) (M := Q) (N := N)).2 inferInstance]
    exact hqa
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hq'
  obtain ⟨p, -, Qp, hQp, hqs⟩ := hq'
  have hcontract : PrimeSpectrum.comap (algebraMap R S) qs = p := PrimeSpectrum.ext <| by
    rw [← hqs]
    exact DCAG.AssociatedPrimes.FibreRings.comap_comap_algebraMap_fibre p.asIdeal Qp.asIdeal
  have hfibre : qs.asIdeal ∈ associatedPrimes S
      (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) qs).asIdeal.ResidueField) := by
    subst hcontract
    change qs ∈ {q : PrimeSpectrum S | q.asIdeal ∈ associatedPrimes S
      (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField)}
    rw [(Module.relativeAssassin_comparison R S N rfl rfl rfl rfl rfl rfl).1]
    exact ⟨Qp, hQp, hqs⟩
  simpa [qs] using h qs hfibre

/-- Let `R → S` be a map of Noetherian rings, let `I` be an ideal of `R` and let `N` be a finite
`S`-module that is flat over `R`. If `IS + q` is proper for every prime `q` of `S` that is an
associated prime of the fibre `N ⊗[R] κ(p)` over `p = R ∩ q`, then the map from `N` to its `I`-adic
completion is universally injective over `R`. -/
@[stacks 05DM]
theorem universallyInjective_of_flat_of_fibre_associatedPrimes {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) (N : Type w) [AddCommGroup N]
    [Module S N] [Module R N] [IsScalarTower R S N] [IsNoetherianRing R] [IsNoetherianRing S]
    [Module.Finite S N] [Module.Flat R N]
    (h : ∀ q : PrimeSpectrum S, q.asIdeal ∈ associatedPrimes S
        (N ⊗[R] (PrimeSpectrum.comap (algebraMap R S) q).asIdeal.ResidueField) →
      I.map (algebraMap R S) ⊔ q.asIdeal ≠ ⊤) :
    UniversallyInjective (AdicCompletion.of I N) :=
  universallyInjective_of_associatedPrimes I
    fun Q _ _ _ => proper_of_fibre_associatedPrimes I h Q

end AdicCompletion

end
