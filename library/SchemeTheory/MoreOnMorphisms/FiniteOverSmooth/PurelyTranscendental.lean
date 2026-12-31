/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/PurelyTranscendental.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial
public import Preliminaries.Fields.AlgebraicClosure
public import Preliminaries.Fields.PurelyTranscendental

/-!
# A field is algebraically closed in a purely transcendental extension

An element of a field of rational functions over `k` which is algebraic over `k` lies in `k`: the
extension that it generates does not change the degree over the field of rational functions.

## Main results

* `IsAlgClosedIn.of_purelyTranscendental`
* `PurelyTranscendental.of_ringEquiv_square`: pure transcendence is invariant under isomorphisms of
  extensions with varying base field.

## References

* [Stacks Project, Definition 9.26.9 (Tag 037I)](https://stacks.math.columbia.edu/tag/037I)
* [Stacks Project, Definition 9.26.1 (Tag 030E)](https://stacks.math.columbia.edu/tag/030E)
* [Stacks Project, Lemma 9.26.10 (Tag 0G1M)](https://stacks.math.columbia.edu/tag/0G1M)
-/

@[expose] public section

open IntermediateField

universe u

/-- The rational function field over a finite subextension of a rational function field is finite
over the rational function field of the base. -/
private theorem finite_mvRatFunc_of_finite (k L σ : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] :
    let : Algebra (MvRatFunc σ k) (MvRatFunc σ L) := MvRatFunc.algebra k L σ
    Module.Finite (MvRatFunc σ k) (MvRatFunc σ L) := by
  let : Algebra (MvRatFunc σ k) (MvRatFunc σ L) := MvRatFunc.algebra k L σ
  exact (MvRatFunc.finite_iff k L σ).mpr inferInstance

/-- The variables of `MvRatFunc σ k` are algebraically independent over `k`. -/
theorem MvRatFunc.algebraicIndependent_algebraMap_X (k σ : Type u) [Field k] :
    AlgebraicIndependent k
      (fun i : σ ↦ algebraMap (MvPolynomial σ k) (MvRatFunc σ k) (MvPolynomial.X i)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  have heval : MvPolynomial.aeval (fun i : σ ↦ algebraMap (MvPolynomial σ k) (MvRatFunc σ k)
      (MvPolynomial.X i)) = IsScalarTower.toAlgHom k (MvPolynomial σ k) (MvRatFunc σ k) := by
    ext i
    simp
  rw [heval]
  exact IsFractionRing.injective (MvPolynomial σ k) (MvRatFunc σ k)

/-- The variables of `MvRatFunc σ k` stay algebraically independent over a finite subextension
`L`. -/
private theorem injective_eval₂Hom_X (k : Type u) [Field k] (σ : Type u)
    (L : IntermediateField k (MvRatFunc σ k)) [FiniteDimensional k L] :
    Function.Injective (MvPolynomial.eval₂Hom (algebraMap L (MvRatFunc σ k))
      fun i ↦ algebraMap (MvPolynomial σ k) (MvRatFunc σ k) (.X i)) :=
  algebraicIndependent_iff_injective_aeval.mp
    ((MvRatFunc.algebraicIndependent_algebraMap_X k σ).extendScalars L)

/-- For a finite subextension `L` of `MvRatFunc σ k`, the variables stay algebraically independent
over `L` and generate, so `MvRatFunc σ L` is `MvRatFunc σ k` itself. -/
private theorem exists_mvRatFunc_equiv (k : Type u) [Field k] (σ : Type u)
    (L : IntermediateField k (MvRatFunc σ k)) [FiniteDimensional k L] :
    let : Algebra (MvRatFunc σ k) (MvRatFunc σ L) := MvRatFunc.algebra k L σ
    Nonempty (MvRatFunc σ L ≃ₐ[MvRatFunc σ k] MvRatFunc σ k) := by
  let M := MvRatFunc σ k
  let M' := MvRatFunc σ L
  let : Algebra M M' := MvRatFunc.algebra k L σ
  let j₀ : M' →+* M := IsFractionRing.lift (injective_eval₂Hom_X k σ L)
  have hj₀ (p : MvPolynomial σ k) : j₀ (algebraMap M M' (algebraMap (MvPolynomial σ k) M p)) =
      MvPolynomial.eval₂Hom (algebraMap L M) (fun i ↦ algebraMap (MvPolynomial σ k) M (.X i))
        (MvPolynomial.map (algebraMap k L) p) := by
    have : algebraMap M M' (algebraMap (MvPolynomial σ k) M p) =
        algebraMap (MvPolynomial σ L) M' (MvPolynomial.map (algebraMap k L) p) := by
      simp [M, M']
    rw [this]
    exact IsFractionRing.lift_algebraMap _ _
  have hbase : j₀.comp (algebraMap M M') = RingHom.id M := by
    apply MvRatFunc.ext_ringHom
    · ext a
      have := hj₀ (.C a)
      rw [MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C] at this
      exact this.trans (IsScalarTower.algebraMap_apply k L M a).symm
    · intro i
      simpa using hj₀ (.X i)
  let j : M' →ₐ[M] M := { j₀ with commutes' := RingHom.congr_fun hbase }
  exact ⟨AlgEquiv.ofBijective j ⟨j.injective, fun m ↦ ⟨algebraMap M M' m, j.commutes m⟩⟩⟩

/-- A finite subextension of a rational function field is trivial. -/
private theorem finrank_intermediateField_mvRatFunc_eq_one (k : Type u) [Field k] (σ : Type u)
    (L : IntermediateField k (MvRatFunc σ k)) [FiniteDimensional k L] :
    Module.finrank k L = 1 := by
  let M := MvRatFunc σ k
  let M' := MvRatFunc σ L
  let : Algebra M M' := MvRatFunc.algebra k L σ
  obtain ⟨e⟩ := exists_mvRatFunc_equiv k σ L
  have hfin : Module.Finite M M' := finite_mvRatFunc_of_finite k L σ
  have hrank : Module.rank M M' = Cardinal.lift.{u} (Module.rank k L) :=
    Algebra.IsAlgebraic.rank_fractionRing_mvPolynomial (R := k) (S := L) σ
  have hcast : (Module.finrank M M' : Cardinal) = Module.finrank k L := by
    apply Cardinal.lift_injective.{u}
    simpa only [← Module.finrank_eq_rank, Cardinal.lift_natCast] using hrank
  calc
    Module.finrank k L = Module.finrank M M' := by exact_mod_cast hcast.symm
    _ = Module.finrank M M := e.toLinearEquiv.finrank_eq
    _ = 1 := Module.finrank_self M

/-- A field is algebraically closed in the rational function field over it. -/
private theorem isAlgClosedIn_mvRatFunc (k : Type u) [Field k] (σ : Type u) :
    IsAlgClosedIn k (MvRatFunc σ k) := by
  rw [IsAlgClosedIn, eq_bot_iff]
  intro z hz
  rw [mem_algebraicClosure_iff] at hz
  let M := MvRatFunc σ k
  let L : IntermediateField k M := IntermediateField.adjoin k ({z} : Set M)
  have : FiniteDimensional k L := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  exact (IntermediateField.finrank_eq_one_iff.mp
    (finrank_intermediateField_mvRatFunc_eq_one k σ L)) ▸
      (subset_adjoin k ({z} : Set M) (Set.mem_singleton z) : z ∈ L)

/-- A field is algebraically closed in every purely transcendental extension of it. -/
theorem IsAlgClosedIn.of_purelyTranscendental (k K : Type u) [Field k] [Field K] [Algebra k K]
    [PurelyTranscendental k K] : IsAlgClosedIn k K := by
  obtain ⟨σ, ⟨e⟩⟩ := PurelyTranscendental.exists_algEquiv_mvRatFunc k K
  have h := isAlgClosedIn_mvRatFunc k σ
  rw [IsAlgClosedIn] at h ⊢
  rw [← algebraicClosure.map_eq_of_algEquiv e, h]
  exact IntermediateField.map_bot _

/-- Pure transcendence transports along a commutative square of ring isomorphisms. -/
theorem PurelyTranscendental.of_ringEquiv_square {k K k' K' : Type*} [Field k] [Field K]
    [Field k'] [Field K'] [Algebra k K] [Algebra k' K'] (e : k ≃+* k') (E : K ≃+* K')
    (hc : (algebraMap k' K').comp e.toRingHom = E.toRingHom.comp (algebraMap k K))
    [PurelyTranscendental k K] : PurelyTranscendental k' K' := by
  obtain ⟨s, ⟨ψ⟩⟩ := PurelyTranscendental.exists_algEquiv_mvRatFunc k K
  let μ : MvRatFunc s k' ≃+* MvRatFunc s k :=
    IsFractionRing.ringEquivOfRingEquiv (MvPolynomial.mapEquiv s e.symm)
  refine (AlgEquiv.ofRingEquiv (f := μ.trans (ψ.toRingEquiv.trans E)) fun a ↦
    ?_).purelyTranscendental
  have h : μ (algebraMap k' (MvRatFunc s k') a) = algebraMap k (MvRatFunc s k) (e.symm a) := by
    rw [IsScalarTower.algebraMap_apply k' (MvPolynomial s k') (MvRatFunc s k'),
      IsFractionRing.ringEquivOfRingEquiv_algebraMap,
      IsScalarTower.algebraMap_apply k (MvPolynomial s k) (MvRatFunc s k)]
    congr 1
    simp [MvPolynomial.algebraMap_eq]
  change E (ψ (μ (algebraMap k' (MvRatFunc s k') a))) = _
  rw [h, ψ.commutes]
  exact (RingHom.congr_fun hc (e.symm a)).symm.trans (congrArg _ (e.apply_symm_apply a))
