/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/MinimalPrimeNonvanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtCompletionComparison
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtSupportBound
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedZeroDimensional
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable

/-!
# Cohomology of a dualizing complex at a minimal prime

Let `p` be a minimal prime of a Noetherian ring `A` with a dualizing complex `K`.  Then `H^i(K)_p`
is nonzero for exactly one `i`.  If `A` is local, `K` normalized and `dim(A/p) = e`, it is `i = -e`.

## Main definitions

* `Dualizing.homologyDerivedExtensionScalarsIso`: the cohomology of the localization of `K` is the
  localization of the cohomology.

## Main results

* `Dualizing.nontrivial_localized_homology_iff_eq_neg_dimension`: the normalized case,
  [Stacks, Tag 0A7V].
* `Dualizing.existsUnique_nontrivial_localized_homology`: the general case, [Stacks, Tag 0A7X].

## Implementation notes

`Nontrivial (LocalizedModule p.primeCompl _)` is by definition membership of `p` in
`Module.support`.

## References

* [Stacks Project, Tag 0A7V](https://stacks.math.columbia.edu/tag/0A7V)
* [Stacks Project, Tag 0A7X](https://stacks.math.columbia.edu/tag/0A7X)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated Triangulated

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-! ### A free rank-one module corepresents cohomology -/

/-- `Hom_A(A, M)` is `M`, with `A` lifted to the universe of `M`. -/
private noncomputable def homFromUliftRing {A : Type u} [CommRing A]
    (M : ModuleCat.{max v u} A) :
    (ModuleCat.of A (ULift.{v} A) ⟶ M) ≃ₗ[A] M :=
  (ModuleCat.homLinearEquiv (S := A)).trans
    ((LinearEquiv.arrowCongr (ULift.moduleEquiv (R := A) (M := A)) (LinearEquiv.refl A M)).trans
      (LinearMap.ringLmapEquivSelf A A M))

/-- `Ext^i_A(A, K)` is the cohomology of `K` in degree `i`, with `A` lifted to the universe of the
modules. -/
private noncomputable def extFromUliftRing {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (i : ℤ) :
    DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A (ULift.{v} A))) K i ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K) :=
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A (ULift.{v} A))
      ((CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) i).obj K) 0 A).trans
    ((homFromUliftRing _).trans
      ((DCAG.DerivedHom.ExtComparison.homologyShiftNatIso.{u, v} A i).app K).toLinearEquiv)

/-! ### Dimension of the support -/

/-- If `p` lies in the support of `N`, the support has dimension at least `dim(A/p)`. -/
private lemma ringKrullDim_quotient_le_supportDim {A : Type u} [CommRing A]
    {N : Type*} [AddCommGroup N] [Module A N] {p : PrimeSpectrum A}
    (hp : p ∈ Module.support A N) :
    ringKrullDim (A ⧸ p.asIdeal) ≤ Module.supportDim A N := by
  have hsub : Set.Ici p ⊆ Module.support A N := fun _ hq ↦ Module.mem_support_mono hq hp
  rw [ringKrullDim_quotient,
    show PrimeSpectrum.zeroLocus (R := A) (p.asIdeal : Set A) = Set.Ici p from rfl]
  exact Order.krullDim_le_of_strictMono
    (fun q : Set.Ici p ↦ (⟨q.1, hsub q.2⟩ : Module.support A N)) (fun _ _ h ↦ h)

/-- The support of `H^i(K)` has dimension at most `-i` ([Stacks, Tag 0A7U]). -/
private lemma supportDim_homology_le {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (i : ℤ) :
    Module.supportDim A ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K) ≤
      if i ≤ 0 then (((Int.toNat (-i) : ℕ) : ℕ∞) : WithBot ℕ∞) else ⊥ := by
  have : Module.Finite A (ULift.{v} A) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := A)).symm
  have h := supportDim_ext_le_neg_degree K (ULift.{v} A) hK i
  rwa [Module.supportDim_eq_of_equiv (extFromUliftRing K i)] at h

/-- If `p` is in the support of `H^i(K)` then `i ≤ -e`, where `e = dim(A/p)`. -/
private lemma le_neg_of_mem_support_homology {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (p : PrimeSpectrum A) (e : ℕ)
    (hdim : ringKrullDim (A ⧸ p.asIdeal) = (e : WithBot ℕ∞)) (i : ℤ)
    (hp : p ∈ Module.support A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K)) :
    i ≤ -(e : ℤ) := by
  have hle := le_trans (hdim ▸ ringKrullDim_quotient_le_supportDim hp)
    (supportDim_homology_le K hK i)
  split_ifs at hle with hi
  · have hnat : (e : ℕ∞) ≤ ((Int.toNat (-i) : ℕ) : ℕ∞) := by exact_mod_cast hle
    have : e ≤ Int.toNat (-i) := by exact_mod_cast hnat
    lia
  · exact absurd (le_bot_iff.mp hle) (by simp)

/-! ### A power of the prime is killed by an element outside it -/

/-- At a minimal prime `p` of a Noetherian ring, an element outside `p` kills a positive power of
`p`. -/
private lemma exists_smul_pow_eq_zero {A : Type u} [CommRing A] [IsNoetherianRing A]
    (p : PrimeSpectrum A) (hp : IsMinimalPrime p.asIdeal) :
    ∃ (n : ℕ) (s : A), 0 < n ∧ s ∉ p.asIdeal ∧ ∀ x ∈ p.asIdeal ^ n, s * x = 0 := by
  have hpp : p.asIdeal.IsPrime := p.isPrime
  have hheight : p.asIdeal.height = 0 :=
    Ideal.height_eq_zero_iff.mpr (by simpa [minimalPrimes] using hp)
  have hdim : ringKrullDim (Localization.AtPrime p.asIdeal) = 0 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p.asIdeal (Localization.AtPrime p.asIdeal),
      hheight]
    rfl
  have hart : IsArtinianRing (Localization.AtPrime p.asIdeal) :=
    isArtinianRing_iff_krullDimLE_zero.mpr (Ring.krullDimLE_iff.mpr (by simp [hdim]))
  obtain ⟨m, hm⟩ :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal (Localization.AtPrime p.asIdeal)).mp hart
  have hsupp : p ∉ Module.support A ↥(p.asIdeal ^ (m + 1)) := by
    rw [Module.notMem_support_iff']
    rintro ⟨x, hx⟩
    have hx0 : algebraMap A (Localization.AtPrime p.asIdeal) x = 0 := by
      have h := Ideal.mem_map_of_mem (algebraMap A (Localization.AtPrime p.asIdeal)) hx
      rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal, pow_succ, hm,
        zero_mul] at h
      simpa using h
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff p.asIdeal.primeCompl _ x).mp hx0
    exact ⟨c.1, c.2, Subtype.ext hc⟩
  rw [Module.mem_support_iff_of_finite] at hsupp
  obtain ⟨s, hs, hsp⟩ := IsConcreteLE.not_le_iff_exists.mp hsupp
  exact ⟨m + 1, s, by lia, hsp,
    fun x hx ↦ congrArg Subtype.val (Module.mem_annihilator.mp hs ⟨x, hx⟩)⟩

/-! ### Scalar actions -/

/-- Composition with `s • 𝟙` is multiplication by `s`. -/
private lemma smul_id_comp {A : Type u} [CommRing A] {C : Type*} [Category C] [Preadditive C]
    [Linear A C] {X Y : C} (s : A) (f : X ⟶ Y) : (s • 𝟙 X) ≫ f = s • f := by
  simp

/-- An element that kills a module kills every isomorphic module. -/
private lemma smul_eq_zero_of_linearEquiv {A : Type u} [CommRing A] {M N : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (s : A)
    (h : ∀ x : M, s • x = 0) (y : N) : s • y = 0 := by
  rw [← e.apply_symm_apply y, ← map_smul, h, map_zero]

/-- Every element kills a cohomology module that vanishes. -/
private lemma smul_homology_eq_zero_of_isZero {A : Type u} [CommRing A] (s : A)
    {X : DerivedCategory (ModuleCat.{max v u} A)} {j : ℤ}
    (hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj X))
    (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj X) : s • m = 0 := by
  have := ModuleCat.isZero_iff_subsingleton.mp hz
  exact Subsingleton.elim _ _

/-- The quotient by a positive power of `p` has support of dimension `dim(A/p)`. -/
private lemma supportDim_ulift_quotient_pow {A : Type u} [CommRing A] (p : PrimeSpectrum A)
    (e n : ℕ) (hn : 0 < n) (hdim : ringKrullDim (A ⧸ p.asIdeal) = (e : WithBot ℕ∞)) :
    Module.supportDim A (ULift.{v} (A ⧸ p.asIdeal ^ n)) = (e : WithBot ℕ∞) := by
  have hq : ringKrullDim (A ⧸ p.asIdeal ^ n) = ringKrullDim (A ⧸ p.asIdeal) := by
    rw [ringKrullDim_quotient, ringKrullDim_quotient,
      PrimeSpectrum.zeroLocus_pow p.asIdeal (by lia)]
  rw [Module.supportDim_eq_of_equiv (ULift.moduleEquiv (R := A) (M := A ⧸ p.asIdeal ^ n)),
    Module.supportDim_quotient_eq_ringKrullDim, hq, hdim]

/-! ### Vanishing below the dimension -/

/-- The quotient map `A → A / I`, lifted to the universe of the modules. -/
private noncomputable def uliftMkQ {A : Type u} [CommRing A] (I : Ideal A) :
    ModuleCat.of A (ULift.{v} A) ⟶ ModuleCat.of A (ULift.{v} (A ⧸ I)) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ I.mkQ ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- The map `A / I → A` induced by multiplication by an element `s` with `s I = 0`. -/
private noncomputable def uliftLiftQ {A : Type u} [CommRing A] (I : Ideal A) (s : A)
    (hs : I ≤ LinearMap.ker (LinearMap.lsmul A A s)) :
    ModuleCat.of A (ULift.{v} (A ⧸ I)) ⟶ ModuleCat.of A (ULift.{v} A) :=
  ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    I.liftQ (LinearMap.lsmul A A s) hs ∘ₗ ULift.moduleEquiv.toLinearMap)

/-- Multiplication by an element `s` with `s I = 0` factors through `A / I`. -/
private lemma uliftMkQ_comp_uliftLiftQ {A : Type u} [CommRing A] (I : Ideal A) (s : A)
    (hs : I ≤ LinearMap.ker (LinearMap.lsmul A A s)) :
    uliftMkQ I ≫ uliftLiftQ I s hs = s • 𝟙 (ModuleCat.of A (ULift.{v} A)) :=
  ModuleCat.hom_ext <| LinearMap.ext fun y ↦
    ULift.ext (LinearMap.congr_fun (I.liftQ_mkQ _ hs) y.down)

/-- If `s I = 0` and `Ext^i(A/I, K)` vanishes, then `s` kills `Ext^i(A, K)`. -/
private lemma smul_extFromUliftRing_eq_zero {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (I : Ideal A) (s : A)
    (hs : ∀ x ∈ I, s * x = 0) (i : ℤ)
    (hsub : Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (ULift.{v} (A ⧸ I)))) K i))
    (x : DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (ULift.{v} A))) K i) :
    s • x = 0 := by
  have hker : I ≤ LinearMap.ker (LinearMap.lsmul A A s) := by
    intro y hy
    simpa [LinearMap.mem_ker] using hs y hy
  have hS : s • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (ULift.{v} A))) =
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (uliftMkQ.{u, v} I) ≫
        (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
          (uliftLiftQ.{u, v} I s hker) := by
    rw [← Functor.map_comp, uliftMkQ_comp_uliftLiftQ, Functor.map_smul,
      (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map_id]
  calc s • x = (s • 𝟙 _) ≫ x := (smul_id_comp s x).symm
    _ = (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map (uliftMkQ.{u, v} I) ≫
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
          (uliftLiftQ.{u, v} I s hker) ≫ x) := by
          rw [hS, Category.assoc]
    _ = 0 := by
        rw [Subsingleton.elim ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map
          (uliftLiftQ.{u, v} I s hker) ≫ x) 0, Limits.comp_zero]

/-- For `i < -e`, where `e = dim(A/p)`, the minimal prime `p` is not in the support of `H^i(K)`. -/
private lemma notMem_support_homology_of_lt {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (p : PrimeSpectrum A)
    (hp : IsMinimalPrime p.asIdeal) (e : ℕ)
    (hdim : ringKrullDim (A ⧸ p.asIdeal) = (e : WithBot ℕ∞)) (i : ℤ) (hi : i < -(e : ℤ)) :
    p ∉ Module.support A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K) := by
  obtain ⟨n, s, hn, hsp, hs⟩ := exists_smul_pow_eq_zero p hp
  have hntop : p.asIdeal ^ n ≠ ⊤ :=
    fun h ↦ p.isPrime.ne_top (top_le_iff.mp (h ▸ Ideal.pow_le_self (by lia)))
  have hNT : Nontrivial (ULift.{v} (A ⧸ p.asIdeal ^ n)) := by
    have := Ideal.Quotient.nontrivial_iff.mpr hntop
    infer_instance
  have hFin : Module.Finite A (ULift.{v} (A ⧸ p.asIdeal ^ n)) :=
    Module.Finite.equiv (ULift.moduleEquiv (R := A) (M := A ⧸ p.asIdeal ^ n)).symm
  have hBdim : Module.supportDim A (ULift.{v} (A ⧸ p.asIdeal ^ n)) = (e : WithBot ℕ∞) :=
    supportDim_ulift_quotient_pow p e n hn hdim
  have hsub : Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
        (ModuleCat.of A (ULift.{v} (A ⧸ p.asIdeal ^ n)))) K i) := by
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    exact absurd (ext_degree_mem_Icc_of_nontrivial K hK e hBdim i hnt).1 (by lia)
  rw [Module.notMem_support_iff']
  intro m
  refine ⟨s, hsp, ?_⟩
  exact smul_eq_zero_of_linearEquiv (extFromUliftRing K i) s
    (smul_extFromUliftRing_eq_zero K (p.asIdeal ^ n) s hs i hsub) m

/-! ### Nilpotence of a scalar acting trivially on cohomology -/

/-- If the cohomology of `X` is concentrated in one degree and killed by `s`, then `s • 𝟙 X = 0`.
-/
private lemma smul_id_eq_zero_of_single {A : Type u} [CommRing A] (s : A)
    (X : DerivedCategory (ModuleCat.{max v u} A)) (a : ℤ) (hGE : X.IsGE a) (hLE : X.IsLE a)
    (h : ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) a).obj X, s • m = 0) :
    s • 𝟙 X = 0 := by
  let : X.IsGE a := hGE
  let : X.IsLE a := hLE
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor X a
  have hM : s • 𝟙 ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) a).obj X) = 0 :=
    ModuleCat.hom_ext (LinearMap.ext fun m ↦ h m)
  have hS : s • 𝟙 ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) a).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) a).obj X)) = 0 := by
    rw [← (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) a).map_id, ← Functor.map_smul,
      hM, Functor.map_zero]
  calc s • 𝟙 X = s • (e.hom ≫ e.inv) := by rw [e.hom_inv_id]
    _ = e.hom ≫ (s • 𝟙 _) ≫ e.inv := by
        rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul]
    _ = 0 := by rw [hS, Limits.zero_comp, Limits.comp_zero]

/-- In a distinguished triangle `X₁ ⟶ X₂ ⟶ X₃`, if `s ^ n` is zero on `X₁` and `s` is zero on `X₃`,
then `s ^ (n + 1)` is zero on `X₂`. -/
private lemma smul_pow_succ_id_eq_zero_of_distinguished {A : Type u} [CommRing A] (s : A) (n : ℕ)
    (T : Triangle (DerivedCategory (ModuleCat.{max v u} A))) (hT : T ∈ distTriang _)
    (h₁ : s ^ n • 𝟙 T.obj₁ = 0) (h₃ : s • 𝟙 T.obj₃ = 0) : s ^ (n + 1) • 𝟙 T.obj₂ = 0 := by
  have hs : (s • 𝟙 T.obj₂) ≫ T.mor₂ = 0 := by
    rw [smul_id_comp, ← Category.comp_id T.mor₂, ← Linear.comp_smul, h₃, comp_zero]
  obtain ⟨g, hg⟩ := T.coyoneda_exact₂ hT (s • 𝟙 T.obj₂) hs
  have hmor : s ^ n • T.mor₁ = 0 := by rw [← smul_id_comp, h₁, zero_comp]
  rw [pow_succ, ← smul_smul, hg, ← Linear.comp_smul, hmor, comp_zero]

/-- An element that kills the cohomology of `X` kills that of the truncation below `b`. -/
private lemma smul_homology_truncLT_eq_zero {A : Type u} [CommRing A] (s : A)
    (X : DerivedCategory (ModuleCat.{max v u} A)) (b : ℤ)
    (hs : ∀ (i : ℤ) (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj X),
      s • m = 0) (i : ℤ)
    (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj
      ((DerivedCategory.TStructure.t.truncLT b).obj X)) : s • m = 0 := by
  by_cases hi : i ≤ b - 1
  · have hmono : Mono ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).map
        ((DerivedCategory.TStructure.t.truncLTι b).app X)) :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _
        (DerivedCategory.TStructure.t.triangleLTGE_distinguished b X) (i - 1) i (by lia)).2
        ((DerivedCategory.isZero_of_isGE ((DerivedCategory.TStructure.t.truncGE b).obj X) b (i - 1)
          (by lia)).eq_of_src _ _)
    refine (ModuleCat.mono_iff_injective _).mp hmono ?_
    rw [map_smul, hs i _, map_zero]
  · exact smul_homology_eq_zero_of_isZero s
      (DerivedCategory.isZero_of_isLE _ (b - 1) i (by lia)) m

/-- An element that kills the cohomology of `X` kills the lowest cohomology of the truncation from
`b` on. -/
private lemma smul_homology_truncGE_eq_zero {A : Type u} [CommRing A] (s : A)
    (X : DerivedCategory (ModuleCat.{max v u} A)) (b : ℤ)
    (hs : ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) b).obj X, s • m = 0)
    (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) b).obj
      ((DerivedCategory.TStructure.t.truncGE b).obj X)) : s • m = 0 := by
  have hepi : Epi ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) b).map
      ((DerivedCategory.TStructure.t.truncGEπ b).app X)) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff _
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished b X) b (b + 1) rfl).2
      ((DerivedCategory.isZero_of_isLE ((DerivedCategory.TStructure.t.truncLT b).obj X) (b - 1)
        (b + 1) (by lia)).eq_of_tgt _ _)
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp hepi m
  rw [← map_smul, hs x, map_zero]

/-- Let the cohomology of `X` lie in the degrees from `a` to `b ≤ a + k`.  If `s` kills it, then
`s ^ (k + 1)` is zero on `X`. -/
private lemma smul_pow_id_eq_zero {A : Type u} [CommRing A] (s : A) (k : ℕ)
    (X : DerivedCategory (ModuleCat.{max v u} A)) (a b : ℤ) (hb : b ≤ a + k) (hGE : X.IsGE a)
    (hLE : X.IsLE b)
    (hs : ∀ (i : ℤ) (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj X),
      s • m = 0) :
    s ^ (k + 1) • 𝟙 X = 0 := by
  induction k generalizing X b with
  | zero =>
      have hLE' : X.IsLE a := DerivedCategory.TStructure.t.isLE_of_le X b a (by lia)
      simpa using smul_id_eq_zero_of_single s X a hGE hLE' (hs a)
  | succ k ih =>
      by_cases hba : b ≤ a
      · have hLE' : X.IsLE a := DerivedCategory.TStructure.t.isLE_of_le X b a hba
        rw [pow_succ s (k + 1), ← smul_smul, smul_id_eq_zero_of_single s X a hGE hLE' (hs a),
          smul_zero]
      · let Y₁ := (DerivedCategory.TStructure.t.truncLT b).obj X
        let Y₃ := (DerivedCategory.TStructure.t.truncGE b).obj X
        have hY₁ : s ^ (k + 1) • 𝟙 Y₁ = 0 := ih Y₁ (b - 1) (by lia) inferInstance inferInstance
          (smul_homology_truncLT_eq_zero s X b hs)
        have hY₃ : s • 𝟙 Y₃ = 0 := smul_id_eq_zero_of_single s Y₃ b inferInstance inferInstance
          (smul_homology_truncGE_eq_zero s X b (hs b))
        exact smul_pow_succ_id_eq_zero_of_distinguished s (k + 1)
          ((DerivedCategory.TStructure.t.triangleLTGE b).obj X)
          (DerivedCategory.TStructure.t.triangleLTGE_distinguished b X) hY₁ hY₃

/-! ### Derived endomorphisms of a dualizing complex -/

/-- The endomorphisms of a dualizing complex in the derived category are the ring ([Stacks, Tag
0A7C]). -/
private noncomputable def extSelfLinearEquivUliftRing (A : Type u) [CommRing A]
    [IsNoetherianRing A] (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsDualizingComplex K) :
    (K ⟶ (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max v u} A)) (0 : ℤ)).obj K)
      ≃ₗ[A] ULift.{v} A :=
  let e₁ : (K ⟶ (CategoryTheory.shiftFunctor (DerivedCategory (ModuleCat.{max v u} A))
        (0 : ℤ)).obj K) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
        ((DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.obj (Opposite.op K, K))) :=
    extDerivedHomLinearEquiv.{u, v} A K 0 K
  let e₂ : ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
        ((DCAG.DerivedHom.derivedHomAdjunctionOverRing A).hom.obj (Opposite.op K, K)))
      ≃ₗ[A] ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A (ULift.{v} A)))) :=
    ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).mapIso
      (dualizingDerivedHomSelfIsoRing.{u, v} A hK)).toLinearEquiv
  let e₃ : ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) 0).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj
          (ModuleCat.of A (ULift.{v} A)))) ≃ₗ[A] ULift.{v} A :=
    ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} A) 0).app (ModuleCat.of A (ULift.{v} A))).toLinearEquiv
  (e₁.trans e₂).trans e₃

/-- If `p` lies in the support of no cohomology module of a dualizing complex, an element
outside `p` kills all of them. -/
private lemma exists_notMem_smul_homology_eq_zero {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) (a b : ℤ) (hGE : K.IsGE a) (hLE : K.IsLE b)
    (hcon : ∀ j : ℤ, p ∉ Module.support A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj K)) :
    ∃ s ∉ p.asIdeal, ∀ (j : ℤ)
      (m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj K), s • m = 0 := by
  have hwit (j : ℤ) : ∃ t ∉ p.asIdeal,
      ∀ m : (DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj K, t • m = 0 := by
    have := hK.finiteCohomology j
    obtain ⟨t, ht, htp⟩ := IsConcreteLE.not_le_iff_exists.mp
      (mt Module.mem_support_iff_of_finite.2 (hcon j))
    exact ⟨t, htp, Module.mem_annihilator.mp ht⟩
  choose t htp hts using hwit
  refine ⟨∏ j ∈ Finset.Icc a b, t j, p.asIdeal.primeCompl.prod_mem fun j _ ↦ htp j, fun j m ↦ ?_⟩
  by_cases hj : j ∈ Finset.Icc a b
  · obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem t hj
    rw [hd, mul_comm (t j) d, mul_smul, hts j m, smul_zero]
  · refine smul_homology_eq_zero_of_isZero _ ?_ m
    rcases not_and_or.mp (mt Finset.mem_Icc.mpr hj) with h | h
    · exact DerivedCategory.isZero_of_isGE K a j (by lia)
    · exact DerivedCategory.isZero_of_isLE K b j (by lia)

/-- Every prime lies in the support of a cohomology module of a dualizing complex. -/
private lemma exists_mem_support_homology {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (hK : IsDualizingComplex K)
    (p : PrimeSpectrum A) :
    ∃ j : ℤ, p ∈ Module.support A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj K) := by
  by_contra hcon
  obtain ⟨a, b, I, hIGE, hILE, hinj, ⟨e⟩⟩ := hK.finiteInjectiveDimension
  have hKGE : K.IsGE a := DerivedCategory.TStructure.t.isGE_of_iso e.symm a
  have hKLE : K.IsLE b := DerivedCategory.TStructure.t.isLE_of_iso e.symm b
  obtain ⟨s, hsp, hskill⟩ :=
    exists_notMem_smul_homology_eq_zero K hK p a b hKGE hKLE (not_exists.mp hcon)
  have hnil : s ^ ((b - a).toNat + 1) • 𝟙 K = 0 :=
    smul_pow_id_eq_zero s (b - a).toNat K a b (by lia) hKGE hKLE hskill
  have hone := smul_eq_zero_of_linearEquiv (extSelfLinearEquivUliftRing A K hK)
    (s ^ ((b - a).toNat + 1)) (fun φ ↦ by rw [← smul_id_comp, hnil, zero_comp]) (ULift.up (1 : A))
  have hzero : s ^ ((b - a).toNat + 1) = 0 := by simpa using congrArg ULift.down hone
  exact hsp (p.isPrime.mem_of_pow_mem ((b - a).toNat + 1) (hzero ▸ p.asIdeal.zero_mem))

/-! ### The main result -/

/-- **Stacks Project, Tag 0A7V.** Let `A` be a Noetherian local ring with a normalized dualizing
complex `K`, and let `p` be a minimal prime of `A` with `dim(A/p) = e`. Then the localization at
`p` of the cohomology module `H^i(K)` is nonzero if and only if `i = -e`. -/
@[stacks 0A7V]
theorem nontrivial_localized_homology_iff_eq_neg_dimension
    {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K)
    (p : PrimeSpectrum A) (hp : IsMinimalPrime p.asIdeal) (e : ℕ)
    (hdim : ringKrullDim (A ⧸ p.asIdeal) = (e : WithBot ℕ∞)) (i : ℤ) :
    Nontrivial (LocalizedModule p.asIdeal.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) i).obj K)) ↔
      i = -(e : ℤ) := by
  have hout : ∀ j : ℤ, j ≠ -(e : ℤ) → p ∉ Module.support A
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} A) j).obj K) := by
    intro j hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact notMem_support_homology_of_lt K hK p hp e hdim j hlt
    · exact fun hmem ↦ absurd (le_neg_of_mem_support_homology K hK p e hdim j hmem) (by lia)
  refine ⟨fun hmem ↦ by_contra fun hj ↦ hout i hj hmem, ?_⟩
  rintro rfl
  obtain ⟨j, hj⟩ := exists_mem_support_homology K hK.1 p
  obtain rfl : j = -(e : ℤ) := by_contra fun hje ↦ hout j hje hj
  exact hj

/-! ### The global statement at a minimal prime -/

/-- The cohomology of the derived localization `K ⊗ᴸ_A B` is the localization of the cohomology of
`K`, for a localization `B` of `A` at `S`. -/
noncomputable def homologyDerivedExtensionScalarsIso {A : Type u} [CommRing A] (S : Submonoid A)
    (B : Type u) [CommRing B] [Algebra A B] [IsLocalization S B]
    (K : DerivedCategory (ModuleCat.{v} A)) (i : ℤ) :
    (ModuleCat.restrictScalars (algebraMap A B)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj K)) ≅
      ModuleCat.of A (LocalizedModule S
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) :=
  let U := ModuleCat.uliftFunctor.{u, v} A
  (CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso.{u, u, v} S
      (A := B) i).app (U.mapDerivedCategory.obj K) ≪≫
    (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, max v u} S).mapIso
      ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso U i).app K) ≪≫
    localizedModuleUliftIso S (M := (DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)

/-- The cohomology of a nonzero module in degree zero is nonzero in degree zero only. -/
private lemma nontrivial_homology_singleFunctor_iff {B : Type u} [CommRing B]
    (E : ModuleCat.{max v u} B) [Nontrivial E] (j : ℤ) :
    Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) j).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} B) 0).obj E)) ↔ j = 0 := by
  refine ⟨fun h ↦ by_contra fun hj ↦ ?_, ?_⟩
  · refine not_subsingleton_iff_nontrivial.mpr h (ModuleCat.isZero_iff_subsingleton.mp ?_)
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · exact DerivedCategory.isZero_of_isGE _ 0 j hlt
    · exact DerivedCategory.isZero_of_isLE _ 0 j hgt
  · rintro rfl
    exact ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{max v u} B) 0).app E).toLinearEquiv.toEquiv.nontrivial_congr.2 ‹_›

/-- The cohomology of a dualizing complex over a zero-dimensional Noetherian local ring is nonzero
in exactly one degree. -/
private lemma existsUnique_nontrivial_homology_of_ringKrullDim_eq_zero {B : Type u} [CommRing B]
    [IsNoetherianRing B] [IsLocalRing B] (hdim : ringKrullDim B = 0)
    (L : DerivedCategory (ModuleCat.{max v u} B)) (hL : IsDualizingComplex L) :
    ∃! i : ℤ, Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) i).obj L) := by
  obtain ⟨E, i, hiMono, hiHull⟩ := Module.exists_isInjectiveHull B
    ((ModuleCat.uliftFunctor.{v} B).obj (ModuleCat.of B (IsLocalRing.ResidueField B)))
  have : Mono i := hiMono
  obtain ⟨n, ⟨e⟩⟩ := exists_shift_iso_single_injectiveHull_of_ringKrullDim_eq_zero
    L hL hdim E i hiHull
  have : Nontrivial (ULift.{v} (IsLocalRing.ResidueField B)) := inferInstance
  have : Nontrivial E := ((ModuleCat.mono_iff_injective i).mp hiMono).nontrivial
  have hdegree (j : ℤ) : Nontrivial
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) j).obj L) ↔ n + j = 0 := by
    let eH := (DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) j).mapIso e ≪≫
      ((DerivedCategory.homologyFunctor (ModuleCat.{max v u} B) 0).shiftIso n j (n + j) rfl).app
        ((DerivedCategory.singleFunctor (ModuleCat.{max v u} B) 0).obj E)
    exact eH.toLinearEquiv.toEquiv.nontrivial_congr.trans
      (nontrivial_homology_singleFunctor_iff E (n + j))
  exact ⟨-n, (hdegree _).2 (by lia), fun j hj ↦ by have := (hdegree j).1 hj; lia⟩

/-- **Stacks Project, Tag 0A7X.** Let `A` be a Noetherian ring with a dualizing complex `K` and
let `p` be a minimal prime of `A`. Then the localization at `p` of the cohomology module `H^i(K)`
is nonzero for exactly one `i`. -/
@[stacks 0A7X]
theorem existsUnique_nontrivial_localized_homology
    {A : Type u} [CommRing A] [IsNoetherianRing A]
    (K : DerivedCategory (ModuleCat.{v} A)) (hK : IsDualizingComplex K)
    (p : Ideal A) [p.IsPrime] (hp : p ∈ minimalPrimes A) :
    ∃! i : ℤ, Nontrivial
      (LocalizedModule p.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{v} A) i).obj K)) := by
  let B := Localization p.primeCompl
  have : IsLocalRing B := Localization.AtPrime.isLocalRing p
  have hdim : ringKrullDim B = 0 := by
    simpa [(Ideal.height_eq_zero_iff).2 hp] using
      IsLocalization.AtPrime.ringKrullDim_eq_height p B
  have h := existsUnique_nontrivial_homology_of_ringKrullDim_eq_zero hdim _
    (isDualizingComplex_localization p.primeCompl K hK)
  exact (existsUnique_congr fun j ↦ (homologyDerivedExtensionScalarsIso p.primeCompl B K
    j).toLinearEquiv.toEquiv.nontrivial_congr).mp h

end Dualizing
