/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/CohenMacaulayRings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayDuality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunction
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.Tactic.Basify
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import Preliminaries.MoreOnAlgebra.KFlat.Iso

/-!
# Cohen–Macaulay rings and dualizing complexes

Let `A` be a Noetherian local ring with normalized dualizing complex `ω`.  The depth of `A` is the
least `δ ≥ 0` with `H^{-δ}(ω) ≠ 0`.  The ring `A` is Cohen–Macaulay if and only if the cohomology of
`ω` is concentrated in one degree, and if and only if `ω` is the module `H^{-dim A}(ω)` placed in
degree `-dim A`.

## Main definitions

* `Dualizing.localRingDimension`: the dimension of a Noetherian local ring, a natural number.
* `Dualizing.dualizingModule`: the cohomology in degree `-dim A`.
* `Dualizing.IsCohomologicallyConcentratedInOneDegree`: at most one cohomology module is nonzero.

## Main results

* `Dualizing.depth_eq_least_nonzero_homology`: the depth of `A` is the least `δ` with
  `H^{-δ}(ω_A) ≠ 0` ([Stacks, Tag 0AWR]).
* `Dualizing.isCohenMacaulay_tfae_dualizingComplex`: `A` is Cohen–Macaulay if and only if its
  dualizing complex has cohomology in one degree ([Stacks, Tag 0AWS]).

## References

* [Stacks Project, Tag 0AWR](https://stacks.math.columbia.edu/tag/0AWR)
* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Module
open CochainComplex.HomComplex HomologicalComplex
open CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing

private noncomputable def unitHomLinearEquiv {A : Type u} [CommRing A]
    (M : ModuleCat.{u} A) : (ModuleCat.of A A ⟶ M) ≃ₗ[A] M :=
  ModuleCat.homLinearEquiv ≪≫ₗ LinearMap.ringLmapEquivSelf A A M

private noncomputable def singleHomLinearEquiv {A : Type u} [CommRing A]
    (M : ModuleCat.{u} A) :
    (ModuleCat.of A A ⟶ M) ≃ₗ[A]
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶
        (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj M) := by
  let F := DerivedCategory.singleFunctor (ModuleCat.{u} A) 0
  let f : (ModuleCat.of A A ⟶ M) →ₗ[A] (F.obj (ModuleCat.of A A) ⟶ F.obj M) := {
    toFun := F.map
    map_add' := fun x y => by simp
    map_smul' := fun r x => by simp }
  exact LinearEquiv.ofBijective f
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective (ModuleCat.of A A) M)

/-- `Ext^i_A(A, K)` is the cohomology of `K` in degree `i`. -/
private noncomputable def extEquivHomology {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i ≃ₗ[A]
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K :=
  have : Projective (ModuleCat.of A A) :=
    ModuleCat.projective_of_free (M := ModuleCat.of A A) (Basis.singleton Unit A)
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A) (K⟦i⟧) 0 A).trans
    (((ModuleCat.homLinearEquiv (S := A)).trans (LinearMap.ringLmapEquivSelf A A _)).trans
      ((DCAG.DerivedHom.ExtComparison.homologyShiftNatIso.{u, u} A i).app K).toLinearEquiv)

/-- `Ext^i(A, K)` vanishes if and only if `H^i(K)` does. -/
private lemma ext_subsingleton_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Subsingleton (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  rw [(extEquivHomology K i).toEquiv.subsingleton_congr]
  exact ModuleCat.isZero_iff_subsingleton.symm

/-- `Ext^i(A, K)` is nonzero if and only if `H^i(K)` is. -/
private lemma ext_nontrivial_iff {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Nontrivial (DerivedCategory.Ext
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i) ↔
      Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  simpa using (extEquivHomology K i).toEquiv.nontrivial_congr

/-- **Stacks Project, Tag 0AWR.** The depth of a Noetherian local ring `A` with normalized
dualizing complex `ω_A` is the least `δ ≥ 0` with `H^{-δ}(ω_A) ≠ 0`. -/
@[stacks 0AWR]
theorem depth_eq_least_nonzero_homology {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K) :
    ∃ δ : ℕ,
      IsLeast
          {i : ℕ |
            ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(i : ℤ))).obj K)}
          δ ∧
        Module.depth A (IsLocalRing.maximalIdeal A) A = (δ : ℕ∞) := by
  obtain ⟨δ, hleast, hdepth⟩ :=
    depth_eq_least_nonzero_negative_ext.{u, 0} (A := A) (M := A) K hK inferInstance
  refine ⟨δ, ?_, hdepth⟩
  have hset :
      {i : ℕ |
        Nontrivial
          (DerivedCategory.Ext
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
            K (-(i : ℤ)))} =
      {i : ℕ |
        ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(i : ℤ))).obj K)} := by
    ext i
    simp only [Set.mem_ofPred_eq]
    rw [ext_nontrivial_iff K (-(i : ℤ)), ModuleCat.isZero_iff_subsingleton,
      not_subsingleton_iff_nontrivial]
  rwa [hset] at hleast

/-- A Noetherian local ring is Cohen–Macaulay if and only if it is as a module over itself. -/
private lemma isCohenMacaulayLocalRing_iff_moduleAtMaximalIdeal
    (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    IsCohenMacaulayLocalRing A ↔ Module.IsCohenMacaulayAtMaximalIdeal A A := by
  have hproper : IsLocalRing.maximalIdeal A • (⊤ : Submodule A A) ≠ ⊤ := by
    simpa using (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [isCohenMacaulayLocalRing_iff_isCohenMacaulayModule_self,
    IsCohenMacaulayModule]
  change (Module.depthSup A (IsLocalRing.maximalIdeal A) A : WithBot ℕ∞) =
      Module.supportDim A A ↔
    (Module.depth A (IsLocalRing.maximalIdeal A) A : WithBot ℕ∞) = Module.supportDim A A
  have hd : Module.depthSup A (IsLocalRing.maximalIdeal A) A =
      Module.depth A (IsLocalRing.maximalIdeal A) A := by
    rw [Module.depthSup_eq_iSup, Module.depth, ite_eq_right hproper]
  rw [← congrArg (fun x : ℕ∞ ↦ (x : WithBot ℕ∞)) hd]

/-- The Krull dimension of a Noetherian local ring, as a natural number. -/
abbrev localRingDimension (A : Type u) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] : ℕ :=
  (IsLocalRing.maximalIdeal A).height.toNat

/-- `localRingDimension A` is the Krull dimension of `A`. -/
private lemma localRingDimension_cast_eq {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    ((localRingDimension A : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := by
  let : (IsLocalRing.maximalIdeal A : Ideal A).FiniteHeight :=
    Ideal.finiteHeight_of_isNoetherianRing _
  have hh : (IsLocalRing.maximalIdeal A : Ideal A).height ≠ ⊤ :=
    Ideal.height_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [localRingDimension, ENat.natCast_toNat_eq_self.mpr hh]
  exact IsLocalRing.maximalIdeal_height_eq_ringKrullDim

/-- The support of `A` has dimension `localRingDimension A`. -/
private lemma supportDim_self_eq_localRingDimension {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] :
    Module.supportDim A A = ((localRingDimension A : ℕ∞) : WithBot ℕ∞) := by
  rw [Module.supportDim_self_eq_ringKrullDim]
  exact localRingDimension_cast_eq.symm

private lemma depth_eq_localRingDimension {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (hA : IsCohenMacaulayLocalRing A) :
    Module.depth A (IsLocalRing.maximalIdeal A) A = (localRingDimension A : ℕ∞) := by
  have hcm := isCohenMacaulayLocalRing_iff_moduleAtMaximalIdeal A |>.mp hA
  rw [Module.IsCohenMacaulayAtMaximalIdeal, Module.supportDim_self_eq_ringKrullDim] at hcm
  exact_mod_cast hcm.trans localRingDimension_cast_eq.symm

/-- The dualizing module associated to `K` is its cohomology in degree `-dim(A)`. -/
abbrev dualizingModule {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A)) : ModuleCat.{u} A :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(localRingDimension A : ℤ))).obj K

/-- All cohomology modules of `K` except possibly one are zero. -/
abbrev IsCohomologicallyConcentratedInOneDegree {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) : Prop :=
  ∃ n : ℤ, ∀ i : ℤ, i ≠ n →
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)

/-- If `A` is Cohen–Macaulay, the cohomology of `K` vanishes outside degree `-dim A`. -/
private lemma homology_isZero_off_dimension_of_cm {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K)
    (hA : IsCohenMacaulayLocalRing A) (i : ℤ) (hi : i ≠ -(localRingDimension A : ℤ)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
  have hcrit := isCohenMacaulay_iff_ext_concentrated.{u, 0} (M := A) K hK
  have hCM : Module.IsCohenMacaulayAtMaximalIdeal A A :=
    (isCohenMacaulayLocalRing_iff_moduleAtMaximalIdeal A).mp hA
  have hdim : Module.supportDim A A = ((localRingDimension A : ℕ∞) : WithBot ℕ∞) :=
    supportDim_self_eq_localRingDimension
  have hvanish : ∀ i : ℤ,
      ¬ (0 ≤ i ∧ Module.supportDim A A = ((i.toNat : ℕ∞) : WithBot ℕ∞)) →
        Subsingleton (DerivedCategory.Ext
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K (-i)) :=
    (hcrit.out 1 3).mp hCM
  have h := hvanish (-i) fun ⟨h0, hEq⟩ ↦ hi (by
    have hnat : localRingDimension A = (-i).toNat := by exact_mod_cast hdim.symm.trans hEq
    lia)
  rw [neg_neg] at h
  exact (ext_subsingleton_iff K i).mp h

/-- A module placed in one degree has cohomology in one degree only. -/
private lemma concentrated_of_iso_single {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (n : ℤ) (M : ModuleCat.{u} A)
    (h : Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj M)) :
    IsCohomologicallyConcentratedInOneDegree K := by
  rcases h with ⟨e⟩
  refine ⟨n, fun i hi ↦ ?_⟩
  have hz : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj M)) := by
    have hsingle := HomologicalComplex.isZero_single_obj_homology
      (ComplexShape.up ℤ) n M i hi
    exact hsingle.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).app
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) n).obj M))
  exact hz.of_iso ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).mapIso e)

/-- If the cohomology is concentrated in degree `n`, a degree with nonzero cohomology is `n`. -/
private lemma homology_degree_eq_of_nontrivial {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (n i : ℤ)
    (hzero : ∀ i : ℤ, i ≠ n →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K))
    (h : Nontrivial ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) :
    i = n := by
  by_contra hne
  exact not_subsingleton _ (ModuleCat.isZero_iff_subsingleton.mp (hzero i hne))

/-- If the cohomology of `K` is concentrated in one degree, `A` is Cohen–Macaulay. -/
private lemma isCohenMacaulayLocalRing_of_concentrated {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K)
    (hconc : IsCohomologicallyConcentratedInOneDegree K) : IsCohenMacaulayLocalRing A := by
  have hcrit := isCohenMacaulay_iff_ext_concentrated.{u, 0} (M := A) K hK
  have hext : ∀ i j : ℤ,
      Nontrivial (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K i) →
      Nontrivial (DerivedCategory.Ext
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) K j) →
      i = j := by
    rcases hconc with ⟨n, hn⟩
    intro i j hi hj
    exact (homology_degree_eq_of_nontrivial K n i hn
      ((ext_nontrivial_iff K i).mp hi)).trans
      (homology_degree_eq_of_nontrivial K n j hn
        ((ext_nontrivial_iff K j).mp hj)).symm
  have hCM := (hcrit.out 1 2).mpr hext
  exact (isCohenMacaulayLocalRing_iff_moduleAtMaximalIdeal A).mpr hCM

/-- **Stacks Project, Tag 0AWS, equivalent conditions (1)--(3).** Let `A` be a Noetherian local
ring with normalized dualizing complex `K`.  Equivalent are: `A` is Cohen–Macaulay; the cohomology
of `K` is concentrated in one degree; `K` is its dualizing module placed in degree `-dim A`. -/
@[stacks 0AWS "equivalent conditions (1)--(3)"]
theorem isCohenMacaulay_tfae_dualizingComplex {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K) :
    List.TFAE
      [ IsCohenMacaulayLocalRing A,
        IsCohomologicallyConcentratedInOneDegree K,
        Nonempty
          (K ≅
            (DerivedCategory.singleFunctor (ModuleCat.{u} A)
              (-(localRingDimension A : ℤ))).obj (dualizingModule K)) ] := by
  have h12 : IsCohenMacaulayLocalRing A ↔ IsCohomologicallyConcentratedInOneDegree K :=
    ⟨fun hA ↦ ⟨_, homology_isZero_off_dimension_of_cm K hK hA⟩,
      isCohenMacaulayLocalRing_of_concentrated K hK⟩
  have h13 : IsCohenMacaulayLocalRing A ↔
      Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A)
        (-(localRingDimension A : ℤ))).obj (dualizingModule K)) :=
    ⟨fun hA ↦ DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero K
      (-(localRingDimension A : ℤ)) (homology_isZero_off_dimension_of_cm K hK hA),
      fun h ↦ h12.mpr (concentrated_of_iso_single K _ (dualizingModule K) h)⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_finish

private noncomputable def extModuleLinearEquivDualizingModule {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K)
    (hA : IsCohenMacaulayLocalRing A) :
    (extIntoDualizingComplex.{u, 0} K (localRingDimension A)).obj
      (Opposite.op (ModuleCat.of A A)) ≃ₗ[A]
        ULift.{max 1 (u + 1)} (dualizingModule K) := by
  let d := localRingDimension A
  let P := (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)
  let ω := dualizingModule K
  let eK : K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-(d : ℤ))).obj ω :=
    Classical.choice (((isCohenMacaulay_tfae_dualizingComplex K hK).out 1 3).mp hA)
  let eShift : (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-(d : ℤ))).obj K ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ω :=
    (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-(d : ℤ))).mapIso eK ≪≫
      ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso (-(d : ℤ)) 0 (-(d : ℤ))
        (by dsimp [d]; lia)).app ω
  have eHom : (P ⟶ (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-(d : ℤ))).obj K) ≃ₗ[A]
      (P ⟶ (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj ω) :=
    Linear.homCongr A (Iso.refl P) eShift
  dsimp [extIntoDualizingComplex]
  change (P ⟶ (shiftFunctor (DerivedCategory (ModuleCat.{u} A)) (-(d : ℤ))).obj K) ≃ₗ[A]
    ULift.{u + 1} ω
  exact eHom.trans ((singleHomLinearEquiv ω).symm.trans
    ((unitHomLinearEquiv ω).trans ULift.moduleEquiv.symm))

/-- The depth of a subsingleton module is `⊤`. -/
private lemma depth_eq_top_of_subsingleton {R : Type*} [CommRing R] (I : Ideal R)
    {M : Type*} [AddCommGroup M] [Module R M] [Subsingleton M] : Module.depth R I M = ⊤ := by
  simp [Module.depth, Subsingleton.elim (I • (⊤ : Submodule R M)) ⊤]

private lemma depth_eq_of_linearEquiv_of_smulTop_neTop {R : Type*} [CommRing R]
    {I : Ideal R} {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (hM : I • (⊤ : Submodule R M) ≠ ⊤)
    (hN : I • (⊤ : Submodule R N) ≠ ⊤) :
    Module.depth R I M = Module.depth R I N := by
  rw [Module.depth, ite_eq_right hM, ← Module.depthSup_eq_iSup,
    Module.depth, ite_eq_right hN, ← Module.depthSup_eq_iSup]
  exact depth_eq_of_linearEquiv I e

/-- **Stacks Project, Tag 0AWS, final assertion.** Over a Cohen--Macaulay local ring, the
dualizing module of a normalized dualizing complex is maximal Cohen--Macaulay. -/
@[stacks 0AWS "the dualizing module is maximal Cohen--Macaulay"]
public theorem dualizingModule_isMaximalCohenMacaulay {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : IsNormalizedDualizingComplex.{u, 0} K)
    (hA : IsCohenMacaulayLocalRing A) :
    Module.IsMaximalCohenMacaulay A (dualizingModule K) := by
  let d := localRingDimension A
  let CM := CohenMacaulayModulesOfDepth.{u, u} A d
  let x₀ : CM := ⟨ModuleCat.of A A, ⟨inferInstance,
    (isCohenMacaulayLocalRing_iff_moduleAtMaximalIdeal A).mp hA, depth_eq_localRingDimension hA⟩⟩
  let x := Opposite.op x₀
  let F := cohenMacaulayExtDuality.{u, 0} K hK d
  have hforget := Classical.choice
    (cohenMacaulayExtDuality_forget.{u, 0} K hK d)
  let eForget : ((F.functor.obj x).1) ≃ₗ[A]
      ((extIntoDualizingComplex.{u, 0} K d).obj
        (Opposite.op (ModuleCat.of A A))) := (hforget.app x).toLinearEquiv
  let eOmega := (eForget.trans (extModuleLinearEquivDualizingModule K hK hA)).trans
    ULift.moduleEquiv
  have hdepthSrc : Module.depth A (IsLocalRing.maximalIdeal A) ((F.functor.obj x).1) =
      (d : ℕ∞) := (F.functor.obj x).2.2.2
  have : Nontrivial ((F.functor.obj x).1) := by
    by_contra hn
    have : Subsingleton ((F.functor.obj x).1) := not_nontrivial_iff_subsingleton.mp hn
    exact ENat.natCast_ne_top d
      (hdepthSrc.symm.trans (depth_eq_top_of_subsingleton _))
  have : Module.Finite A ((F.functor.obj x).1) := (F.functor.obj x).2.1
  have : Module.Finite A (dualizingModule K) := Module.Finite.equiv eOmega
  have : Nontrivial (dualizingModule K) := eOmega.toEquiv.nontrivial_congr.mp inferInstance
  have hdepthOmega := depth_eq_of_linearEquiv_of_smulTop_neTop eOmega
    (Module.maximalIdeal_smul_top_ne_top _) (Module.maximalIdeal_smul_top_ne_top _)
  have hdim : ((d : ℕ∞) : WithBot ℕ∞) = ringKrullDim A := localRingDimension_cast_eq
  rw [Module.IsMaximalCohenMacaulay, ← hdim]
  exact_mod_cast hdepthOmega.symm.trans hdepthSrc

end Dualizing
