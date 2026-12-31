/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Preliminaries.HomologicalAlgebra.TruncGECokernel
public import Preliminaries.MoreOnAlgebra.Perfect.BottomCokernel
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Ring

/-!
# The locus of bounded Tor-amplitude of a pseudo-coherent complex over a ring

Let `R` be a commutative ring and `K ∈ D(R)` pseudo-coherent with `Hⁱ(K) = 0` for `i < n`.  The
set of primes `p` at which `K ⊗^L R_p` has Tor-amplitude in `[n, ∞)` is open, and `K` is perfect
near each of its points ([Nee23, Lemma 5.14], on an affine scheme).

## Main results

* `exists_module_forall_flat_iff`: there is a finitely presented `R`-module `M` such that, for every
  flat `R → S`, the complex `K ⊗^L S` has Tor-amplitude in `[n, ∞)` if and only if `S ⊗ M` is flat
  over `S`.
* `isOpen_setOf_hasFlatRepresentative_localization`: the locus is open.
* `exists_away_isPerfect_of_hasFlatRepresentative`: `K` is perfect near a point of the locus.
* `hasFlatRepresentative_localization_of_flat`: the locus contains the image of every flat
  `Spec S → Spec R` along which the pullback of `K` has Tor-amplitude in `[n, ∞)`.
* `hasFlatRepresentative_of_isScalarTower`: Tor-amplitude in `[n, ∞)` over a flat `R`-algebra
  passes to flat `R`-algebras over it.

## Implementation notes

Tor-amplitude in `[a, b]` is AxiomMath's `DCAG.Perfect.HasFlatRepresentative`, a
representative by flat modules in degrees `[a, b]` ([Stacks, Tag 0654]).  A pseudo-coherent complex
is bounded above, so Tor-amplitude in `[n, ∞)` is Tor-amplitude in `[n, b]` for some `b`.

The module `M` is the cokernel of `Fⁿ⁻¹ → Fⁿ` for a bounded above complex `F` of finite free modules
representing `K`: the truncation of `F` in degrees `≤ n` is a resolution of `M`, and Tor-amplitude
in `[n, ∞)` is flatness of `M` ([Stacks, Tag 0653]).  The locus is the free locus of `M`, open by
Mathlib's `Module.isOpen_freeLocus`.

## References

* [Nee23], Lemma 5.14.
* [Stacks Project, Tag 0653](https://stacks.math.columbia.edu/tag/0653),
  [Tag 0654](https://stacks.math.columbia.edu/tag/0654).

## Tags

perfect complex, pseudo-coherent, Tor-amplitude, free locus
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
open DCAG DCAG.Perfect TensorProduct

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfectness

variable {R : Type u} [CommRing R]

/-- **Tor-amplitude and the bottom cokernel** ([Stacks, Tag 0653]): for a complex `F` of flat
modules in degrees `≤ b` which is exact in degrees `< n`, `F` has Tor-amplitude in `[n, c]` for some
`c` if and only if the cokernel of `Fⁿ⁻¹ → Fⁿ` is flat. -/
theorem exists_hasFlatRepresentative_iff_flat_cokernel (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (n b : ℤ) (hb : F.IsStrictlyLE b) (hF : ∀ i, Module.Flat R (F.X i)) (hn : F.IsGE n) :
    (∃ c, HasFlatRepresentative.{u, u} (DerivedCategory.Q.obj F) n c) ↔
      Module.Flat R (cokernel (F.d (n - 1) n) : ModuleCat.{u} R) := by
  refine ⟨fun ⟨c, hc⟩ ↦ cokernel_flat_of_hasFlatRepresentative.{u, u} F n c
    ⟨b, (CochainComplex.isStrictlyLE_iff F b).mp hb⟩ hF hc, fun h ↦ ⟨b, F.truncGE n, fun j ↦ ?_,
    inferInstance, truncGE_isStrictlyLE.{u, u} F n b hb,
    ⟨asIso (DerivedCategory.Q.map (F.πTruncGE n))⟩⟩⟩
  rcases lt_trichotomy j n with hj | rfl | hj
  · have := ModuleCat.isZero_iff_subsingleton.mp
      (CochainComplex.isZero_of_isStrictlyGE (F.truncGE n) n j hj)
    infer_instance
  · exact Module.Flat.of_linearEquiv (CochainComplex.truncGEXIsoCokernel F j).toLinearEquiv
  · have := hF j
    exact Module.Flat.of_linearEquiv (CochainComplex.truncGEXIso F n j hj).toLinearEquiv

section BaseChange

variable (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S]

/-- **Tor-amplitude after a flat base change**: in the situation of
`exists_hasFlatRepresentative_iff_flat_cokernel`, for a flat `R → S` the complex `F ⊗ S` has
Tor-amplitude in `[n, c]` for some `c` if and only if `S ⊗ M` is flat over `S`, where `M` is the
cokernel of `Fⁿ⁻¹ → Fⁿ`. -/
theorem exists_hasFlatRepresentative_extendScalars_iff (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (n b : ℤ) (hb : F.IsStrictlyLE b) (hF : ∀ i, Module.Flat R (F.X i)) (hn : F.IsGE n) :
    (∃ c, HasFlatRepresentative.{u, u}
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj
        (DerivedCategory.Q.obj F)) n c) ↔
      Module.Flat S (S ⊗[R] (cokernel (F.d (n - 1) n) : ModuleCat.{u} R)) := by
  have hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let G := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesFiniteColimits G := PseudoCoherence.preservesFiniteColimits_extendScalars _
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_extendScalars_of_flat S F
  let F' : CochainComplex (ModuleCat.{u} S) ℤ :=
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  have hF' (i : ℤ) : Module.Flat S (F'.X i) :=
    have := hF i
    Module.Flat.of_linearEquiv
      (PseudoCoherence.extendScalarsTensorIso (S := S) (F.X i)).toLinearEquiv
  have hn' : F'.IsGE n := (CochainComplex.isGE_iff _ _).2 fun i hi ↦
    ShortComplex.Exact.map ((CochainComplex.isGE_iff _ _).1 hn i hi) G
  have key := exists_hasFlatRepresentative_iff_flat_cokernel F' n b inferInstance hF' hn'
  have hiff := Module.Flat.equiv_iff
    ((PseudoCoherence.extendScalarsTensorIso (S := S) (cokernel (F.d (n - 1) n))).symm ≪≫
      PreservesCokernel.iso G (F.d (n - 1) n)).toLinearEquiv
  exact ⟨fun ⟨c, hc⟩ ↦ hiff.2 (key.1 ⟨c, TorAmplitude.hasFlatRepresentative_of_iso e hc⟩),
    fun h ↦ (key.2 (hiff.1 h)).imp fun c hc ↦ TorAmplitude.hasFlatRepresentative_of_iso e.symm hc⟩

/-- **Perfectness after a flat base change**: let `F` be a complex of finite projective modules in
degrees `≤ b` which is exact in degrees `< n`, `M` the cokernel of `Fⁿ⁻¹ → Fⁿ`, and `R → S` flat.
If `S ⊗ M` is projective, then `F ⊗ S` is quasi-isomorphic to the bounded complex
`S ⊗ M → S ⊗ Fⁿ⁺¹ → ⋯` of finite projective modules. -/
theorem isPerfect_extendScalars_of_projective (F : CochainComplex (ModuleCat.{u} R) ℤ)
    (n b : ℤ) (hb : F.IsStrictlyLE b)
    (hF : ∀ i, Module.Finite R (F.X i) ∧ Module.Projective R (F.X i)) (hn : F.IsGE n)
    (hM : Module.Projective S (S ⊗[R] (cokernel (F.d (n - 1) n) : ModuleCat.{u} R))) :
    IsPerfect ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj
      (DerivedCategory.Q.obj F)) := by
  have hf : (algebraMap R S).Flat := RingHom.flat_algebraMap_iff.mpr inferInstance
  let G := ModuleCat.extendScalars.{u, u, u} (algebraMap R S)
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  have : PreservesFiniteColimits G := PseudoCoherence.preservesFiniteColimits_extendScalars _
  obtain ⟨e⟩ := DerivedCategory.nonempty_iso_extendScalars_of_flat S F
  let F' : CochainComplex (ModuleCat.{u} S) ℤ :=
    (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  have hF' (i : ℤ) : Module.Finite S (F'.X i) ∧ Module.Projective S (F'.X i) := by
    let e := (PseudoCoherence.extendScalarsTensorIso (S := S) (F.X i)).toLinearEquiv
    have := (hF i).1
    have := (hF i).2
    exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩
  have hn' : F'.IsGE n := (CochainComplex.isGE_iff _ _).2 fun i hi ↦
    ShortComplex.Exact.map ((CochainComplex.isGE_iff _ _).1 hn i hi) G
  obtain ⟨P, a, c, ha, hc, hP, hP', ⟨e'⟩⟩ :=
    Perfect.isPerfect_of_projective_cokernel F' n b inferInstance hF' hn'
      (Module.Projective.of_equiv
        ((PseudoCoherence.extendScalarsTensorIso (S := S) (cokernel (F.d (n - 1) n))).symm ≪≫
          PreservesCokernel.iso G (F.d (n - 1) n)).toLinearEquiv)
  exact ⟨P, a, c, ha, hc, hP, hP', ⟨e ≪≫ e'⟩⟩

end BaseChange

variable (K : DerivedCategory (ModuleCat.{u} R)) (hK : PseudoCoherence.IsPseudoCoherent K) (n : ℤ)
  (hn : K.IsGE n)

include hK hn

/-- **Tor-amplitude of a pseudo-coherent complex is flatness of a module** ([Nee23, Lemma 5.14]):
for `K ∈ D(R)` pseudo-coherent with `Hⁱ(K) = 0` for `i < n`, there is a finitely presented
`R`-module `M` such that, for every flat `R → S`, the complex `K ⊗^L S` has Tor-amplitude in
`[n, ∞)` if and only if `S ⊗ M` is flat over `S`, and `K ⊗^L S` is perfect if `S ⊗ M` is
projective. -/
theorem exists_module_forall_flat_iff :
    ∃ M : ModuleCat.{u} R, Module.FinitePresentation R M ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] [Module.Flat R S],
        ((∃ c, HasFlatRepresentative.{u, u}
          ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj K) n c) ↔
          Module.Flat S (S ⊗[R] M)) ∧
        (Module.Projective S (S ⊗[R] M) →
          IsPerfect ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj K)) := by
  obtain ⟨F, ⟨b, hb⟩, hF, ⟨e⟩⟩ :=
    (PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective.{u, u}
      K 0).2.1.1 hK
  have (i : ℤ) : Module.Finite R (F.X i) := (hF i).1
  have (i : ℤ) : Module.Projective R (F.X i) := (hF i).2
  have hF' : F.IsGE n := by
    rw [← DerivedCategory.isGE_Q_obj_iff]
    exact DerivedCategory.TStructure.t.isGE_of_iso e.symm n
  refine ⟨cokernel (F.d (n - 1) n), ?_, fun S _ _ _ ↦ ?_⟩
  · have : Module.FinitePresentation R (F.X n) := Module.finitePresentation_of_projective R _
    let N := LinearMap.range (F.d (n - 1) n).hom
    have : Module.FinitePresentation R (F.X n ⧸ N) :=
      Module.finitePresentation_of_surjective N.mkQ N.mkQ_surjective
        (by rw [N.ker_mkQ]; exact Module.Finite.iff_fg.1 inferInstance)
    exact Module.FinitePresentation.of_equiv
      (ModuleCat.cokernelIsoRangeQuotient (F.d (n - 1) n)).toLinearEquiv.symm
  · let L := (totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor
    refine ⟨?_, fun hM ↦ ?_⟩
    swap
    · obtain ⟨P, a, c, ha, hc, hP, hP', ⟨e'⟩⟩ :=
        isPerfect_extendScalars_of_projective S F n b hb hF hF' hM
      exact ⟨P, a, c, ha, hc, hP, hP', ⟨L.mapIso e.symm ≪≫ e'⟩⟩
    rw [← exists_hasFlatRepresentative_extendScalars_iff S F n b hb (fun i ↦ inferInstance) hF']
    exact ⟨Exists.imp fun c ↦ TorAmplitude.hasFlatRepresentative_of_iso (L.mapIso e.symm),
      Exists.imp fun c ↦ TorAmplitude.hasFlatRepresentative_of_iso (L.mapIso e)⟩

/-- **The locus of bounded Tor-amplitude is open** ([Nee23, Lemma 5.14], on an affine scheme): for
`K ∈ D(R)` pseudo-coherent with `Hⁱ(K) = 0` for `i < n`, the set of primes `p` such that
`K ⊗^L R_p` has Tor-amplitude in `[n, ∞)` is open. -/
theorem isOpen_setOf_hasFlatRepresentative_localization :
    IsOpen {p : PrimeSpectrum R | ∃ c, HasFlatRepresentative.{u, u}
      ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.AtPrime p.asIdeal))).functor.obj K) n c} := by
  obtain ⟨M, hM, h⟩ := exists_module_forall_flat_iff K hK n hn
  convert Module.isOpen_freeLocus (R := R) (M := M) using 1
  ext p
  have := IsLocalization.flat (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
  rw [Set.mem_ofPred_eq, (h _).1,
    Module.mem_freeLocus_iff_tensor p (Localization.AtPrime p.asIdeal)]
  exact ⟨fun _ ↦ Module.free_of_flat_of_isLocalRing, fun _ ↦ Module.Flat.of_free⟩

/-- **Perfectness near a point of bounded Tor-amplitude** ([Nee23, Lemma 5.14], on an affine
scheme): if `K ⊗^L R_p` has Tor-amplitude in `[n, ∞)`, there is `g ∉ p` such that `K ⊗^L R_g` is
perfect of Tor-amplitude in `[n, ∞)`. -/
theorem exists_away_isPerfect_of_hasFlatRepresentative (p : Ideal R) [p.IsPrime]
    (hp : ∃ c, HasFlatRepresentative.{u, u} ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime p))).functor.obj K) n c) :
    ∃ g ∉ p, IsPerfect ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away g))).functor.obj K) ∧
      ∃ c, HasFlatRepresentative.{u, u} ((totalDerivedExtensionScalars.{u, u, u}
        (algebraMap R (Localization.Away g))).functor.obj K) n c := by
  obtain ⟨M, hM, h⟩ := exists_module_forall_flat_iff K hK n hn
  have := IsLocalization.flat (Localization.AtPrime p) p.primeCompl
  have hfree : (⟨p, inferInstance⟩ : PrimeSpectrum R) ∈ Module.freeLocus R M := by
    have := (h _).1.1 hp
    rw [Module.mem_freeLocus_iff_tensor _ (Localization.AtPrime p)]
    exact Module.free_of_flat_of_isLocalRing
  obtain ⟨_, ⟨g, rfl⟩, hg, hgM⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hfree
      Module.isOpen_freeLocus
  have := IsLocalization.flat (Localization.Away g) (Submonoid.powers g)
  have : Module.Projective (Localization.Away g) (LocalizedModule.Away g M) :=
    Module.basicOpen_subset_freeLocus_iff.1 hgM
  have : Module.Projective (Localization.Away g) (Localization.Away g ⊗[R] M) :=
    Module.Projective.of_equiv (LocalizedModule.equivTensorProduct (Submonoid.powers g) M)
  exact ⟨g, hg, (h (Localization.Away g)).2 this,
    (h (Localization.Away g)).1.2 Module.Flat.of_projective⟩

/-- **Flat neighborhoods** ([Nee23, Lemma 5.14], on an affine scheme): if `K ⊗^L S` has
Tor-amplitude in `[n, ∞)` for a flat `R → S`, then so has `K ⊗^L R_p` for the contraction `p` of
every prime of `S`. -/
theorem hasFlatRepresentative_localization_of_flat (S : Type u) [CommRing S] [Algebra R S]
    [Module.Flat R S] (q : Ideal S) [q.IsPrime] (p : Ideal R) [p.IsPrime] [q.LiesOver p]
    (hS : ∃ c, HasFlatRepresentative.{u, u}
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj K) n c) :
    ∃ c, HasFlatRepresentative.{u, u} ((totalDerivedExtensionScalars.{u, u, u}
      (algebraMap R (Localization.AtPrime p))).functor.obj K) n c := by
  obtain ⟨M, hM, h⟩ := exists_module_forall_flat_iff K hK n hn
  have := IsLocalization.flat (Localization.AtPrime p) p.primeCompl
  have := (h S).1.1 hS
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let _ : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  have : Module.Flat Rp Sq := inferInstance
  have : Module.FaithfullyFlat Rp Sq := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Module.Flat Sq (Sq ⊗[Rp] (Rp ⊗[R] M)) := Module.Flat.of_linearEquiv
    ((AlgebraTensorModule.cancelBaseChange R Rp Sq Sq M).trans
    (AlgebraTensorModule.cancelBaseChange R S Sq Sq M).symm)
  exact (h Rp).1.2 (Module.Flat.of_flat_tensorProduct Rp _ Sq)

/-- **Base change of flat neighborhoods**: for `R → S → T` with `S` and `T` flat over `R`, if
`K ⊗^L_R S` has Tor-amplitude in `[n, ∞)`, then so has `K ⊗^L_R T`. -/
theorem hasFlatRepresentative_of_isScalarTower (S T : Type u) [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Module.Flat R S]
    [Module.Flat R T] (hS : ∃ c, HasFlatRepresentative.{u, u}
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R S)).functor.obj K) n c) :
    ∃ c, HasFlatRepresentative.{u, u}
      ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)).functor.obj K) n c := by
  obtain ⟨M, -, h⟩ := exists_module_forall_flat_iff K hK n hn
  have := (h S).1.1 hS
  exact (h T).1.2 (Module.Flat.of_linearEquiv
    (AlgebraTensorModule.cancelBaseChange R S T T M).symm)

end DCAG.Perfectness
