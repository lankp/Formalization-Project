/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/FibreDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.GlobalDimension.Defs
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.Basic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
import Preliminaries.CommutativeAlgebra.GlobalDimension.Cyclic
import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
import Preliminaries.Tags.StacksAttribute

/-!
# Perfectness over a flat algebra with fibres of bounded global dimension

Let `A → B` be a flat map of commutative rings and let `K` be a pseudo-coherent object of `D(B)`
that has Tor amplitude in `[a, b]` over `A`.  If the fibre rings `B ⊗_A κ(p)` have global dimension
at most `d`, then `K` is perfect of Tor amplitude in `[a - d, b]` over `B`.

## Main results

* `DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le`: this statement.
* `DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre`: the case of a flat
  local homomorphism with regular closed fibre.
* `DCAG.Perfect.hasTorAmplitudeIn_of_ringGlobalDimension_le`: Tor amplitude over a ring of bounded
  global dimension.
* `DCAG.Perfect.hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude`: Tor amplitude read on flat
  representatives.

## Implementation notes

By `DCAG.Perfect.isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes` it suffices to bound the
cohomology of the derived fibres.  Let `P` be a finite free representative of `K`, let `q` be a
prime of `B` over `p`, and let `C = B ⊗_A κ(p)`.  The complex `C ⊗_B P` is `P ⊗_A κ(p)` and has
cohomology in `[a, b]` only; hence `κ(q) ⊗_C (C ⊗_B P)` has cohomology in `[a - d, b]` only.

## References

* [Stacks Project, Tag 066P](https://stacks.math.columbia.edu/tag/066P)
* [Stacks Project, Tag 068X](https://stacks.math.columbia.edu/tag/068X)
* [Stacks Project, Tag 09PC](https://stacks.math.columbia.edu/tag/09PC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

universe u v

/-! ### Tor amplitude over a ring of bounded global dimension -/

section GlobalDimension

variable {C : Type u} [CommRing C] (E : CochainComplex (ModuleCat.{max u v} C) ℤ)

/-- The termwise tensor product `E ⊗ M` as a functor of the module `M`. -/
private noncomputable def tensorComplexFunctor :
    ModuleCat.{max u v} C ⥤ CochainComplex (ModuleCat.{max u v} C) ℤ where
  obj M := TorAmplitude.tensorComplex E M
  map φ :=
    { f n := ModuleCat.ofHom (LinearMap.lTensor (E.X n) φ.hom)
      comm' _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ ↦ rfl) }
  map_id _ := HomologicalComplex.hom_ext _ _ fun _ ↦
    ModuleCat.hom_ext (LinearMap.lTensor_id _ _)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun _ ↦
    ModuleCat.hom_ext (LinearMap.lTensor_comp _ ψ.hom φ.hom)

private instance : (tensorComplexFunctor.{u, v} E).PreservesZeroMorphisms where
  map_zero _ _ := HomologicalComplex.hom_ext _ _ fun _ ↦
    ModuleCat.hom_ext (LinearMap.lTensor_zero _)

variable (hflat : ∀ n : ℤ, Module.Flat C (E.X n))
include hflat

/-- The tensor product with a complex of flat modules is exact. -/
@[sga "7 VII 3.7.6" "special case"]
private lemma shortExact_tensorComplex (S : ShortComplex (ModuleCat.{max u v} C))
    (hS : S.ShortExact) : (S.map (tensorComplexFunctor.{u, v} E)).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  have := hflat n
  exact ModuleCat.shortComplex_shortExact _
    (Module.Flat.lTensor_exact (E.X n)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact))
    (Module.Flat.lTensor_preserves_injective_linearMap (M := E.X n) S.f.hom
      hS.moduleCat_injective_f)
    (LinearMap.lTensor_surjective _ hS.moduleCat_surjective_g)

omit hflat in
/-- The tensor product with a flat module keeps a cohomology module zero. -/
private lemma isZero_homology_tensorComplex_of_flat (M : ModuleCat.{max u v} C)
    [Module.Flat C M] (i : ℤ) (hE : IsZero (E.homology i)) :
    IsZero ((TorAmplitude.tensorComplex E M).homology i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hE ⊢
  exact Module.Flat.rTensor_exact M hE

/-- If `E` has cohomology in `[a, b]` only and `M` has projective dimension at most `n`, then
`E ⊗ M` has cohomology in `[a - n, b]` only. -/
private theorem isZero_homology_tensorComplex_of_hasProjectiveDimensionLE (a b : ℤ)
    (hE : ∀ i : ℤ, (i < a ∨ b < i) → IsZero (E.homology i)) (n : ℕ)
    (M : ModuleCat.{max u v} C) (hM : HasProjectiveDimensionLE M n) (i : ℤ)
    (hi : i < a - n ∨ b < i) : IsZero ((TorAmplitude.tensorComplex E M).homology i) := by
  have : Small.{max u v} C := small_max C
  have hproj (P : ModuleCat.{max u v} C) [Projective P] (i : ℤ) (hi : i < a ∨ b < i) :=
    have := ModuleCat.projective_of_module_projective P
    isZero_homology_tensorComplex_of_flat E P i (hE i hi)
  induction n generalizing M i with
  | zero =>
    have := (projective_iff_hasProjectiveDimensionLE_zero M).2 hM
    exact hproj M i (by simpa using hi)
  | succ n ih =>
    let S := ShortComplex.mk (kernel.ι (Projective.π M)) (Projective.π M) (kernel.condition _)
    have hS : S.ShortExact := .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
    exact ((shortExact_tensorComplex E hflat S hS).homology_exact₃ i (i + 1) rfl).isZero_X₂
      ((hproj (Projective.over M) i (by lia)).eq_of_src _ _)
      ((ih _ ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 hM) (i + 1)
        (by lia)).eq_of_tgt _ _)

omit hflat in
/-- Over a commutative ring of global dimension at most `d`, a complex of flat modules with
cohomology in `[a, b]` only has Tor amplitude in `[a - d, b]`; compare [stacks 066P]. -/
theorem hasTorAmplitudeIn_of_ringGlobalDimension_le
    (d : ℕ) (hd : ringGlobalDimension C ≤ (d : ℕ))
    (E : CochainComplex (ModuleCat.{max u v} C) ℤ)
    (hflat : ∀ n : ℤ, Module.Flat C (E.X n)) (a b : ℤ)
    (hE : ∀ i : ℤ, (i < a ∨ b < i) → IsZero (E.homology i)) :
    TorAmplitude.HasTorAmplitudeIn E (a - (d : ℤ)) b := by
  have : Small.{max u v} C := small_max C
  have h := (ringGlobalDimension_lt_tfae.{max u v, u} C (d + 1)).out 1 2
  exact fun M ↦ isZero_homology_tensorComplex_of_hasProjectiveDimensionLE.{u, v} E hflat a b hE d M
    (h.1 (hd.trans_lt (by exact_mod_cast d.lt_succ_self)) M)

end GlobalDimension

/-- If `L` has Tor amplitude in `[a, b]`, then every bounded above complex `F` of flat modules that
represents `L` has it: the complexes `F ⊗ M` have cohomology in `[a, b]` only. -/
theorem hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude {R : Type u} [CommRing R]
    {derivedTensor : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) ⥤
      DerivedCategory (ModuleCat.{u} R)}
    (comparison : ∀ N : ModuleCat.{u} R,
      DerivedCategory.Q ⋙ derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N) ⟶
        (TorAmplitude.tensorModuleRight N).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} R,
      (derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj N)).IsLeftDerivedFunctor
          (comparison N)
          (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)))
    (L : DerivedCategory (ModuleCat.{u} R)) (a b : ℤ)
    (h : TorAmplitude.HasTorAmplitude derivedTensor comparison isLeftDerived L a b) :
    ∀ F : CochainComplex (ModuleCat.{u} R) ℤ, TorAmplitude.BoundedAbove F →
      TorAmplitude.IsComplexOfFlats F → Nonempty (L ≅ DerivedCategory.Q.obj F) →
        TorAmplitude.HasTorAmplitudeIn F a b := fun F hbounded hflat ⟨eF⟩ ↦
  (TorAmplitude.hasTorAmplitude_iff_termwise_of_flat comparison isLeftDerived F hbounded
    hflat a b).1 fun M i hi ↦ (h M i hi).of_iso
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) i).mapIso
        ((derivedTensor.mapIso eF).symm.app
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj M)))

/-! ### The derived fibres of a flat algebra -/

section Fibre

/-- Restriction of scalars preserves and reflects that a cohomology module is zero. -/
private lemma isZero_homology_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (K : CochainComplex (ModuleCat.{u} S) ℤ) (i : ℤ) :
    IsZero (((CochainComplex.restrictScalars f).obj K).homology i) ↔ IsZero (K.homology i) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    ← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff, HomologicalComplex.exactAt_iff,
    ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

/-- The base change of a free module is flat. -/
private lemma flat_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} R) (h : Module.Free R M) :
    Module.Flat S ((ModuleCat.extendScalars f).obj M) :=
  letI := f.toAlgebra
  inferInstanceAs (Module.Flat S (S ⊗[R] M))

/-- As a functor to `R`-modules, base change to `S` is the tensor product with `S`. -/
private noncomputable def extendRestrictIsoTensorRight {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) :
    ModuleCat.extendScalars f ⋙ ModuleCat.restrictScalars f ≅
      tensorRight ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) :=
  (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl :
    _ ≅ tensorLeft ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S))) ≪≫
      BraidedCategory.tensorLeftIsoTensorRight _

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- The base change of a `B`-module `M` to `B ⊗_A N` is `M ⊗_A N` as an `A`-module. -/
private noncomputable def fibreIso (N : Type u) [CommRing N] [Algebra A N] :
    ModuleCat.extendScalars (algebraMap B (B ⊗[A] N)) ⋙
        ModuleCat.restrictScalars (algebraMap B (B ⊗[A] N)) ⋙
          ModuleCat.restrictScalars (algebraMap A B) ≅
      ModuleCat.restrictScalars (algebraMap A B) ⋙ tensorRight (ModuleCat.of A N) :=
  Functor.isoWhiskerRight (extendRestrictIsoTensorRight (algebraMap B (B ⊗[A] N)) ≪≫
      (tensoringRight (ModuleCat.{u} B)).mapIso (LinearEquiv.toModuleIso
        ((TorAmplitude.FaithfullyFlat.restrictScalarsSelfEquiv B (B ⊗[A] N)).trans
          (TorAmplitude.FaithfullyFlat.extendScalarsCarrierEquiv A B (ModuleCat.of A N)).symm)))
      (ModuleCat.restrictScalars (algebraMap A B)) ≪≫
    NatIso.ofComponents (fun M ↦ projectionFormulaIso (algebraMap A B) M (ModuleCat.of A N))
      fun f ↦ projectionFormulaIso_natural_left (algebraMap A B) (ModuleCat.of A N) f

/-- A complex of free `B`-modules that represents `K` is a complex of flat `A`-modules that
represents `K` over `A`, if `B` is flat over `A`. -/
private lemma restrictScalars_flatRepresentative [Module.Flat A B]
    (K : DerivedCategory (ModuleCat.{u} B)) (P : CochainComplex (ModuleCat.{u} B) ℤ) (n : ℤ)
    [P.IsStrictlyLE n] (hP : ∀ j : ℤ, Module.Free B (P.X j)) (e : DerivedCategory.Q.obj P ≅ K) :
    let F := (CochainComplex.restrictScalars (algebraMap A B)).obj P
    TorAmplitude.BoundedAbove F ∧ TorAmplitude.IsComplexOfFlats F ∧
      Nonempty ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj K ≅
        DerivedCategory.Q.obj F) := by
  refine ⟨⟨n, fun m hm ↦ (ModuleCat.restrictScalars (algebraMap A B)).map_isZero
    (P.isZero_of_isStrictlyLE n m hm)⟩, fun j ↦ ?_,
    ⟨(ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.mapIso e.symm ≪≫
      (ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategoryFactors.app P⟩⟩
  have := hP j
  let : Module A (P.X j) := Module.compHom (P.X j) (algebraMap A B)
  have : IsScalarTower A B (P.X j) := .of_compHom A B (P.X j)
  exact Module.Flat.trans A B (P.X j)

/-- Let `q` be a prime ideal of `B` over the prime ideal `p` of `A`, and let the fibre ring
`B ⊗_A κ(p)` have global dimension at most `d`. If `K ⊗ᴸ_A κ(p)` has cohomology in `[a, b]` only,
then `K ⊗ᴸ_B κ(q)` has cohomology in `[a - d, b]` only. -/
private theorem fibreCohomologyVanishes_of_ringGlobalDimension_fibre_le [Module.Flat A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] (hpq : p = q.comap (algebraMap A B))
    (a b : ℤ) (d : ℕ) (hd : ringGlobalDimension (B ⊗[A] p.ResidueField) ≤ (d : ℕ))
    (K : DerivedCategory (ModuleCat.{u} B)) (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hamp : ∀ F : CochainComplex (ModuleCat.{u} A) ℤ, TorAmplitude.BoundedAbove F →
      TorAmplitude.IsComplexOfFlats F →
      Nonempty ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj K ≅
        DerivedCategory.Q.obj F) → ∀ i : ℤ, (i < a ∨ b < i) →
          IsZero ((TorAmplitude.tensorComplex F (ModuleCat.of A p.ResidueField)).homology i))
    (i : ℤ) (hi : i < a - (d : ℤ) ∨ b < i) : FibreCohomologyVanishes.{u, u} q K i := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hK
  obtain ⟨n, hn⟩ := hP.upperBound
  have hfree (j : ℤ) := (hP.finiteFree j).2
  obtain ⟨hF, hF', hF''⟩ := restrictScalars_flatRepresentative (A := A) K P n hfree e
  let C := B ⊗[A] p.ResidueField
  let l : C →ₐ[B] q.ResidueField := Algebra.TensorProduct.lift (Algebra.ofId B _)
    (Ideal.ResidueField.mapₐ p q (Algebra.ofId A B) hpq) fun _ _ ↦ .all _ _
  let : Algebra C q.ResidueField := l.toRingHom.toAlgebra
  have : IsScalarTower B C q.ResidueField := .of_algebraMap_eq fun x ↦ (l.commutes x).symm
  let E := (CochainComplex.extendScalars (algebraMap B C)).obj P
  have hE (j : ℤ) (hj : j < a ∨ b < j) : IsZero (E.homology j) :=
    (isZero_homology_restrictScalars_iff (algebraMap B C) _ j).1
      ((isZero_homology_restrictScalars_iff (algebraMap A B) _ j).1
        ((hamp _ hF hF' hF'' j hj).of_iso ((HomologicalComplex.homologyFunctor _ _ j).mapIso
          ((NatIso.mapHomologicalComplex (fibreIso p.ResidueField) (ComplexShape.up ℤ)).app P))))
  have hEflat (j : ℤ) : Module.Flat C (E.X j) := flat_extendScalars _ (P.X j) (hfree j)
  refine ⟨P, hP, ⟨e⟩, .of_iso ((isZero_homology_restrictScalars_iff (algebraMap C _) _ i).1 ?_)
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (TorAmplitude.FaithfullyFlat.extendComplexTowerIso B C q.ResidueField P))⟩
  exact (hasTorAmplitudeIn_of_ringGlobalDimension_le.{u, u} d hd E hEflat a b hE _ i hi).of_iso
    ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      ((NatIso.mapHomologicalComplex (extendRestrictIsoTensorRight
        (algebraMap C q.ResidueField)) (ComplexShape.up ℤ)).app E))

end Fibre

/-! ### Perfectness over a flat algebra -/

/-- **Stacks 068X.** Let `A → B` be a flat map of commutative rings, let `a, b ∈ ℤ`, and let `d ≥ 0`
be such that every fibre ring `B ⊗_A κ(p)` has global dimension at most `d`. Let `K` be a
pseudo-coherent object of `D(B)` that has Tor amplitude in `[a, b]` as an object of `D(A)`. Then `K`
is perfect of Tor amplitude in `[a - d, b]`.

Tor amplitude is stated as in [stacks 068V]. The hypothesis over `A` follows from
`TorAmplitude.HasTorAmplitude` by `hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude`. -/
@[stacks 068X, sga "6 III 4.4" "(ii), special case"]
theorem isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (a b : ℤ) (d : ℕ)
    (hfibre : ∀ p : PrimeSpectrum A,
      ringGlobalDimension (TensorProduct A B p.asIdeal.ResidueField) ≤ (d : ℕ))
    (K : DerivedCategory (ModuleCat.{u} B))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hamp : ∀ F : CochainComplex (ModuleCat.{u} A) ℤ, TorAmplitude.BoundedAbove F →
      TorAmplitude.IsComplexOfFlats F →
      Nonempty ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj K ≅
        DerivedCategory.Q.obj F) → TorAmplitude.HasTorAmplitudeIn F a b) :
    IsPerfect K ∧ HasFlatRepresentative.{u, u} K (a - (d : ℤ)) b ∧
      ∀ E : CochainComplex (ModuleCat.{u} B) ℤ, TorAmplitude.BoundedAbove E →
        TorAmplitude.IsComplexOfFlats E → Nonempty (K ≅ DerivedCategory.Q.obj E) →
          TorAmplitude.HasTorAmplitudeIn E (a - (d : ℤ)) b :=
  (isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u, u} K hK _ b).1.2 fun q ↦
    fibreCohomologyVanishes_of_ringGlobalDimension_fibre_le _ q.asIdeal rfl a b d
      (hfibre (q.comap (algebraMap A B))) K hK fun F hF hF' e ↦ hamp F hF hF' e _

open IsLocalRing in
/-- **Stacks 09PC.** Let `A → B` be a flat local homomorphism of local rings, let `a, b ∈ ℤ`, and
let the closed fibre `B/m_A B` be regular of dimension `d`. Let `K` be a pseudo-coherent object of
`D(B)` such that `K ⊗ᴸ_A κ(m_A)` has cohomology in `[a, b]` only. Then `K` is perfect of Tor
amplitude in `[a - d, b]`.

The source assumes Tor amplitude in `[a, b]` over `A` and remarks that this weaker hypothesis
suffices. Tor amplitude is stated as in [stacks 068V]. -/
@[stacks 09PC]
theorem isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre
    {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] (a b : ℤ) (d : ℕ)
    [IsRegularLocalRing (B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A))]
    (hdim : ringKrullDim (B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)) = (d : WithBot ℕ∞))
    (K : DerivedCategory (ModuleCat.{u} B))
    (hK : DCAG.PseudoCoherence.IsPseudoCoherent K)
    (hfibre : ∀ F : CochainComplex (ModuleCat.{u} A) ℤ, TorAmplitude.BoundedAbove F →
      TorAmplitude.IsComplexOfFlats F →
      Nonempty ((ModuleCat.restrictScalars (algebraMap A B)).mapDerivedCategory.obj K ≅
        DerivedCategory.Q.obj F) →
      ∀ i : ℤ, (i < a ∨ b < i) →
        IsZero ((TorAmplitude.tensorComplex F
          (ModuleCat.of A (maximalIdeal A).ResidueField)).homology i)) :
    IsPerfect K ∧ HasFlatRepresentative.{u, u} K (a - (d : ℤ)) b ∧
      ∀ E : CochainComplex (ModuleCat.{u} B) ℤ, TorAmplitude.BoundedAbove E →
        TorAmplitude.IsComplexOfFlats E → Nonempty (K ≅ DerivedCategory.Q.obj E) →
          TorAmplitude.HasTorAmplitudeIn E (a - (d : ℤ)) b := by
  let e : (B ⧸ Ideal.map (algebraMap A B) (maximalIdeal A)) ≃ₐ[B]
      B ⊗[A] (maximalIdeal A).ResidueField :=
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot B (maximalIdeal A)).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl
        (AlgEquiv.ofBijective (IsScalarTower.toAlgHom A (A ⧸ maximalIdeal A)
          (maximalIdeal A).ResidueField)
          (maximalIdeal A).bijective_algebraMap_quotient_residueField))
  have := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  have hd : ringGlobalDimension (B ⊗[A] (maximalIdeal A).ResidueField) ≤ (d : ℕ) := iSup_le fun M ↦
    (projectiveDimension_le_iff M d).2
      ((IsRegularLocalRing.exists_leftResolution_free_finite_and_hasProjectiveDimensionLE
        ((ringKrullDim_eq_of_ringEquiv e.toRingEquiv).symm.trans hdim).le).2 M)
  obtain ⟨hprime, hmaximal⟩ :=
    isPerfect_and_torAmplitude_iff_fibreCohomologyVanishes.{u, u} K hK (a - (d : ℤ)) b
  refine hprime.2 (hmaximal.2 fun m ↦ ?_)
  obtain rfl : m = ⟨maximalIdeal B, inferInstance⟩ := Subsingleton.elim _ _
  exact fibreCohomologyVanishes_of_ringGlobalDimension_fibre_le _ (maximalIdeal B)
    (maximalIdeal_comap (algebraMap A B)).symm a b d hd K hK hfibre

end DCAG.Perfect
