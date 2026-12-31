/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/TraceElement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Relative dualizing modules of quasi-finite algebras

Let `A → B` be a quasi-finite homomorphism of Noetherian rings and `A → B' → B` a factorization with
`A → B'` finite and `Spec B ⟶ Spec B'` an open immersion. The relative dualizing module is
`ω_{B/A} = Hom_A(B', A) ⊗_{B'} B`.

## Main definitions

* `DCAG.Discriminant.FiniteOpenFactorization`: a factorization of an algebra through a finite
  algebra such that the second map induces an open immersion on prime spectra.
* `DCAG.Discriminant.dualizingModule`: the relative dualizing module `Hom_A(B', A) ⊗_{B'} B` of a
  finite-open factorization `A → B' → B`.

## Main results

* `DCAG.Discriminant.isEpi_of_finiteOpenFactorization`: the algebra map of an open factorization is
  an epimorphism.

## References

* [Stacks Project, Tag 0BSZ](https://stacks.math.columbia.edu/tag/0BSZ)
-/

@[expose] public section

open Topology
open scoped Pointwise TensorProduct

universe u v w x y z

namespace DCAG.Discriminant

/-- A factorization of an algebra through a finite algebra such that the second map induces an open
immersion on prime spectra. -/
structure FiniteOpenFactorization (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] where
  /-- The intermediate algebra. -/
  middle : Type w
  /-- The intermediate algebra is a commutative ring. -/
  commRingMiddle : CommRing middle
  /-- The algebra structure on the intermediate ring. -/
  algebraMiddle : Algebra A middle
  /-- The map from the intermediate ring to the target. -/
  algebraTarget : Algebra middle B
  /-- The factorization is compatible with the given map from the source to the target. -/
  scalarTower : IsScalarTower A middle B
  /-- The intermediate algebra is finite over the source. -/
  finite_middle : Module.Finite A middle
  /-- The map on prime spectra is an open embedding. -/
  isOpenEmbedding_comap :
    IsOpenEmbedding (PrimeSpectrum.comap (algebraMap middle B))
  /-- On every basic open contained in the image, the map is the corresponding localization. -/
  awayMap_bijective (g : middle)
      (hg : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum middle)) ⊆
        Set.range (PrimeSpectrum.comap (algebraMap middle B))) :
    Function.Bijective (Localization.awayMap (algebraMap middle B) g)

namespace FiniteOpenFactorization

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The commutative ring structure of the intermediate algebra. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) : CommRing F.middle :=
  F.commRingMiddle

/-- The algebra structure of the intermediate ring over the source. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) : Algebra A F.middle :=
  F.algebraMiddle

/-- The algebra structure of the target over the intermediate ring. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) : Algebra F.middle B :=
  F.algebraTarget

/-- The source, the intermediate algebra and the target form a scalar tower. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) : IsScalarTower A F.middle B :=
  F.scalarTower

/-- The intermediate algebra is finite over the source. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) : Module.Finite A F.middle :=
  F.finite_middle

end FiniteOpenFactorization

/-- The natural module structure of an algebra on its linear dual over the base ring. -/
@[instance_reducible]
def algebraDualModule (A C : Type*) [CommRing A] [CommRing C]
    [Algebra A C] : Module C (Module.Dual A C) where
  smul c f := f.comp ((Algebra.lmul A C) c)
  one_smul f := by
    ext x
    change f (1 * x) = f x
    rw [one_mul]
  mul_smul b c f := by
    ext x
    change f ((b * c) * x) = f (c * (b * x))
    congr 1
    ac_rfl
  smul_zero c := by
    ext x
    rfl
  smul_add c f g := by
    ext x
    rfl
  add_smul b c f := by
    ext x
    change f ((b + c) * x) = f (b * x) + f (c * x)
    rw [add_mul, map_add]
  zero_smul f := by
    ext x
    change f (0 * x) = 0
    rw [zero_mul, map_zero]

attribute [local instance] algebraDualModule

/-- Evaluation characterizes the natural action of an algebra on its dual. -/
@[simp]
lemma algebraDualModule_smul_apply (A C : Type*) [CommRing A] [CommRing C]
    [Algebra A C] (c x : C) (f : Module.Dual A C) : (c • f) x = f (c * x) :=
  rfl

/-- The relative dualizing module `Hom_A(B', A) ⊗_{B'} B` of a finite-open factorization
`A → B' → B`. -/
@[stacks 0BSZ]
def dualizingModule {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) : Type (max u v w) :=
  letI := algebraDualModule A F.middle
  Module.Dual A F.middle ⊗[F.middle] B

namespace dualizingModule

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- The additive group structure of the relative dualizing module. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) :
    AddCommGroup (dualizingModule F) := by
  unfold dualizingModule
  letI := algebraDualModule A F.middle
  exact TensorProduct.addCommGroup

/-- The `B`-module structure of the relative dualizing module, by multiplication on the factor
`B`. -/
instance (F : FiniteOpenFactorization.{u, v, w} A B) :
    Module B (dualizingModule F) := by
  unfold dualizingModule
  letI := algebraDualModule A F.middle
  letI : Module B (B ⊗[F.middle] Module.Dual A F.middle) :=
    TensorProduct.leftModule
  exact (TensorProduct.comm F.middle (Module.Dual A F.middle) B).toAddEquiv.module B

/-- A pure tensor in the relative dualizing module. -/
def tmul (F : FiniteOpenFactorization.{u, v, w} A B)
    (f : Module.Dual A F.middle) (x : B) : dualizingModule F :=
  f ⊗ₜ[F.middle] x

/-- The `B`-action on the relative dualizing module is multiplication on the tensor's `B`-factor. -/
@[simp]
lemma smul_tmul (F : FiniteOpenFactorization.{u, v, w} A B) (b x : B)
    (f : Module.Dual A F.middle) : b • tmul F f x = tmul F f (b * x) := by
  change (TensorProduct.comm F.middle (Module.Dual A F.middle) B).symm
      (b • (TensorProduct.comm F.middle (Module.Dual A F.middle) B) (f ⊗ₜ x)) = _
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.comm_symm_tmul, tmul,
    smul_eq_mul]

/-- Pure tensors generate the relative dualizing module: to prove a property of every element it
suffices to prove it for pure tensors and for sums. -/
theorem induction_on (F : FiniteOpenFactorization.{u, v, w} A B)
    {motive : dualizingModule F → Prop} (z : dualizingModule F)
    (tmul : ∀ (f : Module.Dual A F.middle) (b : B), motive (dualizingModule.tmul F f b))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn (R := F.middle) (M := Module.Dual A F.middle) (N := B)
    z tmul add

end dualizingModule

/-- Every prime of the target has a basic open of the intermediate algebra around its contraction
that lies in the image of the spectrum map. -/
private theorem exists_basicOpen_subset_range
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) (P : Ideal B) [hP : P.IsPrime] :
    ∃ g : F.middle, algebraMap F.middle B g ∉ P ∧
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum F.middle)) ⊆
        Set.range (PrimeSpectrum.comap (algebraMap F.middle B)) := by
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hqg, hbasic⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show PrimeSpectrum.comap (algebraMap F.middle B) ⟨P, hP⟩ ∈ Set.range _ from
        ⟨⟨P, hP⟩, rfl⟩)
      F.isOpenEmbedding_comap.isOpen_range
  exact ⟨g, by simpa using hqg, hbasic⟩

/-- The algebra map of an open factorization is an epimorphism. -/
lemma isEpi_of_finiteOpenFactorization
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization A B) : Algebra.IsEpi F.middle B := by
  classical
  let R := F.middle
  refine (Algebra.isEpi_iff_forall_one_tmul_eq R B).mpr fun b ↦ ?_
  by_contra hne
  let z : B ⊗[R] B := 1 ⊗ₜ[R] b - b ⊗ₜ[R] 1
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  let I := (Submodule.span B {z}).annihilator
  have hI : I ≠ ⊤ := (Ideal.ne_top_iff_one _).mpr fun h ↦ hz <| by
    simpa using (Submodule.mem_annihilator_span_singleton _ _).mp h
  obtain ⟨P, hP, hIP⟩ := Ideal.exists_le_maximal I hI
  have := hP.isPrime
  obtain ⟨g, hg, hbasic⟩ := exists_basicOpen_subset_range F P
  obtain ⟨a, n, ha⟩ := Localization.awayMap_surjective_iff.mp
    (F.awayMap_bijective g hbasic).2 b
  have hgz : algebraMap R B g ^ n ∈ I := by
    rw [Submodule.mem_annihilator_span_singleton]
    change (algebraMap R B g ^ n) • (1 ⊗ₜ[R] b - b ⊗ₜ[R] 1) = 0
    rw [smul_sub]
    have hleft : (algebraMap R B g ^ n) • ((1 : B) ⊗ₜ[R] b) =
        (1 : B) ⊗ₜ[R] (algebraMap R B g ^ n * b) := by
      change (algebraMap R B g ^ n * 1) ⊗ₜ[R] b = _
      simpa only [Algebra.smul_def, map_pow, mul_one] using
        TensorProduct.smul_tmul (g ^ n) (1 : B) b
    rw [hleft]
    change 1 ⊗ₜ[R] (algebraMap R B g ^ n * b) -
      (algebraMap R B g ^ n * b) ⊗ₜ[R] 1 = 0
    rw [← ha, Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  exact hg (hP.isPrime.mem_of_pow_mem n (hIP hgz))

end DCAG.Discriminant
