/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Local.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.KFlatResolutionInstances
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.Perfect.Basic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
import Mathlib.RingTheory.Flat.Localization
import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
import Preliminaries.Tags.StacksAttribute

/-!
# Perfectness is a local property

Let `R` be a commutative ring and `K` an object of `D(R)`.  Perfectness of `K` can be tested on a
finite cover of `Spec R` by standard open sets, and after a faithfully flat change of rings.

## Main results

* `DCAG.Perfect.isPerfect_of_localizationSpan`: descent along a standard open cover.
* `DCAG.Perfect.isPerfect_of_faithfullyFlat_baseChange`: faithfully flat descent.

## Implementation notes

Pseudo-coherence descends.  A pseudo-coherent object is perfect if its cohomology is bounded and one
cokernel in a finite free representative is flat
(`DCAG.Perfect.exists_finiteProjective_of_flat_cokernel`); both descend.

## References

* [Stacks Project, Tag 066Y](https://stacks.math.columbia.edu/tag/066Y)
* [Stacks Project, Tag 068T](https://stacks.math.columbia.edu/tag/068T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

/-- An object that is represented by finite projective modules in `[a, b]` is perfect, and has a
flat representative in `[a, b]`. -/
private lemma isPerfect_and_hasFlatRepresentative {R : Type u} [CommRing R]
    {K : DerivedCategory (ModuleCat.{max u v} R)} {a b : ℤ}
    (h : ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧ Nonempty (K ≅ DerivedCategory.Q.obj E)) :
    IsPerfect K ∧ HasFlatRepresentative K a b := by
  obtain ⟨E, hE, ha, hb, e⟩ := h
  exact ⟨⟨E, a, b, ha, hb, fun i ↦ (hE i).1, fun i ↦ (hE i).2, e⟩,
    E, fun i ↦ have := (hE i).2; inferInstance, ha, hb, e⟩

/-- Let `f : R → S` be a ring map and let `F` be a complex of free modules in degrees `≤ b`. If its
base change to `S` has a flat representative in `[a, c]`, then the base change of the cokernel of
`Fᵃ⁻¹ ⟶ Fᵃ` is flat. -/
private lemma flat_tensorProduct_cokernel {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (F : CochainComplex (ModuleCat.{max v w} R) ℤ) (a b c : ℤ)
    (hb : F.IsStrictlyLE b) (hF : ∀ i : ℤ, Module.Free R (F.X i))
    (hamp : HasFlatRepresentative.{v, w} (DerivedCategory.Q.obj
      (((ModuleCat.extendScalars.{u, v, max v w} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj F)) a c) :
    letI := f.toAlgebra
    Module.Flat S (S ⊗[R] (cokernel (F.d (a - 1) a) : ModuleCat.{max v w} R)) := by
  let := f.toAlgebra
  let G := ModuleCat.extendScalars.{u, v, max v w} f
  have : PreservesFiniteColimits G := ModuleCat.extendScalars_preservesFiniteColimits _
  let F' := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj F
  have := cokernel_flat_of_hasFlatRepresentative.{v, w} F' a c
    ⟨b, fun n hn ↦ G.map_isZero (F.isZero_of_isStrictlyLE b n hn)⟩
    (fun n ↦ have := hF n; inferInstanceAs (Module.Flat S (S ⊗[R] F.X n))) hamp
  exact .of_linearEquiv (M := (cokernel (F'.d (a - 1) a) : ModuleCat.{max v w} S))
    (PreservesCokernel.iso G (F.d (a - 1) a)).toLinearEquiv

/-! ### Standard open covers -/

section LocalizationSpan

variable {R : Type u} [CommRing R] {ι : Type*} [Finite ι] (f : ι → R)
  (hf : Ideal.span (Set.range f) = ⊤)

omit [Finite ι] in
include hf in
/-- A module is flat if its localizations at generators of the unit ideal are flat. -/
private lemma flat_of_flat_localizationAway {M : Type*} [AddCommGroup M] [Module R M]
    {S : ι → Type u} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, IsLocalization.Away (f i) (S i)] (h : ∀ i, Module.Flat (S i) (S i ⊗[R] M)) :
    Module.Flat R M := by
  choose i hi using fun r : Set.range f ↦ r.2
  have (r : Set.range f) : IsLocalization.Away r.1 (S (i r)) := hi r ▸ inferInstance
  exact Module.flat_of_isLocalized_span R M (Set.range f) hf (fun r ↦ S (i r) ⊗[R] M)
    (fun r ↦ TensorProduct.mk R _ M 1) fun r ↦
      have := IsLocalization.flat (S (i r)) (Submonoid.powers (f (i r)))
      have := h (i r)
      Module.Flat.trans R (S (i r)) _

variable (K : DerivedCategory (ModuleCat.{max u v} R))

omit [Finite ι] in
include hf in
/-- A cohomology module of `K` is zero if it is zero on a standard open cover. -/
lemma isZero_homology_of_localizationSpan (n : ℤ)
    (h : ∀ i, IsZero ((DerivedCategory.homologyFunctor _ n).obj
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K))) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) n).obj K) :=
  ModuleCat.isZero_iff_subsingleton.2 <| Module.subsingleton_of_localizationSpan_range f hf
    fun i ↦ ModuleCat.isZero_iff_subsingleton.1
      ((h i).of_iso (PseudoCoherence.localizationAwayHomologyIso (f i) K n).symm)

omit [Finite ι] in
include hf in
/-- Let `K` be a pseudo-coherent object without cohomology outside `[a, b]`. If on each member of a
standard open cover `K` has a flat representative in degrees `≥ a`, then `K` is perfect and has a
flat representative in `[a, b]`. -/
theorem isPerfect_and_hasFlatRepresentative_of_localizationSpan (a b : ℤ)
    (hK : PseudoCoherence.IsPseudoCoherent K)
    (hvan : ∀ j : ℤ, j < a ∨ b < j →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) j).obj K))
    (hloc : ∀ i, ∃ c : ℤ, HasFlatRepresentative
      ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K) a c) :
    IsPerfect K ∧ HasFlatRepresentative K a b := by
  refine isPerfect_and_hasFlatRepresentative
    (exists_finiteProjective_of_flat_cokernel K a b hK hvan fun F hb hF e ↦ ?_)
  refine flat_of_flat_localizationAway f hf (S := fun i ↦ Localization.Away (f i)) fun i ↦ ?_
  let S := Localization.Away (f i)
  have : Module.Flat R S := IsLocalization.flat S (Submonoid.powers (f i))
  let G := ModuleCat.extendScalars.{u, u, max v u} (algebraMap R S)
  have : PreservesFiniteLimits G := ModuleCat.extendScalars_preservesFiniteLimits_of_flat _
    (RingHom.flat_algebraMap_iff.2 ‹_›)
  have : PreservesFiniteColimits G := ModuleCat.extendScalars_preservesFiniteColimits _
  obtain ⟨c, E, hE, ha, hc, ⟨eE⟩⟩ := hloc i
  have hC := flat_tensorProduct_cokernel.{u, u, v} (algebraMap R S) F a b c hb hF
    ⟨E, hE, ha, hc, ⟨(G.mapDerivedCategoryFactors.app F).symm ≪≫
      (PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).mapIso e ≪≫ eE⟩⟩
  rwa [show (algebraMap R S).toAlgebra = OreLocalization.instAlgebra from
    Algebra.algebra_ext _ _ fun _ ↦ rfl] at hC

include hf in
/-- **Stacks 066Y.** Let `R` be a commutative ring, let the elements `f i` generate the unit ideal,
and let `K` be an object of `D(R)`. If `K ⊗_R R_{f i}` is perfect for every `i`, then `K` is
perfect. -/
@[stacks 066Y]
theorem isPerfect_of_localizationSpan
    (hK : ∀ i, IsPerfect ((PseudoCoherence.localizationAwayFunctorAux.{u, v} (f i)).obj K)) :
    IsPerfect K := by
  have h i := (isPerfect_iff_pseudoCoherent_and_finiteTorDimension _).1.1 (hK i)
  choose a b hab using fun i ↦ (h i).2
  obtain ⟨a', ha'⟩ := Finite.bddBelow_range a
  obtain ⟨b', hb'⟩ := Finite.bddAbove_range b
  refine (isPerfect_and_hasFlatRepresentative_of_localizationSpan f hf K a' b'
    ((PseudoCoherence.isPseudoCoherentFrom_and_isPseudoCoherent_of_localization f hf K 0).2
      fun i ↦ (h i).1) (fun j hj ↦ isZero_homology_of_localizationSpan f hf K j fun i ↦
        homology_isZero_of_hasFlatRepresentative _ _ _ j (hab i) (hj.imp
          (·.trans_le (ha' ⟨i, rfl⟩)) (hb' ⟨i, rfl⟩ |>.trans_lt ·))) fun i ↦ ?_).1
  obtain ⟨E, hE, ha, hb, e⟩ := hab i
  exact ⟨b i, E, hE, E.isStrictlyGE_of_ge a' (a i) (ha' ⟨i, rfl⟩), hb, e⟩

end LocalizationSpan

/-! ### Faithfully flat descent -/

/-- **Stacks 068T.** Let `R → S` be a faithfully flat map of commutative rings and let `K` be a
complex of `R`-modules. If `K ⊗_R S` is perfect, then `K` is perfect. -/
@[stacks 068T]
theorem isPerfect_of_faithfullyFlat_baseChange
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.FaithfullyFlat)
    (K : CochainComplex (ModuleCat.{max u v w} R) ℤ)
    (hK : IsPerfect
      (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, v, max u v w} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K))) :
    IsPerfect (DerivedCategory.Q.obj K) := by
  let _ : Algebra R S := f.toAlgebra
  have : Module.FaithfullyFlat R S := hf
  let G := ModuleCat.extendScalars.{u, v, max u v w} f
  have : PreservesFiniteLimits G := ModuleCat.extendScalars_preservesFiniteLimits_of_flat _ hf.flat
  have : PreservesFiniteColimits G := ModuleCat.extendScalars_preservesFiniteColimits _
  obtain ⟨hpc, a, b, hamp⟩ :=
    (isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{v, max u w} _).1.1 hK
  refine (isPerfect_and_hasFlatRepresentative.{u, max v w}
    (exists_finiteProjective_of_flat_cokernel.{u, max v w} _ a b
      ((PseudoCoherence.isPseudoCoherentFrom_and_isPseudoCoherent_of_faithfullyFlat_baseChange.{u,
        v, max v w} f hf K 0).2 hpc)
      (fun j hj ↦ PseudoCoherence.isZero_derivedHomology_of_isZero_baseChange f hf K j
        (homology_isZero_of_hasFlatRepresentative _ a b j hamp hj)) fun F hb hF e ↦ ?_)).1
  obtain ⟨E, hE, ha, hb', ⟨eE⟩⟩ := hamp
  have := flat_tensorProduct_cokernel.{u, v, max u w} f F a b b hb hF
    ⟨E, hE, ha, hb', ⟨(G.mapDerivedCategoryFactors.app F).symm ≪≫ G.mapDerivedCategory.mapIso e ≪≫
      G.mapDerivedCategoryFactors.app K ≪≫ eE⟩⟩
  exact Module.Flat.of_flat_tensorProduct R _ S

end DCAG.Perfect
