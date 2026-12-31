/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/RelativelyPerfect/FlatComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Module
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Tensor
import Preliminaries.MoreOnAlgebra.FlatComplexBaseChange
import Preliminaries.MoreOnAlgebra.PseudoCoherent.FiniteFree

/-!
# Relatively perfect objects are finite complexes of relatively flat modules

Let `R → A` be flat of finite presentation. An object of `D(A)` is perfect relative to `R` if and
only if it is isomorphic to a finite complex of `A`-modules that are flat over `R` and finitely
presented over `A`.

## Main results

* `PseudoCoherence.pseudoCoherent_single_of_flat_finitePresentation`: an `A`-module that is flat
  over `R` and finitely presented over `A` is pseudo-coherent
* `PseudoCoherence.isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation`: the statement
  above

## References

* [Stacks Project, Tag 0DHV](https://stacks.math.columbia.edu/tag/0DHV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace PseudoCoherence

universe u v w

attribute [local instance] HasDerivedCategory.standard

open DCAG.PseudoCoherence DCAG.TorAmplitude

/-- Let `B = A ⊗_R S`. The base change to `B` of an injection of `A`-modules is injective if its
cokernel is flat over `R`. -/
lemma baseChange_injective_of_isPushout
    {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [Algebra.IsPushout R S A B]
    {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module A M] [Module A N] [Module A P]
    [Module R M] [Module R N] [Module R P]
    [IsScalarTower R A M] [IsScalarTower R A N] [IsScalarTower R A P]
    [Module.Flat R P]
    (f : M →ₗ[A] N) (g : N →ₗ[A] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : Function.Injective (f.baseChange B) := by
  let eM := Algebra.IsPushout.cancelBaseChange R S A B M
  let eN := Algebra.IsPushout.cancelBaseChange R S A B N
  have hi := LinearMap.lTensor_injective_of_exact_of_flat
    (g.restrictScalars R) hg (f.restrictScalars R) hf hex S
  have hc : ∀ z : S ⊗[R] M,
      eN.symm ((f.restrictScalars R).lTensor S z) = f.baseChange B (eM.symm z) := by
    intro z
    induction z with
    | tmul s m => simp [eM, eN, Algebra.IsPushout.cancelBaseChange_symm_tmul]
    | add x y hx hy => simp_all
  intro x y h
  apply eM.injective
  apply hi
  apply eN.symm.injective
  simpa only [hc, LinearEquiv.symm_apply_apply] using h

/-- Let `M` be a finitely presented `A`-module that is flat over `R`. There is a surjection from a
finite free module to `M` with finitely presented kernel. -/
private lemma exists_finite_free_surjective_finitePresentation_ker
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A]
    (M : Type w) [AddCommGroup M] [Module R M] [Module A M]
    [IsScalarTower R A M] [Module.Flat R M] [Module.FinitePresentation A M] :
    ∃ (F : Type (max u v w)) (_ : AddCommGroup F) (_ : Module A F) (p : F →ₗ[A] M),
      Module.Free A F ∧ Module.Finite A F ∧ Function.Surjective p ∧
        Module.FinitePresentation A p.ker := by
  obtain ⟨(R₀ : Type (max u v w)), (A₀ : Type (max u v w)), (M₀ : Type (max u v w)),
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, f, _, _, _, _, _, hbase⟩ :=
      (Module.Flat.exists_flat_models_and_eventually_flat.{u, v, w, 0, 0, 0, 0,
        max u v w, max u v w, max u v w} (R := R) (S := A) (M := M)).1
  have : IsNoetherianRing R₀ := Algebra.FiniteType.isNoetherianRing ℤ R₀
  have : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R₀ A₀
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' A₀ M₀
  let i := q.ker.subtype.baseChange A
  let p := hbase.equiv.toLinearMap.comp (q.baseChange A)
  have hi : Function.Injective i := baseChange_injective_of_isPushout (R := R₀) (S := R) (B := A)
    q.ker.subtype q q.ker.subtype_injective hq (LinearMap.exact_subtype_ker_map q)
  have he : Function.Exact i (q.baseChange A) :=
    lTensor_exact A (LinearMap.exact_subtype_ker_map q) hq
  have hp : LinearMap.range i = p.ker :=
    (LinearMap.exact_iff.1 he).symm.trans (LinearEquiv.ker_comp hbase.equiv _).symm
  have : Module.FinitePresentation A₀ q.ker := Module.finitePresentation_of_finite A₀ q.ker
  exact ⟨A ⊗[A₀] (Fin n → A₀), inferInstance, inferInstance, p, inferInstance, inferInstance,
    hbase.equiv.surjective.comp (LinearMap.lTensor_surjective A hq),
    .of_equiv ((LinearEquiv.ofInjective i hi).trans (.ofEq _ _ hp))⟩

/-- Let `R → A` be flat of finite presentation and `M` a finitely presented `A`-module that is flat
over `R`. Then `M` is `(-n)`-pseudo-coherent for every `n`. -/
private lemma pseudoCoherentFrom_single_of_flat_finitePresentation
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [Module.Flat R A] (n : ℕ) (M : ModuleCat.{max u v w} A)
    [Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)]
    [Module.FinitePresentation A M] :
    IsPseudoCoherentFrom
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} A) 0).obj M) (-(n : ℤ)) := by
  have : Small.{max u v w} A := inferInstance
  induction n generalizing M with
  | zero =>
    exact (modulePseudoCoherent_iff_finiteness_and_resolutions_of_small (R := A) M).1.2
      inferInstance
  | succ n ih =>
    let : Module R M := Module.compHom M (algebraMap R A)
    have : IsScalarTower R A M := .of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Flat R M :=
      inferInstanceAs (Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M))
    obtain ⟨F, _, _, p, _, _, hp, _⟩ :=
      exists_finite_free_surjective_finitePresentation_ker.{u, v, max u v w} (R := R) (A := A) M
    let : Module R F := Module.compHom F (algebraMap R A)
    have : IsScalarTower R A F := .of_algebraMap_smul fun _ _ ↦ rfl
    have : Module.Flat R F := Module.Flat.trans R A F
    have : Module.Flat R
        ((ModuleCat.restrictScalars (algebraMap R A)).obj (ModuleCat.of A p.ker)) :=
      DCAG.FlatComplex.flat_of_exact (R := R) (p.ker.subtype.restrictScalars R)
        (p.restrictScalars R) p.ker.subtype_injective hp (LinearMap.exact_subtype_ker_map p)
    let S : ShortComplex (ModuleCat.{max u v w} A) := .mk (ModuleCat.ofHom p.ker.subtype)
      (ModuleCat.ofHom p) (by ext x; exact x.property)
    have hS : S.ShortExact :=
      { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2
          (LinearMap.exact_subtype_ker_map p)
        mono_f := (ModuleCat.mono_iff_injective _).2 p.ker.subtype_injective
        epi_g := (ModuleCat.epi_iff_surjective _).2 hp }
    refine PseudoCoherence.isPseudoCoherent_of_distinguished_one _ hS.singleTriangle
      hS.singleTriangle_distinguished ?_ ((DCAG.PseudoCoherence.pseudoCoherent_iff_all _).1
        (isModulePseudoCoherent_of_finite_free F) _)
    simpa using ih (ModuleCat.of A p.ker)

/-- Let `R → A` be flat of finite presentation. A finitely presented `A`-module that is flat over
`R` is pseudo-coherent. -/
lemma pseudoCoherent_single_of_flat_finitePresentation
    {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FinitePresentation R A] [Module.Flat R A] (M : ModuleCat.{max u v w} A)
    [Module.Flat R ((ModuleCat.restrictScalars (algebraMap R A)).obj M)]
    [Module.FinitePresentation A M] :
    DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} A) 0).obj M) := by
  refine (DCAG.PseudoCoherence.pseudoCoherent_iff_all _).2 fun m ↦ ?_
  obtain hm | hm := lt_or_ge 0 m
  · exact isPseudoCoherentFrom_of_homology_isZero _ _ fun i hi ↦
      (DerivedCategory.isLE_iff _ 0).1 inferInstance i (hm.trans_le hi)
  · have := pseudoCoherentFrom_single_of_flat_finitePresentation.{u, v, w} (R := R) (-m).toNat M
    rwa [Int.toNat_of_nonneg (by lia), neg_neg] at this

section Main

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]
  [Module.Flat R A] [Algebra.FinitePresentation R A]
  (derivedTensor : DerivedCategory (ModuleCat.{max u v w} R) ⥤
      DerivedCategory (ModuleCat.{max u v w} R) ⥤ DerivedCategory (ModuleCat.{max u v w} R))
  (comparison : ∀ N : ModuleCat.{max u v w} R,
    DerivedCategory.Q ⋙ derivedTensor.flip.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N) ⟶
      (tensorModuleRight N).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (isLeftDerived : ∀ N : ModuleCat.{max u v w} R,
    (derivedTensor.flip.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{max u v w} R) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{max u v w} R) (ComplexShape.up ℤ)))

/-- Let `R → A` be flat of finite presentation. An object of `D(A)` is perfect relative to `R` if
and only if it is isomorphic to a finite complex of `A`-modules that are flat over `R` and finitely
presented over `A`. -/
@[stacks 0DHV]
theorem isRelativelyPerfect_iff_exists_bounded_flat_finitePresentation
    (K : DerivedCategory (ModuleCat.{max u v w} A)) :
    IsRelativelyPerfect.{u, v, w} derivedTensor comparison isLeftDerived K ↔
      ∃ (P : CochainComplex (ModuleCat.{max u v w} A) ℤ) (a b : ℤ),
        P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
        (∀ i : ℤ, Module.Flat R
          ((ModuleCat.restrictScalars (algebraMap R A)).obj (P.X i))) ∧
        (∀ i : ℤ, Module.FinitePresentation A (P.X i)) ∧
        Nonempty (K ≅ DerivedCategory.Q.obj P) := by
  refine ⟨exists_bounded_relativelyFlat_representative derivedTensor comparison isLeftDerived K,
    ?_⟩
  rintro ⟨P, a, b, hGE, hLE, hflat, hfp, ⟨e⟩⟩
  have := hGE
  have := hLE
  refine ⟨?_, hasFiniteTorDimension_of_bounded_relativelyFlat derivedTensor comparison
    isLeftDerived K P a b hflat e⟩
  refine DCAG.PseudoCoherence.IsPseudoCoherent.ofIso
    ((pseudoCoherentFrom_and_pseudoCoherent_of_boundedAbove P ⟨b, hLE⟩).2 ?_) e.symm
  intro i
  have := hflat i
  have := hfp i
  exact pseudoCoherent_single_of_flat_finitePresentation.{u, v, w} (R := R) (P.X i)

end Main

end PseudoCoherence
