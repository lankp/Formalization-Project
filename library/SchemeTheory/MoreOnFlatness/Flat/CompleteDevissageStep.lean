/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/CompleteDevissageStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import Preliminaries.CommutativeAlgebra.GeometricallyIntegral.Defs

/-!
# Free maps that are isomorphisms at the generic point of the closed fibre

Let $R$ be a local ring with maximal ideal $\mathfrak m$, let $S$ be an $R$-algebra such that
$\mathfrak p = \mathfrak m S$ is prime, and let $N$ be an $S$-module. The file studies the maps
$S^{\oplus r} → N$ that are isomorphisms over $κ(\mathfrak p)$.

## Main definitions

* `Algebra.closedFiberIdeal`: the ideal $\mathfrak m S$
* `Module.freeMapAtResidueField`: for a finite module and a prime, a map from a finite free module
  that is an isomorphism over the residue field

## Main results

* `Module.mul_injective_of_notMem_closedFiber`: if $S$ is projective over $R$, multiplication by an
  element outside $\mathfrak p$ is injective
* `Module.mapQ_injective_of_residue_injective`: if $S^{\oplus r} → N$ is injective over
  $κ(\mathfrak p)$, then $S^{\oplus r} → N_{\mathfrak q}$ is injective modulo $\mathfrak m$
* `Module.localized_surjective_of_residue_surjective`: a map to a finite module that is surjective
  over the residue field of a prime is surjective after localization at that prime
* `Algebra.isGeometricallyIntegral_tensorProduct_residueField`: the fibre rings of a geometrically
  integral morphism of affine schemes are geometrically integral

## References

* [Stacks Project, Tag 05I3](https://stacks.math.columbia.edu/tag/05I3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v w

/-- The ideal $\mathfrak m S$ of an algebra $S$ over a local ring with maximal ideal $\mathfrak m$.
-/
abbrev Algebra.closedFiberIdeal (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsLocalRing R] [Algebra R S] : Ideal S :=
  (IsLocalRing.maximalIdeal R).map (algebraMap R S)

/-- For a finite module `N` and a prime ideal `p`, a map from a finite free module to `N` that is an
isomorphism over the residue field at `p`. -/
@[stacks 05I3 "construction of the free map"]
noncomputable def Module.freeMapAtResidueField
    (S : Type u) [CommRing S] (p : Ideal S) [p.IsPrime]
    (N : Type v) [AddCommGroup N] [Module S N] [Module.Finite S N] :
    Σ r : ℕ, { alpha : (Fin r → S) →ₗ[S] N //
      Function.Bijective (alpha.rTensor p.ResidueField) } := by
  classical
  apply Classical.choice
  have hspan : Submodule.span p.ResidueField
      (Set.range (fun n : N => (1 : p.ResidueField) ⊗ₜ[S] n)) = ⊤ := by
    change Submodule.span p.ResidueField
      (Set.range ((TensorProduct.mk S p.ResidueField N) 1)) = ⊤
    simpa using (Submodule.baseChange_span p.ResidueField (Set.univ : Set N)).symm
  obtain ⟨ι, a, -, hsp, hli⟩ :=
    exists_linearIndependent' p.ResidueField (fun n : N => (1 : p.ResidueField) ⊗ₜ[S] n)
  rw [hspan] at hsp
  let b : Basis ι p.ResidueField (p.ResidueField ⊗[S] N) := Basis.mk hli (by rw [hsp])
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let b' := b.reindex e
  let f : (Fin (Fintype.card ι) → S) →ₗ[S] N := (Pi.basisFun S _).constr S (a ∘ e.symm)
  refine ⟨⟨_, f, ?_⟩⟩
  have hf : f.baseChange p.ResidueField = b'.equivFun.symm.toLinearMap ∘ₗ
      (TensorProduct.piScalarRight S p.ResidueField p.ResidueField _).toLinearMap := by
    refine (Pi.basisFun S _ |>.baseChange p.ResidueField).ext fun i => ?_
    simp [f, b', b, Basis.coe_reindex, e, Function.comp_def]
  apply (LinearMap.lTensor_bij_iff_rTensor_bij p.ResidueField f).mp
  change Function.Bijective (f.baseChange p.ResidueField)
  rw [hf]
  exact b'.equivFun.symm.bijective.comp
    (TensorProduct.piScalarRight S p.ResidueField p.ResidueField _).bijective

namespace Module

/-- A universally injective linear map is injective. -/
lemma injective_of_universallyInjective {R : Type u} {M N : Type (max u v)} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : UniversallyInjective f) : Function.Injective f := by
  intro x y h
  apply ((TensorProduct.rid R M).symm.trans
    (TensorProduct.congr (LinearEquiv.refl R M) (ULift.moduleEquiv (R := R)).symm)).injective
  apply hf (ULift.{max u v, u} R)
  simp [h]

/-- Let `S` be a projective algebra over a local ring with maximal ideal $\mathfrak m$ such that
$\mathfrak m S$ is prime. Multiplication by an element of `S` outside $\mathfrak m S$ is injective.
-/
theorem mul_injective_of_notMem_closedFiber
    (R S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    [Module.Projective R S] [Module.Flat R S]
    (p : Ideal S) [p.IsPrime]
    (hp : p = Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R))
    (s : S) (hs : s ∉ p) : Function.Injective (fun x : S => s * x) := by
  let f := (LinearMap.lsmul S S s).restrictScalars R
  apply injective_of_universallyInjective f
  apply Module.Flat.rTensor_injective_of_projective_of_injective_mapQ_maximalIdeal
  have hsub : IsLocalRing.maximalIdeal R • (⊤ : Submodule R S) = p.restrictScalars R := by
    simp [hp]
  rw [DCAG.UniversalInjectivity.FGIdealTest.injective_mapQ_iff]
  intro x hx
  rw [Submodule.mem_comap, hsub] at hx
  rw [hsub]
  exact (Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hx).resolve_left hs

/-- If an element of a finite free module vanishes over the residue field at a prime `p`, then its
coordinates are in `p`. -/
theorem mem_smul_top_of_tmul_zero (S : Type u) [CommRing S]
    (p : Ideal S) [p.IsPrime] (r : ℕ) (x : Fin r → S)
    (hx : (1 : p.ResidueField) ⊗ₜ[S] x = 0) :
    x ∈ p • (⊤ : Submodule S (Fin r → S)) := by
  classical
  have hi (i : Fin r) : x i ∈ p := by
    simpa [Algebra.smul_def] using congrArg (fun z => TensorProduct.piScalarRight S
      p.ResidueField p.ResidueField (Fin r) z i) hx
  rw [← (Pi.basisFun S (Fin r)).sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (by simpa using hi i)
    Submodule.mem_top

/-- For primes `p ≤ q`, an element outside `q` is invertible on every module over the residue field
at `p`. -/
private theorem isUnit_algebraMap_end_residueField_tensorProduct {S : Type u} [CommRing S]
    {p q : Ideal S}
    [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) (N : Type w) [AddCommGroup N] [Module S N]
    (s : q.primeCompl) :
    IsUnit (algebraMap S (Module.End S (p.ResidueField ⊗[S] N)) s) := by
  have hs : IsUnit (algebraMap S p.ResidueField s) :=
    isUnit_iff_ne_zero.mpr (by simpa using fun h ↦ s.2 (hpq h))
  have h : ⇑(algebraMap S (Module.End S (p.ResidueField ⊗[S] N)) s) =
      fun z ↦ algebraMap S p.ResidueField s • z :=
    funext fun z ↦ (IsScalarTower.algebraMap_smul p.ResidueField (s : S) z).symm
  exact (Module.End.isUnit_iff _).mpr (h ▸ hs.smul_bijective)

/-- The map `N_q → κ(p) ⊗ N` for primes `p ≤ q`. -/
private noncomputable def localizedModuleToResidueField {S : Type u} [CommRing S] {p q : Ideal S}
    [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) (N : Type w) [AddCommGroup N] [Module S N] :
    LocalizedModule q.primeCompl N →ₗ[S] p.ResidueField ⊗[S] N :=
  LocalizedModule.lift q.primeCompl (TensorProduct.mk S p.ResidueField N 1)
    (isUnit_algebraMap_end_residueField_tensorProduct hpq N)

private theorem localizedModuleToResidueField_mkLinearMap {S : Type u} [CommRing S] {p q : Ideal S}
    [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) {N : Type w} [AddCommGroup N] [Module S N] (n : N) :
    localizedModuleToResidueField hpq N (LocalizedModule.mkLinearMap q.primeCompl N n) = 1 ⊗ₜ n :=
  LinearMap.congr_fun (LocalizedModule.lift_comp q.primeCompl _
    (isUnit_algebraMap_end_residueField_tensorProduct hpq N)) n

/-- The map `N_q → κ(p) ⊗ N` vanishes on `J N_q` for an ideal `J` of `R` with `J S ≤ p`. -/
private theorem localizedModuleToResidueField_eq_zero {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {p q : Ideal S} [p.IsPrime] [q.IsPrime] (hpq : p ≤ q) {J : Ideal R}
    (hJ : J.map (algebraMap R S) ≤ p) {N : Type w} [AddCommGroup N] [Module S N] [Module R N]
    [IsScalarTower R S N] {y : LocalizedModule q.primeCompl N}
    (hy : y ∈ J • (⊤ : Submodule R (LocalizedModule q.primeCompl N))) :
    localizedModuleToResidueField hpq N y = 0 := by
  refine Submodule.smul_induction_on hy (fun a ha y _ ↦ ?_) fun x y hx hy ↦ by
    rw [map_add, hx, hy, add_zero]
  rw [← IsScalarTower.algebraMap_smul S a y, map_smul,
    ← IsScalarTower.algebraMap_smul p.ResidueField,
    show algebraMap S p.ResidueField (algebraMap R S a) = 0 from
      Ideal.algebraMap_residueField_eq_zero.mpr (hJ (Ideal.mem_map_of_mem _ ha)), zero_smul]

/-- Let `R` be a local ring with maximal ideal $\mathfrak m$, let `p = 𝔪 S` be prime and let `q` be
a prime containing `p`. If `f : S^r → N` is injective over the residue field at `p`, then the
composite $S^r → N → N_q$ is injective modulo $\mathfrak m$. -/
theorem mapQ_injective_of_residue_injective
    (R S : Type u) [CommRing R] [CommRing S] [IsLocalRing R] [Algebra R S]
    (p q : Ideal S) [p.IsPrime] [q.IsPrime]
    (hp : p = Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R)) (hpq : p ≤ q)
    (N : Type w) [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
    (r : ℕ) (f : (Fin r → S) →ₗ[S] N) (hf : Function.Injective (f.rTensor p.ResidueField)) :
    let g := ((LocalizedModule.mkLinearMap q.primeCompl N).comp f).restrictScalars R
    Function.Injective (Submodule.mapQ (IsLocalRing.maximalIdeal R • ⊤)
      (IsLocalRing.maximalIdeal R • ⊤) g
      (Submodule.smul_top_le_comap_smul_top (IsLocalRing.maximalIdeal R) g)) := by
  dsimp only
  rw [DCAG.UniversalInjectivity.FGIdealTest.injective_mapQ_iff]
  intro x hx
  have hz : (1 : p.ResidueField) ⊗ₜ[S] f x = 0 :=
    (localizedModuleToResidueField_mkLinearMap hpq (f x)).symm.trans
      (localizedModuleToResidueField_eq_zero hpq hp.ge hx)
  have hxx : (1 : p.ResidueField) ⊗ₜ[S] x = 0 :=
    (LinearMap.lTensor_inj_iff_rTensor_inj p.ResidueField f).mpr hf (by simpa using hz)
  have hm : x ∈ (Ideal.map (algebraMap R S) (IsLocalRing.maximalIdeal R) •
      (⊤ : Submodule S (Fin r → S))).restrictScalars R :=
    hp ▸ mem_smul_top_of_tmul_zero S p r x hxx
  simpa only [Ideal.smul_restrictScalars, Submodule.restrictScalars_top] using hm

/-- A linear map to a finite module that is surjective over the residue field at a prime is
surjective after localization at that prime. -/
theorem localized_surjective_of_residue_surjective
    (S : Type u) [CommRing S] (p : Ideal S) [p.IsPrime]
    (M : Type v) [AddCommGroup M] [Module S M]
    (N : Type w) [AddCommGroup N] [Module S N] [Module.Finite S N]
    (f : M →ₗ[S] N) (hf : Function.Surjective (f.rTensor p.ResidueField)) :
    Function.Surjective (LocalizedModule.map p.primeCompl f) := by
  let C := N ⧸ LinearMap.range f
  let g := (LinearMap.range f).mkQ
  have ht : Function.Surjective (f.lTensor p.ResidueField) :=
    (LinearMap.lTensor_surj_iff_rTensor_surj p.ResidueField f).mpr hf
  have hg : g.lTensor p.ResidueField = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := ht x
    have hgf : g.comp f = 0 := by ext; simp [g]
    simp [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hgf]
  have hC : Subsingleton (p.ResidueField ⊗[S] C) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := g.lTensor_surjective p.ResidueField (Submodule.mkQ_surjective _) x
    obtain ⟨y, rfl⟩ := g.lTensor_surjective p.ResidueField (Submodule.mkQ_surjective _) y
    simp [hg]
  have hCp : Subsingleton (LocalizedModule p.primeCompl C) := by
    apply not_nontrivial_iff_subsingleton.mp
    rw [← Module.mem_support_iff (p := ⟨p, inferInstance⟩),
      Module.mem_support_iff_nontrivial_residueField_tensorProduct]
    exact not_nontrivial_iff_subsingleton.mpr hC
  exact fun x => (LocalizedModule.map_exact p.primeCompl f g f.exact_map_mkQ_range x).mp
    (Subsingleton.elim _ _)

end Module

/-- If `Spec S ⟶ Spec R` is geometrically integral, then the fibre ring `S ⊗[R] κ(p)` is a
geometrically integral `κ(p)`-algebra for every prime `p` of `R`. -/
theorem Algebra.isGeometricallyIntegral_tensorProduct_residueField
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap R S)))]
    (p : Ideal R) [p.IsPrime] :
    letI : Algebra p.ResidueField (S ⊗[R] p.ResidueField) :=
      Algebra.TensorProduct.rightAlgebra
    Algebra.IsGeometricallyIntegral p.ResidueField (S ⊗[R] p.ResidueField) := by
  have hiso : MorphismProperty.RespectsIso
      (@GeometricallyIntegral : MorphismProperty Scheme.{u}) := by
    rw [GeometricallyIntegral.eq_geometrically, geometrically_eq_universally]
    exact MorphismProperty.universally_respectsIso _
  change GeometricallyIntegral (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight : p.ResidueField →ₐ[R]
      S ⊗[R] p.ResidueField).toRingHom))
  have h : GeometricallyIntegral ((pullbackSpecIso R S p.ResidueField).inv ≫
      CategoryTheory.Limits.pullback.snd _ _) := by
    rw [MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIntegral)]
    infer_instance
  convert! h using 1
  exact (pullbackSpecIso_inv_snd R S p.ResidueField).symm

end
