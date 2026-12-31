/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Homology.ProjectiveDimension
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.DerivedCategories.DerivedCategory.HigherDerivedFunctors
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.MoreOnAlgebra.Duality.KoszulOrthogonality.AffineDetection
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.Functoriality
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.MoreOnAlgebra.HomotopyCofiber
public import Preliminaries.MoreOnAlgebra.IPowerTorsion.Resolution
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction

/-!
# Finite Koszul objects in the derived category of a ring

For a finite sequence `f₁, …, f_r` of elements of a commutative ring `A`, the Koszul object
`K(f₁, …, f_r)` of `D(A)` is AxiomMath's `DCAG.Koszul.Truncation.derivedKoszul f`: the Koszul
complex in degrees `-r, …, 0`.  It lies in `D^{≤0}(A)` and has cohomology annihilated by
`(f₁, …, f_r)`; the Koszul object of the powers `f₁^{e+1}, …, f_r^{e+1}` is an iterated extension
of copies of it.  That it is perfect is AxiomMath's
`DCAG.Perfect.isPerfect_extend_koszul`.

## Main results

* `DCAG.Koszul.Truncation.span_range_le_annihilator_homology_derivedKoszul`: the ideal
  `(f₁, …, f_r)` annihilates the cohomology of `K(f₁, …, f_r)`.
* `DCAG.Koszul.Truncation.derivedKoszul_pow_mem`: a class of objects closed under extensions that
  contains `K(f₁, …, f_r)` contains `K(f₁^{e+1}, …, f_r^{e+1})`.

## Implementation notes

The statements hold at every model of `D(ModuleCat.{u} A)`, as in AxiomMath.

## References

* [Nee24, Construction 7.3]
* [Stacks Project, Tag 0625](https://stacks.math.columbia.edu/tag/0625)
* [Stacks Project, Tag 062C](https://stacks.math.columbia.edu/tag/062C)
* [Stacks Project, Tag 0663](https://stacks.math.columbia.edu/tag/0663)
-/

public section

namespace DCAG.Koszul.Truncation

open CategoryTheory Limits Pretriangulated

universe w u

variable {A : Type u} [CommRing A] {r : ℕ}

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The Koszul object `K(f₁, …, f_r)` lies in `D^{≤0}(A)`. -/
lemma isLE_derivedKoszul (f : Fin r → A) : (derivedKoszul f).IsLE 0 := by
  rw [DerivedCategory.isLE_Q_obj_iff]
  infer_instance

/-- Multiplication by `f_i` is zero on the Koszul object `K(f₁, …, f_r)`: it is null-homotopic on
the Koszul complex (AxiomMath's `Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator`,
[Stacks, Tag 0663]). -/
lemma smul_id_derivedKoszul (f : Fin r → A) (i : Fin r) : f i • 𝟙 (derivedKoszul f) = 0 := by
  obtain ⟨h⟩ := (Koszul.koszulSeq_smul_nullHomotopic_and_span_le_annihilator f).1 i
  have hmap : HomologicalComplex.extendMap (f i • 𝟙 (Koszul.seqComplex f))
      ComplexShape.embeddingDownNat = f i • 𝟙 _ := by
    rw [HomologicalComplex.extendMap_smul, HomologicalComplex.extendMap_id]
  have hE := DerivedCategory.Q_map_eq_of_homotopy (C := ModuleCat.{u} A)
    (h.extend ComplexShape.embeddingDownNat)
  rwa [hmap, HomologicalComplex.extendMap_zero, Functor.map_zero, Functor.Linear.map_smul,
    CategoryTheory.Functor.map_id] at hE

/-- The ideal `(f₁, …, f_r)` annihilates the cohomology of `K(f₁, …, f_r)`. -/
lemma span_range_le_annihilator_homology_derivedKoszul (f : Fin r → A) (n : ℤ) :
    Ideal.span (Set.range f) ≤ Module.annihilator A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj (derivedKoszul f)) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine Module.mem_annihilator.2 fun x ↦ ?_
  have h := DCAG.Koszul.PowerLift.derivedHomologyMap_smul_id (derivedKoszul f) n (f i)
  rw [smul_id_derivedKoszul, Functor.map_zero] at h
  exact (congrArg (fun φ ↦ φ.hom x) h).symm

/-- The cohomology of `K(f₁, …, f_r)` is power torsion for the ideal `(f₁, …, f_r)`. -/
lemma isIPowerTorsion_homology_derivedKoszul (f : Fin r → A) (n : ℤ) :
    Module.IsIPowerTorsion A
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) n).obj (derivedKoszul f))
      (Ideal.span (Set.range f)) :=
  fun x ↦ ⟨1, one_pos, fun _ ha ↦ Module.mem_annihilator.1
    (span_range_le_annihilator_homology_derivedKoszul f n (by rwa [pow_one] at ha)) x⟩

variable (P : ObjectProperty (DerivedCategory (ModuleCat.{u} A))) [P.IsClosedUnderIsomorphisms]

/-- A class of objects of `D(A)` closed under isomorphisms contains the Koszul object of a sequence
when it contains that of a permutation of the sequence (AxiomMath's `Koszul.seqComplex_mulVec_iso`,
[Stacks, Tag 0625]). -/
lemma derivedKoszul_comp_perm_mem {f : Fin r → A} (hf : P (derivedKoszul f))
    (σ : Equiv.Perm (Fin r)) : P (derivedKoszul (f ∘ σ)) := by
  have hσ : IsUnit (σ.permMatrix A) := by
    refine IsUnit.of_mul_eq_one (σ⁻¹.permMatrix A) ?_
    rw [← Matrix.permMatrix_mul]
    simp
  obtain ⟨e⟩ := Koszul.seqComplex_mulVec_iso f _ hσ
  rw [Matrix.permMatrix_mulVec] at e
  exact P.prop_of_iso (DerivedCategory.Q.mapIso
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} A)).mapIso e)) hf

variable [P.IsTriangulatedClosed₂]

/-- A class of objects of `D(A)` closed under extensions contains `K(s, x * y)` when it contains
`K(s, x)` and `K(s, y)`: there is a distinguished triangle `K(s, y) ⟶ K(s, x * y) ⟶ K(s, x)`
(AxiomMath's `Koszul.exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone`,
[Stacks, Tag 062C]). -/
lemma derivedKoszul_snoc_mul_mem (s : Fin r → A) {x y : A}
    (hx : P (derivedKoszul (Fin.snoc s x))) (hy : P (derivedKoszul (Fin.snoc s y))) :
    P (derivedKoszul (Fin.snoc s (x * y))) := by
  obtain ⟨ψ, ⟨h⟩⟩ := Koszul.exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone s x y
  have hT := rot_of_distTriang _ (DerivedCategory.mappingCone_triangle_distinguished ψ)
  let K : CochainComplex (ModuleCat.{u} A) ℤ :=
    (Koszul.seqComplex (Fin.snoc s x)).extend ComplexShape.embeddingDownNat
  have e₃ : DerivedCategory.Q.obj K ≅ (DerivedCategory.Q.obj (K⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ :=
    (shiftNegShift (DerivedCategory.Q.obj K) 1).symm ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso ((DerivedCategory.Q.commShiftIso (-1 : ℤ)).app K).symm
  have hcone := P.ext_of_isTriangulatedClosed₂ _ hT hy (P.prop_of_iso e₃ hx)
  exact P.prop_of_iso (asIso (DerivedCategory.Q.map h.hom)).symm hcone

/-- A class of objects of `D(A)` closed under extensions contains the Koszul object of a sequence
whose `i`-th entry is `x * y` when it contains those with `i`-th entry `x` and `y`. -/
lemma derivedKoszul_update_mul_mem (s : Fin r → A) (i : Fin r) {x y : A}
    (hx : P (derivedKoszul (Function.update s i x)))
    (hy : P (derivedKoszul (Function.update s i y))) :
    P (derivedKoszul (Function.update s i (x * y))) := by
  obtain _ | r := r
  · exact i.elim0
  let σ := Equiv.swap i (Fin.last r)
  have key (z : A) : Function.update s i z ∘ σ = Fin.snoc (Fin.init (s ∘ σ)) z := by
    ext j
    refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [σ]
    · have : σ j.castSucc ≠ i := fun h ↦ by
        have := σ.injective (h.trans (Equiv.swap_apply_right i (Fin.last r)).symm)
        exact (Fin.castSucc_lt_last j).ne this
      simp [this, Fin.init]
  have h := derivedKoszul_snoc_mul_mem P (Fin.init (s ∘ σ))
    (key x ▸ derivedKoszul_comp_perm_mem P hx σ) (key y ▸ derivedKoszul_comp_perm_mem P hy σ)
  rw [← key] at h
  have h' := derivedKoszul_comp_perm_mem P h σ
  rwa [Function.comp_assoc, show ⇑σ ∘ ⇑σ = id from funext fun j ↦ Equiv.swap_apply_self _ _ j] at h'

/-- **Powers of a sequence** ([Nee24, Construction 7.3]): a class of objects of `D(A)` closed under
extensions that contains `K(f₁, …, f_r)` contains `K(f₁^{e+1}, …, f_r^{e+1})`. -/
theorem derivedKoszul_pow_mem {f : Fin r → A} (hf : P (derivedKoszul f)) (e : ℕ) :
    P (derivedKoszul fun i ↦ f i ^ (e + 1)) := by
  classical
  suffices ∀ s : Finset (Fin r), P (derivedKoszul fun i ↦ if i ∈ s then f i ^ (e + 1) else f i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert a s ha ih =>
    have ih' : P (derivedKoszul (Function.update
        (fun i ↦ if i ∈ s then f i ^ (e + 1) else f i) a (f a))) := by
      rwa [Function.update_eq_self_iff.2 (by simp [ha])]
    have h (n : ℕ) : P (derivedKoszul (Function.update
        (fun i ↦ if i ∈ s then f i ^ (e + 1) else f i) a (f a ^ (n + 1)))) := by
      induction n with
      | zero => simpa using ih'
      | succ n hn =>
        rw [pow_succ]
        exact derivedKoszul_update_mul_mem P _ a hn ih'
    convert h e using 2
    ext i
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]

end DCAG.Koszul.Truncation
