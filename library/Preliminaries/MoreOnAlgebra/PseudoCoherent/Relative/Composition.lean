/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/PseudoCoherent/Relative/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation

/-!
# Relative pseudo-coherence along a composition of finite-type algebra maps

For a tower `R → A → B` of finite-type algebra maps in which `A` is pseudo-coherent relative to
`R`, an object of `D(B)` is pseudo-coherent relative to `A` exactly when it is pseudo-coherent
relative to `R`. So relative pseudo-coherence does not depend on how far down the tower the base
is taken, provided each step is relatively pseudo-coherent.

## Main results

* `PseudoCoherence.relativelyPseudoCoherent_iff_of_comp`: relative pseudo-coherence does not change
  under composition with a relatively pseudo-coherent algebra of finite type ([Stacks, Tag 067D]).

## References

* [The Stacks Project, Lemma 15.82.6 (067D)](https://stacks.math.columbia.edu/tag/067D)
-/

@[expose] public section

open CategoryTheory
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard

private lemma isModulePseudoCoherent_restrictScalars_ringEquiv
    {R : Type u} {S : Type u} [Ring R] [Ring S] (e : R ≃+* S) :
    IsModulePseudoCoherent (R := R)
      ((ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of S S)) := by
  let e' : R ≃ₗ[R] (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of S S) :=
    { e.toAddEquiv with map_smul' := fun r s ↦ e.map_mul r s }
  have := Module.Finite.equiv e'
  have := Module.Free.of_equiv e'
  exact DCAG.PseudoCoherence.isModulePseudoCoherent_of_finite_free _

/-- For an `R`-algebra `S` and an `R`-module `M`, the extension of scalars of `M` along
`algebraMap R S` is isomorphic, as an `S`-module, to the tensor product `S ⊗[R] M`. -/
noncomputable def extendScalarsAlgebraMapObjIso
    {R : Type u} {S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : ModuleCat.{u} R) :
    (ModuleCat.extendScalars (algebraMap R S)).obj M ≅
      ModuleCat.of S (TensorProduct R S M) := by
  have : SMulCommClass R S ((ModuleCat.restrictScalars (algebraMap R S)).obj
      (ModuleCat.of S S)) :=
    ⟨fun r s t ↦ mul_left_comm (algebraMap R S r) s (t : S)⟩
  let e : (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S) ≃ₗ[R] S :=
    { AddEquiv.refl S with map_smul' := fun r s ↦ (Algebra.smul_def (R := R) (A := S) r s).symm }
  let e' : (ModuleCat.extendScalars (algebraMap R S)).obj M ≃+ TensorProduct R S M :=
    (TensorProduct.congr e (LinearEquiv.refl R M)).toAddEquiv
  let l : (ModuleCat.extendScalars (algebraMap R S)).obj M ≃ₗ[S] TensorProduct R S M :=
    { e' with
      map_smul' := by
        change ∀ (s : S) (z : (ModuleCat.extendScalars (algebraMap R S)).obj M),
          e' (s • z) = s • e' z
        intro s z
        induction z using TensorProduct.inductionOn with
        | tmul t m => rfl
        | add z z' hz hz' =>
          exact (congrArg e' (smul_add s z z')).trans <| (map_add e' _ _).trans <|
            (congrArg₂ (· + ·) hz hz').trans <| (smul_add s _ _).symm.trans
              (congrArg (s • ·) (map_add e' z z').symm) }
  exact l.toModuleIso

/-- The base change `P[σ] ⊗[P] A` is `A[σ]`, linear over `P[σ]`. -/
private noncomputable def mvPolynomialTensorProductLinearEquiv
    {P : Type u} {A : Type u} [CommRing P] [CommRing A] [Algebra P A]
    (σ : Type*) : letI := (MvPolynomial.map (σ := σ) (algebraMap P A)).toAlgebra
    TensorProduct P (MvPolynomial σ P) A ≃ₗ[MvPolynomial σ P] MvPolynomial σ A := by
  letI := (MvPolynomial.map (σ := σ) (algebraMap P A)).toAlgebra
  let e := (Algebra.TensorProduct.comm P (MvPolynomial σ P) A).toRingEquiv.trans
    (MvPolynomial.algebraTensorAlgEquiv P A).toRingEquiv
  exact { e.toAddEquiv with
    map_smul' := by
      intro p z
      induction z using TensorProduct.inductionOn with
      | tmul q a =>
        change e ((p * q) ⊗ₜ[P] a) = _
        have hp : algebraMap (MvPolynomial σ P) (MvPolynomial σ A) p =
            MvPolynomial.map (algebraMap P A) p := rfl
        simp [e, Algebra.smul_def, mul_left_comm, hp]
      | add a b ha hb =>
        simp only [smul_add]
        calc
          e (p • a + p • b) = e (p • a) + e (p • b) := map_add e _ _
          _ = p • e a + p • e b := by simpa using congrArg₂ (· + ·) ha hb
          _ = p • (e a + e b) := (smul_add p (e a) (e b)).symm
          _ = p • e (a + b) := by rw [map_add] }

/-- Restriction of scalars of a complex along `g` and then `f` is restriction along the composite,
in the derived category. -/
private noncomputable def restrictScalarsCompIso
    {P : Type u} {S : Type u} {T : Type u}
    [Ring P] [Ring S] [Ring T]
    (f : P →+* S) (g : S →+* T) (h : P →+* T) (hh : h = g.comp f)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) :
    DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (((ModuleCat.restrictScalars g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars h).mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
  DerivedCategory.Q.mapIso
    ((Functor.mapHomologicalComplexCompIso
      (ModuleCat.restrictScalarsComp' f g h hh).symm (ComplexShape.up ℤ)).app K)

private lemma isRelativelyPseudoCoherentFrom_iff_polynomialPresentation
    {P : Type u} {T : Type u} [CommRing P] [CommRing T] [Algebra P T]
    [Algebra.FiniteType P T] (K : CochainComplex (ModuleCat.{u} T) ℤ) (m : ℤ)
    (n : ℕ) (f : MvPolynomial (Fin n) P →ₐ[P] T) (hf : Function.Surjective f) :
    IsRelativelyPseudoCoherentFrom (R := P) (DerivedCategory.Q.obj K) m ↔
      IsPseudoCoherentFrom (DerivedCategory.Q.obj
        (((ModuleCat.restrictScalars f.toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj K)) m := by
  let F := ModuleCat.restrictScalars.{u} f.toRingHom
  change (∀ (n : ℕ) (f : MvPolynomial (Fin n) P →ₐ[P] T), Function.Surjective f →
    IsPseudoCoherentFrom
    ((ModuleCat.restrictScalars f.toRingHom).mapDerivedCategory.obj
      (DerivedCategory.Q.obj K)) m) ↔ _
  exact ⟨fun h ↦ IsPseudoCoherentFrom.of_iso (h n f hf) (F.mapDerivedCategoryFactors.app K),
    fun h ↦ (isPseudoCoherentFrom_polynomialPresentation_independent
      (DerivedCategory.Q.obj K) m).1.mp ⟨n, f, hf,
        IsPseudoCoherentFrom.of_iso h (F.mapDerivedCategoryFactors.app K).symm⟩⟩

/-- If `A` is pseudo-coherent as a `P`-module via `φ`, then `MvPolynomial (Fin q) A` is
pseudo-coherent as a module over `MvPolynomial (Fin q) P` via `MvPolynomial.map φ`. -/
private lemma isModulePseudoCoherent_mvPolynomial_map {P A : Type u} [CommRing P] [CommRing A]
    (φ : P →+* A) (q : ℕ)
    (h : IsModulePseudoCoherent (R := P) ((ModuleCat.restrictScalars.{u} φ).obj
      (ModuleCat.of A A))) :
    IsModulePseudoCoherent (R := MvPolynomial (Fin q) P)
      ((ModuleCat.restrictScalars (MvPolynomial.map (σ := Fin q) φ)).obj
        (ModuleCat.of (MvPolynomial (Fin q) A) (MvPolynomial (Fin q) A))) := by
  let : Algebra P A := φ.toAlgebra
  have hExt := (extensionScalars_preserves_pseudoCoherent
    (MvPolynomial.C : P →+* MvPolynomial (Fin q) P)
    (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat P (MvPolynomial (Fin q) P)))
    ((ModuleCat.restrictScalars.{u} φ).obj (ModuleCat.of A A))).2 h
  let := (MvPolynomial.map (σ := Fin q) (algebraMap P A)).toAlgebra
  let eLift : MvPolynomial (Fin q) A ≃ₗ[MvPolynomial (Fin q) P]
      (ModuleCat.restrictScalars (MvPolynomial.map (σ := Fin q) φ)).obj
        (ModuleCat.of (MvPolynomial (Fin q) A) (MvPolynomial (Fin q) A)) :=
    { AddEquiv.refl _ with map_smul' := fun _ _ ↦ rfl }
  exact IsPseudoCoherent.ofIso hExt ((DerivedCategory.singleFunctor _ 0).mapIso
    (extendScalarsAlgebraMapObjIso (R := P) (S := MvPolynomial (Fin q) P)
      ((ModuleCat.restrictScalars φ).obj (ModuleCat.of A A)) ≪≫
      ((mvPolynomialTensorProductLinearEquiv (P := P) (A := A) (Fin q)).trans eLift).toModuleIso))

/-- The base change of the coefficients is pseudo-coherent over the polynomial ring. -/
private theorem isModulePseudoCoherent_restrictScalars_of_surjective {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (hA : IsModuleRelativelyPseudoCoherent (R := R) (A := A) A) {n : ℕ}
    {α : MvPolynomial (Fin n) R →ₐ[R] A}
    (hα : Function.Surjective (⇑α : MvPolynomial (Fin n) R → A)) (q : ℕ) :
    IsModulePseudoCoherent (R := (MvPolynomial (Fin q) (MvPolynomial (Fin n) R)))
      ((ModuleCat.restrictScalars (MvPolynomial.map α.toRingHom)).obj
      (ModuleCat.of (MvPolynomial (Fin q) A) (MvPolynomial (Fin q) A))) :=
  let P : Type (max u 0) := MvPolynomial (Fin n) R
  isModulePseudoCoherent_mvPolynomial_map α.toRingHom q <|
    (pseudoCoherent_iff_all ((DerivedCategory.singleFunctor (ModuleCat.{u} P) 0).obj
      ((ModuleCat.restrictScalars α.toRingHom).obj (ModuleCat.of A A)))).mpr fun d ↦
    IsPseudoCoherentFrom.of_iso (hA d n α hα)
      (((ModuleCat.restrictScalars α.toRingHom).mapDerivedCategorySingleFunctor 0).app _)

/-- For presentations of `A` over `R` and of `B` over `A` by polynomial rings, relative
pseudo-coherence over `A` and over `R` agree. -/
private lemma relativelyPseudoCoherentFrom_iff_of_presentations
    {R : Type u} {A : Type u} {B : Type u}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FiniteType R A] [Algebra.FiniteType A B] [Algebra.FiniteType R B]
    (hA : IsModuleRelativelyPseudoCoherent (R := R) (A := A) A)
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (d : ℤ) {n q : ℕ}
    (α : MvPolynomial (Fin n) R →ₐ[R] A) (hα : Function.Surjective α)
    (β : MvPolynomial (Fin q) A →ₐ[A] B) (hβ : Function.Surjective β) :
    IsRelativelyPseudoCoherentFrom (R := A) (DerivedCategory.Q.obj K) d ↔
      IsRelativelyPseudoCoherentFrom (R := R) (DerivedCategory.Q.obj K) d := by
  let P := MvPolynomial (Fin n) R
  let S := MvPolynomial (Fin q) P
  let T := MvPolynomial (Fin q) A
  let f : S →+* T := MvPolynomial.map α.toRingHom
  let δ : S →ₐ[R] B := (β.restrictScalars R).comp (MvPolynomial.mapAlgHom α)
  have hf : Function.Surjective f := MvPolynomial.map_surjective α.toRingHom hα
  have hδ : Function.Surjective δ := hβ.comp hf
  let e : MvPolynomial (Fin (q + n)) R ≃ₐ[R] S :=
    (MvPolynomial.renameEquiv R (finSumFinEquiv (m := q) (n := n)).symm).trans
      (MvPolynomial.sumAlgEquiv R (Fin q) (Fin n))
  let γ : MvPolynomial (Fin (q + n)) R →ₐ[R] B := δ.comp e.toAlgHom
  have hγ : Function.Surjective γ := hδ.comp e.surjective
  rw [isRelativelyPseudoCoherentFrom_iff_polynomialPresentation K d q β hβ,
    isRelativelyPseudoCoherentFrom_iff_polynomialPresentation K d (q + n) γ hγ]
  let L := ((ModuleCat.restrictScalars β.toRingHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  let M := ((ModuleCat.restrictScalars δ.toRingHom).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj K
  exact
    (pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars.{_, _, u} f
    (isModulePseudoCoherent_restrictScalars_of_surjective hA hα q) L d).1.trans <|
    (isPseudoCoherentFrom_iso_iff
      (restrictScalarsCompIso f β.toRingHom δ.toRingHom rfl K) d).trans <|
    (pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars.{_, _, u}
      e.toRingEquiv.toRingHom
      (isModulePseudoCoherent_restrictScalars_ringEquiv e.toRingEquiv) M d).1.trans <|
    isPseudoCoherentFrom_iso_iff
      (restrictScalarsCompIso e.toRingEquiv.toRingHom δ.toRingHom γ.toRingHom rfl K) d

/-- Relative pseudo-coherence of a complex over `A` and over `R` agree if `A` is pseudo-coherent
relative to `R`. -/
private lemma relativelyPseudoCoherent_iff_of_comp_complex
    {R : Type u} {A : Type u} {B : Type u}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FiniteType R A] [Algebra.FiniteType A B]
    (hA : IsModuleRelativelyPseudoCoherent (R := R) (A := A) A)
    (K : CochainComplex (ModuleCat.{u} B) ℤ) (m : ℤ) :
    letI : Algebra.FiniteType R B :=
      Algebra.FiniteType.trans (R := R) (S := A) (A := B) inferInstance inferInstance
    (IsRelativelyPseudoCoherentFrom (R := A) (DerivedCategory.Q.obj K) m ↔
      IsRelativelyPseudoCoherentFrom (R := R) (DerivedCategory.Q.obj K) m) ∧
    (IsRelativelyPseudoCoherent (R := A) (DerivedCategory.Q.obj K) ↔
      IsRelativelyPseudoCoherent (R := R) (DerivedCategory.Q.obj K)) := by
  let : Algebra.FiniteType R B :=
    Algebra.FiniteType.trans (R := R) (S := A) (A := B) inferInstance inferInstance
  obtain ⟨n, α, hα⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  obtain ⟨q, β, hβ⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp inferInstance
  have main d := relativelyPseudoCoherentFrom_iff_of_presentations hA K d α hα β hβ
  exact ⟨main m, forall_congr' main⟩

private lemma isRelativelyPseudoCoherentFrom_iff_of_iso
    {R : Type u} {B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] {K L : DerivedCategory (ModuleCat.{u} B)}
    (e : K ≅ L) (m : ℤ) :
    IsRelativelyPseudoCoherentFrom (R := R) K m ↔
      IsRelativelyPseudoCoherentFrom (R := R) L m := by
  exact ⟨.of_iso e m, .of_iso e.symm m⟩

/-- Stacks 067D. Relative pseudo-coherence is invariant under composition with a relatively
pseudo-coherent finite-type algebra, for every object of the derived category. See also
[SGA, 6 I 2.14]. -/
@[stacks 067D]
theorem relativelyPseudoCoherent_iff_of_comp
    {R : Type u} {A : Type u} {B : Type u}
    [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B]
    [Algebra.FiniteType R A] [Algebra.FiniteType A B]
    (hA : IsModuleRelativelyPseudoCoherent (R := R) (A := A) A)
    (K : DerivedCategory (ModuleCat.{u} B)) (m : ℤ) :
    letI : Algebra.FiniteType R B :=
      Algebra.FiniteType.trans (R := R) (S := A) (A := B) inferInstance inferInstance
    (IsRelativelyPseudoCoherentFrom (R := A) K m ↔
      IsRelativelyPseudoCoherentFrom (R := R) K m) ∧
    (IsRelativelyPseudoCoherent (R := A) K ↔
      IsRelativelyPseudoCoherent (R := R) K) := by
  let : Algebra.FiniteType R B :=
    Algebra.FiniteType.trans (R := R) (S := A) (A := B) inferInstance inferInstance
  let L := (DerivedCategory.Q (C := ModuleCat.{u} B)).objPreimage K
  let e := (DerivedCategory.Q (C := ModuleCat.{u} B)).objObjPreimageIso K
  have main (d : ℤ) : IsRelativelyPseudoCoherentFrom (R := A) K d ↔
      IsRelativelyPseudoCoherentFrom (R := R) K d :=
    (isRelativelyPseudoCoherentFrom_iff_of_iso (R := A) e d).symm.trans
      ((relativelyPseudoCoherent_iff_of_comp_complex hA L d).1.trans
        (isRelativelyPseudoCoherentFrom_iff_of_iso (R := R) e d))
  exact ⟨main m, forall_congr' main⟩

end PseudoCoherence
