/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/PerfectPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.CommutativeAlgebra.RegularRing.Defs
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.MvPolynomial.RegularRing
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import Preliminaries.MoreOnAlgebra.RingTheory.PseudoCoherentMap.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatResolution
import Preliminaries.MoreOnAlgebra.Flat
import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate

/-!
# Perfect ring maps and finite projective resolutions

A ring map `A → B` is perfect exactly when `B` can be written as `A[x_1, …, x_n]/I` in such a way
that `B`, viewed as a module over the polynomial algebra, admits a finite resolution by finite
projective modules over that algebra, and then this holds for every such presentation.

## Main results

* `Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof`: `Algebra.Perfect` is
  pseudo-coherence together with finite Tor dimension, given by a bounded complex of flat modules
  joined to `B[0]` by a roof of quasi-isomorphisms.
* `Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension`: the same, with finite Tor
  dimension read off any certified derived tensor product on any model of `D(A)`.
* `Algebra.perfect_iff_exists_finite_projective_resolution`: `A → B` is perfect exactly when `B` has
  a finite resolution by finite projective modules over a polynomial algebra that surjects onto it.
* `Algebra.Perfect.exists_finite_projective_resolution`: a perfect algebra has a finite resolution
  by finite projective modules over the polynomial algebra of each of its finite polynomial
  presentations.
* `Algebra.Perfect.of_flat_of_finitePresentation`: a flat algebra of finite presentation is perfect.

## References

* [The Stacks Project, Lemma 15.83.2 (068Y)](https://stacks.math.columbia.edu/tag/068Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace RingHom

universe u v w

attribute [local instance] HasDerivedCategory.standard

/-! ### Global dimension of the fibres of a polynomial algebra -/

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Global dimension is invariant under a ring isomorphism. -/
theorem ringGlobalDimension_le_of_ringEquiv
    {R S : Type u} [Ring R] [Ring S] (e : R ≃+* S) (d : WithBot ℕ∞)
    (h : ringGlobalDimension S ≤ d) : ringGlobalDimension R ≤ d := by
  refine iSup_le fun M ↦ ?_
  let N := (ModuleCat.restrictScalars e.symm.toRingHom).obj M
  let eM : N ≃ₛₗ[RingHomClass.toRingHom e.symm] M :=
    { __ := AddEquiv.refl M
      map_smul' := fun _ _ ↦ rfl }
  rw [← ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e.symm eM]
  exact (le_iSup (fun X : ModuleCat.{u} S ↦ projectiveDimension X) N).trans h

open MvPolynomial in
/-- Every fibre of `A[x_1, …, x_n]` over `A` is a polynomial algebra in `n` variables over a
field, so has global dimension at most `n`. -/
theorem polynomial_fibre_globalDimension_le
    (A : Type u) [CommRing A] (n : ℕ) (p : PrimeSpectrum A) :
    ringGlobalDimension (TensorProduct A (MvPolynomial (Fin n) A) p.asIdeal.ResidueField)
      ≤ n := by
  let e :=
    (Algebra.TensorProduct.comm A (MvPolynomial (Fin n) A)
        p.asIdeal.ResidueField).toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv A p.asIdeal.ResidueField).toRingEquiv
  apply ringGlobalDimension_le_of_ringEquiv e n
  simpa only [ringGlobalDimension, Nat.card_fin] using
    (isRegularRing_and_iSup_projectiveDimension_eq.{u, 0, u}
      p.asIdeal.ResidueField (Fin n)).2.1.le

/-! ### Transport along a polynomial presentation -/

/-- For a surjection `α : S → B` from an `A`-algebra `S`, the restriction to `A` of `B[0]` over
`S` is `B[0]` over `A`. -/
noncomputable def restrictScalarsSingleIso
    {A S B : Type u} [CommRing A] [CommRing S] [CommRing B]
    [Algebra A S] [Algebra A B] (α : S →ₐ[A] B) :
    letI : Module S B := Module.compHom B α.toRingHom
    (ModuleCat.restrictScalars (algebraMap A S)).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} S) 0).obj (ModuleCat.of S B)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A B) := by
  let : Module S B := Module.compHom B α.toRingHom
  let F := ModuleCat.restrictScalars (algebraMap A S)
  let e : F.obj (ModuleCat.of S B) ≅ ModuleCat.of A B :=
    ((show F.obj (ModuleCat.of S B) ≃+ ModuleCat.of A B from AddEquiv.refl B).toLinearEquiv
      fun a b ↦ by
        change α (algebraMap A S a) * (show B from b) = a • (show B from b)
        rw [α.commutes, Algebra.smul_def]).toModuleIso
  exact (F.mapDerivedCategorySingleFunctor 0).app (ModuleCat.of S B) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).mapIso e

/-! ### Pseudo-coherence through one presentation -/

/-- A ring map is pseudo-coherent exactly when, for some finite polynomial presentation of the
target, the target becomes a pseudo-coherent object over the polynomial algebra. -/
private theorem _root_.Algebra.pseudoCoherent_iff_exists_polynomialPresentation
    (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] :
    Algebra.PseudoCoherent A B ↔
      ∃ (n : ℕ) (α : MvPolynomial (Fin n) A →ₐ[A] B), Function.Surjective α ∧
        PseudoCoherence.IsPseudoCoherent
          ((ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategory.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B))) := by
  rw [Algebra.pseudoCoherent_iff_exists_isModuleRelativelyPseudoCoherent]
  constructor
  · rintro ⟨hfin, h⟩
    let := hfin
    obtain ⟨n, α, hα⟩ :=
      (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp hfin
    exact ⟨n, α, hα, (DCAG.PseudoCoherence.pseudoCoherent_iff_all _).mpr fun m ↦ h m n α hα⟩
  · rintro ⟨n, α, hα, h⟩
    have hfin := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mpr
      ⟨n, α, hα⟩
    let := hfin
    exact ⟨hfin, fun m n' α' hα' ↦
      (PseudoCoherence.isPseudoCoherentFrom_polynomialPresentation_independent (R := A)
        ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) m).1.mp
        ⟨n, α, hα, (DCAG.PseudoCoherence.pseudoCoherent_iff_all _).mp h m⟩ n' α' hα'⟩

/-- Over a presentation `α : A[x_1, …, x_n] → B`, the restriction of `B[0]` from `B` to the
polynomial algebra is `B[0]` over the polynomial algebra. -/
private noncomputable def restrictScalarsPresentationIso
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (α : MvPolynomial (Fin n) A →ₐ[A] B) :
    letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    (ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (MvPolynomial (Fin n) A)) 0).obj
        (ModuleCat.of (MvPolynomial (Fin n) A) B) :=
  ((ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategorySingleFunctor 0).app
    (ModuleCat.of B B)

/-- Over a presentation `α : A[x_1, …, x_n] → B`, the restriction to `A` of `B[0]` over `B` is
`B[0]` over `A`. -/
private noncomputable def restrictScalarsToBaseIso
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}
    (α : MvPolynomial (Fin n) A →ₐ[A] B) :
    letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    (ModuleCat.restrictScalars (algebraMap A (MvPolynomial (Fin n) A))).mapDerivedCategory.obj
        ((ModuleCat.restrictScalars.{u} α.toRingHom).mapDerivedCategory.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A B) :=
  (ModuleCat.restrictScalars (algebraMap A (MvPolynomial (Fin n) A))).mapDerivedCategory.mapIso
      (restrictScalarsPresentationIso α) ≪≫ restrictScalarsSingleIso α

/-! ### Finite projective resolutions over a polynomial presentation -/

/-- A finite resolution by projective modules over a flat algebra is a flat roof. A resolution
of a `P`-module `M` by projective `P`-modules that vanishes above degree `d`, over a flat
`A`-algebra `P`, restricts to a bounded complex of flat `A`-modules joined to `M[0]` by a roof of
quasi-isomorphisms. The complex is the cochain complex of the resolution read as a Mathlib
`ProjectiveResolution` (`ProjectiveResolution.cochainComplex`, with its quasi-isomorphism
`ProjectiveResolution.π'`), restricted to `A`. -/
private theorem exists_flat_roof_restrictScalars {A P : Type u} [CommRing A] [CommRing P]
    [Algebra A P] [Module.Flat A P] {M : Type u} [AddCommGroup M] [Module A M] [Module P M]
    [IsScalarTower A P M] {d : ℕ}
    (F : ModuleResolution P M) (hF : ∀ i : ℕ, Module.Projective P (F.complex.X i))
    (hzero : ∀ i : ℕ, d < i → IsZero (F.complex.X i)) :
    ∃ (a b : ℤ) (E : CochainComplex (ModuleCat.{u} A) ℤ), (∀ i, Module.Flat A (E.X i)) ∧
      E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        CochainComplex.QuasiIsoRoof E
          ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A M)) := by
  let G := ModuleCat.restrictScalars.{u} (algebraMap A P)
  let R : ProjectiveResolution (ModuleCat.of P M) :=
    { complex := F.complex
      projective := fun n ↦ have := hF n; inferInstance
      hasHomology := F.hasHomology
      π := F.π
      quasiIso := F.quasiIso }
  let eM : G.obj (ModuleCat.of P M) ≃ₗ[A] M :=
    { toFun := fun m ↦ (m : M)
      invFun := fun m ↦ (m : G.obj (ModuleCat.of P M))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a m ↦ IsScalarTower.algebraMap_smul P a (show M from m) }
  have hGE : R.cochainComplex.IsStrictlyGE (-(d : ℤ)) := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat (by lia : i ≤ 0)
    exact (hzero k (by lia)).of_iso (R.cochainComplexXIso _ k)
  refine ⟨-(d : ℤ), 0, (G.mapHomologicalComplex _).obj R.cochainComplex, fun i ↦ ?_,
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff (K := R.cochainComplex) G _).2 hGE,
    (CochainComplex.isStrictlyLE_mapHomologicalComplex_obj_iff (K := R.cochainComplex) G _).2
      inferInstance,
    ((CochainComplex.QuasiIsoRoof.of_quasiIso R.π' inferInstance).map G).precomp_right_iso
      ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).mapIso eM.toModuleIso.symm ≪≫
        ((G.mapCochainComplexSingleFunctor 0).app (ModuleCat.of P M)).symm)⟩
  let : Module A (R.cochainComplex.X i) := Module.compHom _ (algebraMap A P)
  have : IsScalarTower A P (R.cochainComplex.X i) := .of_algebraMap_smul fun _ _ ↦ rfl
  exact Module.Flat.trans A P (R.cochainComplex.X i)

/-- If `A → B` is pseudo-coherent and `B[0]` is joined by a roof of quasi-isomorphisms to a bounded
complex of flat `A`-modules, then for every finite polynomial presentation `α : A[x_1, …, x_n] → B`,
`B` has a finite resolution by finite projective `A[x_1, …, x_n]`-modules: the fibres of the
polynomial algebra over `A` have global dimension at most `n`. -/
private theorem exists_finite_projective_resolution_of_exists_flat_roof {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [Algebra.PseudoCoherent A B]
    (hroof : ∃ (a b : ℤ) (E : CochainComplex (ModuleCat.{u} A) ℤ), (∀ i, Module.Flat A (E.X i)) ∧
      E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
        CochainComplex.QuasiIsoRoof E
          ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A B)))
    {n : ℕ} (α : MvPolynomial (Fin n) A →ₐ[A] B) (hα : Function.Surjective α) :
    letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    ∃ (d : ℕ) (F : ModuleResolution (MvPolynomial (Fin n) A) B),
      (∀ i, Module.Finite (MvPolynomial (Fin n) A) (F.complex.X i) ∧
        Module.Projective (MvPolynomial (Fin n) A) (F.complex.X i)) ∧
      ∀ i, d < i → IsZero (F.complex.X i) := by
  let D := DCAG.TorAmplitude.canonicalCertifiedDerivedTensoring A
  obtain ⟨a, b, hamp⟩ :=
    (DCAG.TorAmplitude.moduleHasFiniteTorDimension_iff_exists_flat_roof D.comparison
      D.isLeftDerived (ModuleCat.of A B)).mpr hroof
  have hpseudo := (PseudoCoherence.isPseudoCoherentFrom_polynomialPresentation_independent
    (R := A) ((DerivedCategory.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B)) 0).2.mp
    ((Algebra.pseudoCoherent_iff_exists_polynomialPresentation A B).mp inferInstance) n α hα
  let : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
  let eR := restrictScalarsToBaseIso α
  exact (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution B).mp
    (DCAG.Perfect.isPerfect_of_iso (restrictScalarsPresentationIso α).symm
      (DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le
        a b n (polynomial_fibre_globalDimension_le A n) _ hpseudo fun E hbdd hflat he ↦
          DCAG.Perfect.hasTorAmplitudeIn_flatRepresentative_of_hasTorAmplitude
            D.comparison D.isLeftDerived _ a b hamp E hbdd hflat (he.map fun e ↦ eR.symm ≪≫ e)).1)

/-! ### Perfect algebras as pseudo-coherent algebras of finite Tor dimension -/

/-- An `A`-algebra `B` is perfect in the sense of `Algebra.Perfect` (a resolution by finite free
modules and finite projective dimension over a polynomial presentation) exactly when it is
pseudo-coherent and `B` has finite Tor dimension as an `A`-module: there is a bounded complex of
flat `A`-modules joined to `B[0]` by a roof of quasi-isomorphisms ([Stacks, Tag 068Y]). For the
forward direction a finite resolution by finite projective modules over a polynomial algebra is
restricted to `A`. For the reverse one, a pseudo-coherent module over the polynomial algebra that
has finite Tor dimension over `A` is perfect
(`DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_of_fibre_globalDimension_le`). -/
@[stacks 068Y]
theorem _root_.Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] :
    Algebra.Perfect A B ↔
      Algebra.PseudoCoherent A B ∧
        ∃ (a b : ℤ) (E : CochainComplex (ModuleCat.{u} A) ℤ), (∀ i, Module.Flat A (E.X i)) ∧
          E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
            CochainComplex.QuasiIsoRoof E
              ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A B)) := by
  rw [Algebra.perfect_iff_pseudoCoherent_and_exists_finite_projective_resolution]
  refine and_congr_right fun _ ↦ ⟨fun ⟨n, α, hα, d, F, hF, hd⟩ ↦ ?_, fun hroof ↦ ?_⟩
  · let : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    have : Module.Flat A (MvPolynomial (Fin n) A) := Module.Flat.of_free
    have : IsScalarTower A (MvPolynomial (Fin n) A) B := .of_algebraMap_smul fun a b ↦
      (congrArg (· * b) (α.commutes a)).trans (Algebra.smul_def a b).symm
    exact exists_flat_roof_restrictScalars F (fun i ↦ (hF i).2) hd
  · obtain ⟨n, α, hα⟩ :=
      (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := A) (S := B)).mp inferInstance
    exact ⟨n, α, hα, exists_finite_projective_resolution_of_exists_flat_roof hroof α hα⟩

/-- Stacks 068Y.  Let `A` and `B` be in one universe.  Then `B` is perfect over `A` if and only if,
for some presentation `α : A[x₁, …, xₙ] → B`, the `A[x₁, …, xₙ]`-module `B` has a finite resolution
by finite projective modules. -/
theorem _root_.Algebra.perfect_iff_exists_finite_projective_resolution {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] :
    Algebra.Perfect A B ↔
      ∃ (n : ℕ) (α : MvPolynomial (Fin n) A →ₐ[A] B), Function.Surjective α ∧
        letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
        ∃ (d : ℕ) (F : ModuleResolution (MvPolynomial (Fin n) A) B),
          (∀ i, Module.Finite (MvPolynomial (Fin n) A) (F.complex.X i) ∧
            Module.Projective (MvPolynomial (Fin n) A) (F.complex.X i)) ∧
          ∀ i, d < i → IsZero (F.complex.X i) := by
  refine Algebra.perfect_iff_pseudoCoherent_and_exists_finite_projective_resolution.trans
    (and_iff_right_of_imp fun ⟨n, α, hα, hres⟩ ↦ ?_)
  let : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
  obtain ⟨hpseudo, -⟩ :=
    (DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension _).1.mp
      (DCAG.Perfect.isPerfect_of_iso (restrictScalarsPresentationIso α)
        ((DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution B).mpr
          hres))
  exact (Algebra.pseudoCoherent_iff_exists_polynomialPresentation A B).mpr ⟨n, α, hα, hpseudo⟩

/-- Stacks 068Y.  If `B` is perfect over `A`, then for every presentation `α : A[x₁, …, xₙ] → B` the
`A[x₁, …, xₙ]`-module `B` has a finite resolution by finite projective modules. -/
theorem _root_.Algebra.Perfect.exists_finite_projective_resolution {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] [h : Algebra.Perfect A B] {n : ℕ}
    (α : MvPolynomial (Fin n) A →ₐ[A] B) (hα : Function.Surjective α) :
    letI : Module (MvPolynomial (Fin n) A) B := Module.compHom B α.toRingHom
    ∃ (d : ℕ) (F : ModuleResolution (MvPolynomial (Fin n) A) B),
      (∀ i, Module.Finite (MvPolynomial (Fin n) A) (F.complex.X i) ∧
        Module.Projective (MvPolynomial (Fin n) A) (F.complex.X i)) ∧
      ∀ i, d < i → IsZero (F.complex.X i) :=
  exists_finite_projective_resolution_of_exists_flat_roof
    (Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof.mp h).2 α hα

/-- An `A`-algebra `B` is perfect exactly when it is pseudo-coherent and `B` has finite Tor
dimension as an `A`-module, read off any certified derived tensor product on any model of `D(A)`. -/
theorem _root_.Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {derivedTensor :
      DerivedCategory (ModuleCat.{u} A) ⥤
        DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (comparison : ∀ N : ModuleCat.{u} A,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N) ⟶
        (DCAG.TorAmplitude.tensorModuleRight N).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} A,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))) :
    Algebra.Perfect A B ↔
      Algebra.PseudoCoherent A B ∧
        DCAG.TorAmplitude.ModuleHasFiniteTorDimension derivedTensor comparison
          isLeftDerived (ModuleCat.of A B) :=
  Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof.trans
    (and_congr_right' (DCAG.TorAmplitude.moduleHasFiniteTorDimension_iff_exists_flat_roof
      comparison isLeftDerived _).symm)

/-- The Tor half of a perfect algebra, at any model of `D(A)` and any certified derived tensor
product: `B` has finite Tor dimension as an `A`-module. -/
theorem _root_.Algebra.Perfect.moduleHasFiniteTorDimension {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [h : Algebra.Perfect A B]
    [HasDerivedCategory.{w} (ModuleCat.{u} A)]
    {derivedTensor :
      DerivedCategory (ModuleCat.{u} A) ⥤
        DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A)}
    (comparison : ∀ N : ModuleCat.{u} A,
      DerivedCategory.Q ⋙
          derivedTensor.flip.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N) ⟶
        (DCAG.TorAmplitude.tensorModuleRight N).mapHomologicalComplex
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (isLeftDerived : ∀ N : ModuleCat.{u} A,
      (derivedTensor.flip.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj N)).IsLeftDerivedFunctor
        (comparison N)
        (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))) :
    DCAG.TorAmplitude.ModuleHasFiniteTorDimension derivedTensor comparison isLeftDerived
      (ModuleCat.of A B) :=
  ((Algebra.perfect_iff_pseudoCoherent_and_moduleHasFiniteTorDimension comparison
    isLeftDerived).mp h).2

/-- Stacks 067J. A flat algebra of finite presentation is perfect. -/
@[stacks 067J]
theorem _root_.Algebra.Perfect.of_flat_of_finitePresentation (A : Type u) (B : Type v)
    [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] [Algebra.FinitePresentation A B] :
    Algebra.Perfect A B := by
  obtain ⟨n, α, hα, -⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  let e := Ideal.quotientKerAlgEquivOfSurjective hα
  have : Module.Flat A (MvPolynomial (Fin n) A ⧸ ker α) := .of_linearEquiv e.toLinearEquiv
  have : Algebra.FinitePresentation A (MvPolynomial (Fin n) A ⧸ ker α) := .equiv e.symm
  refine Algebra.Perfect.equiv ?_ e
  exact Algebra.perfect_iff_pseudoCoherent_and_exists_flat_roof.mpr
    ⟨.of_flat_of_finitePresentation _ _, 0, 0, _,
      HomologicalComplex.flat_single_obj_X _ (ComplexShape.up ℤ) 0, inferInstance, inferInstance,
      .of_iso (Iso.refl _)⟩

end RingHom
