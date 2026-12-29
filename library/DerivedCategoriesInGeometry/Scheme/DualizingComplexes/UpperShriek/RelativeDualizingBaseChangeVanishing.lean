/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/RelativeDualizingBaseChangeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBoundUpper
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MvPolynomialFiber
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Preliminaries.CommutativeAlgebra.Sequence.RegularLocus
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import Preliminaries.MoreOnAlgebra.PerfectPresentation

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Preliminaries.CommutativeAlgebra.RelativeDimension.BaseChange
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cohomology of the derived base change of a relative dualizing complex

Let `R → A` be a flat finite type homomorphism of Noetherian rings all of whose fibres have
dimension at most `d`, and let `R → R'` be a homomorphism to a Noetherian ring.  This file proves
that `ω^•_{A/R} ⊗_R^L R'`, the derived base change of the relative dualizing complex read as a
complex of `R`-modules, has no cohomology in degrees below `-d`.  This is the step of the proof of
the Tor-amplitude clause of [Stacks, Tag 0E9Q] that the source performs through the base change
[Stacks, Tag 0BZV].

## Main results

* `DCAG.RelativelyPerfect.linearMap_isBaseChange_of_finite_projective` — linear maps out
  of a finite projective module base-change to linear maps out of the scalar extension.
* `DCAG.RelativelyPerfect.homComplexBaseChangeIsoOfProjective` — the base change of the
  Hom complex out of a complex of finite projectives into a bounded complex is the Hom complex
  between the base changes.
* `Dualizing.exists_projectiveResolution_relativeDualizingComplex_iso` — `ω^•_{A/R}` read over
  the polynomial algebra `P` of a presentation is `Hom^•_P(F, P)[n]` for a finite projective
  resolution `F` of `A`.
* `Dualizing.nonempty_extendScalars_resolution_iso` — `F ⊗_P P'` resolves `A' = R' ⊗_R A`.

## Implementation notes

The source identifies `ω^•_{A/R} ⊗_A^L A'` with `ω^•_{A'/R'}` by [Stacks, Tag 0BZV] and reads off
the cohomology of the latter.  Only cohomology modules are needed here, and they are computed on
complexes, so no identification of `A'`-linear structures enters.  Write `P = R[x_1, …, x_n] → A`
for the presentation and `P' = R'[x_1, …, x_n]`.  Flatness of `A` over `R` makes `A` perfect over
`P` with a finite projective resolution `F` in degrees `[-n, 0]` ([Stacks, Tag 068X]), and
`ω^•_{A/R}` read over `P` is `Hom^•_P(F, P)[n]`.  By [Stacks, Tag 0661] along the flat `R → P`,
`ω^•_{A/R} ⊗_R^L R'` is `ω^•_{A/R} ⊗_P^L P'` restricted to `R'`; on the bounded complex of
projectives `Hom^•_P(F, P)` derived base change is termwise, and termwise it is
`Hom^•_{P'}(F ⊗_P P', P')` because the terms of `F` are finite projective.  Since `A` and `P` are
flat over `R`, `F ⊗_P P'` resolves `A'`, so the cohomology in degree `n + i` is
`Ext^{n+i}_{P'}(A', P')` ([Stacks, Tag 0A66]), which is the cohomology of `ω^•_{A'/R'}` in degree
`i` ([Stacks, Tag 0A71]); it vanishes for `i < -d` by [Stacks, Tag 0E9P] for `R' → A'`, whose
fibres have dimension at most `d`.

## References

* [Stacks Project, Tag 0E9Q](https://stacks.math.columbia.edu/tag/0E9Q)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0A66](https://stacks.math.columbia.edu/tag/0A66)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace DCAG.RelativelyPerfect

open scoped TensorProduct

/-- The canonical map `B ⊗_A Hom_A(X, N) → Hom_B(B ⊗_A X, B ⊗_A N)` is natural in `X`. -/
private lemma liftBaseChange_baseChangeHom_lcomp
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Type*} (N : Type*) [AddCommGroup X] [AddCommGroup Y] [AddCommGroup N]
    [Module A X] [Module A Y] [Module A N] (h : X →ₗ[A] Y)
    (t : B ⊗[A] (Y →ₗ[A] N)) :
    LinearMap.liftBaseChange B (LinearMap.baseChangeHom A B X N)
        (LinearMap.baseChange B (LinearMap.lcomp A N h) t) =
      (LinearMap.liftBaseChange B (LinearMap.baseChangeHom A B Y N) t).comp
        (LinearMap.baseChange B h) := by
  induction t using TensorProduct.inductionOn with
  | add t s ht hs => simp only [map_add, ht, hs, LinearMap.add_comp]
  | tmul b φ =>
    simp only [LinearMap.baseChange_tmul, LinearMap.liftBaseChange_tmul,
      LinearMap.baseChangeHom_apply, LinearMap.smul_comp]
    change b • LinearMap.baseChange B (φ ∘ₗ h) = _
    rw [LinearMap.baseChange_comp]

/-- **Linear maps out of a finite projective module base-change to linear maps out of the scalar
extension.**  A finite projective module is a retract of a finite free one, for which this is
`Module.isBaseChange_map_of_finite_free`, and the canonical comparison is natural in the source. -/
lemma linearMap_isBaseChange_of_finite_projective
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    [Module.Finite A M] [Module.Projective A M] :
    IsBaseChange B (LinearMap.baseChangeHom A B M N) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  have hF := Module.isBaseChange_map_of_finite_free (R := A) N B (Fin n)
  let ΦM := LinearMap.liftBaseChange B (LinearMap.baseChangeHom A B M N)
  let ΦF := LinearMap.liftBaseChange B (LinearMap.baseChangeHom A B (Fin n → A) N)
  have hΦF : ΦF = hF.equiv.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.curry_injective
    ext b φ
    simp [ΦF]
  have hΦFbij : Function.Bijective ΦF := by rw [hΦF]; exact hF.equiv.bijective
  let α := LinearMap.baseChange B (LinearMap.lcomp A N g)
  let β := LinearMap.baseChange B (LinearMap.lcomp A N f)
  have hαβ : ∀ t, α (β t) = t := by
    intro t
    change (α ∘ₗ β) t = t
    rw [← LinearMap.baseChange_comp]
    have : (LinearMap.lcomp A N g) ∘ₗ (LinearMap.lcomp A N f) = LinearMap.id := by
      ext φ x
      change φ (f (g x)) = φ x
      rw [← LinearMap.comp_apply f g, hfg, LinearMap.id_apply]
    rw [this, LinearMap.baseChange_id, LinearMap.id_apply]
  have hnatα : ∀ t, ΦM (α t) = (ΦF t).comp (LinearMap.baseChange B g) :=
    liftBaseChange_baseChangeHom_lcomp N g
  have hnatβ : ∀ t, ΦF (β t) = (ΦM t).comp (LinearMap.baseChange B f) :=
    liftBaseChange_baseChangeHom_lcomp N f
  have hfgB : (LinearMap.baseChange B f).comp (LinearMap.baseChange B g) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hfg, LinearMap.baseChange_id]
  have hbij : Function.Bijective ΦM := by
    refine ⟨fun t s hts => ?_, fun ψ => ?_⟩
    · have h1 : ΦF (β t) = ΦF (β s) := by rw [hnatβ, hnatβ, hts]
      rw [← hαβ t, ← hαβ s, hΦFbij.1 h1]
    · obtain ⟨y, hy⟩ := hΦFbij.2 (ψ.comp (LinearMap.baseChange B f))
      exact ⟨α y, by rw [hnatα, hy, LinearMap.comp_assoc, hfgB, LinearMap.comp_id]⟩
  refine IsBaseChange.of_equiv (LinearEquiv.ofBijective ΦM hbij) fun x => ?_
  change ΦM (1 ⊗ₜ x) = _
  simp [ΦM]

section

open scoped ModuleCat.Algebra

attribute [local instance] CochainComplex.HomComplex.Cochain.isScalarTower

/-- For a finite projective source and a bounded target, base change of cochains is bijective. -/
lemma homCochainBaseChange_bijective_of_projective
    {A : Type u} {B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{u} A) ℤ) (a b n : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Projective A (P.X i)] :
    Function.Bijective (homCochainBaseChange f P F n) := by
  let := f.toAlgebra
  let I := {t : CochainComplex.HomComplex.Triplet n // a ≤ t.q ∧ t.q ≤ b}
  have : Finite I := finite_homCochain_support n a b
  let Ext := (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)
  let P' := Ext.obj P
  let F' := Ext.obj F
  let eM := (homCochainRestrict P F n a b).trans
    (LinearEquiv.piCongrRight fun t : I ↦
      (ModuleCat.homLinearEquiv (S := A) (M := P.X t.val.p) (N := F.X t.val.q)))
  let eN := (homCochainRestrict P' F' n a b).trans
    (LinearEquiv.piCongrRight fun t : I ↦
      (ModuleCat.homLinearEquiv (S := B) (M := P'.X t.val.p) (N := F'.X t.val.q)))
  dsimp [P', F', Ext] at eN
  have : IsScalarTower A B ((t : I) →
      B ⊗[A] (P.X t.val.p) →ₗ[B] B ⊗[A] (F.X t.val.q)) :=
    ⟨fun r s z ↦ by funext t; apply LinearMap.ext; intro x; exact smul_assoc r s (z t x)⟩
  let g := LinearMap.pi fun t : I ↦
    (LinearMap.baseChangeHom A B (P.X t.val.p) (F.X t.val.q)).comp (LinearMap.proj t)
  have hg : IsBaseChange B g :=
    IsBaseChange.pi _ (fun t ↦ linearMap_isBaseChange_of_finite_projective _ _)
  let e := (eM.baseChange A B).trans (hg.equiv.trans eN.symm)
  have he : homCochainBaseChange f P F n = e.toLinearMap := by
    refine LinearMap.ext fun t => ?_
    change B ⊗[A] CochainComplex.HomComplex.Cochain P F n at t
    change (LinearMap.liftBaseChange B (homCochainExtendScalars f P F n)) t = e t
    apply eN.injective
    induction t using TensorProduct.inductionOn with
    | add t s ht hs => simp only [map_add, ht, hs]
    | tmul c z =>
      simp only [LinearMap.liftBaseChange_tmul, map_smul, e, LinearEquiv.trans_apply,
        LinearEquiv.baseChange_tmul]
      change c • eN ((homCochainExtendScalars f P F n) z) =
        eN (eN.symm (hg.equiv (c ⊗ₜ[A] eM z)))
      refine Eq.trans ?_ (eN.apply_symm_apply (hg.equiv (c ⊗ₜ[A] eM z))).symm
      rfl
  rw [he]
  exact e.bijective

/-- The base change of the Hom complex out of a finite projective complex into a bounded
complex is the Hom complex between the base changes. -/
noncomputable def homComplexBaseChangeIsoOfProjective
    {A : Type u} {B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (P F : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ)
    [F.IsStrictlyGE a] [F.IsStrictlyLE b]
    [∀ i, Module.Finite A (P.X i)] [∀ i, Module.Projective A (P.X i)] :
    ((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.HomComplexR A P F) ≅
      CochainComplex.HomComplexR B
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj P)
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (.up ℤ)).obj F) := by
  have : ∀ n, IsIso ((homComplexBaseChange f P F).f n) := fun n =>
    (ConcreteCategory.isIso_iff_bijective _).2
      (homCochainBaseChange_bijective_of_projective f P F a b n)
  have : IsIso (homComplexBaseChange f P F) := HomologicalComplex.Hom.isIso_of_components _
  exact asIso (homComplexBaseChange f P F)

end

end DCAG.RelativelyPerfect

namespace Dualizing

/-- The degree-`i` term of the Hom complex into the unit is the `P`-linear dual of the term in
degree `-i`. -/
def homComplexUnitTermLinearEquiv {P : Type u} [CommRing P]
    (E : CochainComplex (ModuleCat.{u} P) ℤ) (i : ℤ) :
    (CochainComplex.HomComplexR P E
        ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj (ModuleCat.of P P))).X i ≃ₗ[P]
      Module.Dual P (E.X (-i)) :=
  ((CochainComplex.HomComplex.Cochain.toSingleEquiv
      (K := E) (X := ModuleCat.of P P) (by omega : -i + i = 0)).toLinearEquiv
        (by
          intro c x
          ext y
          change c * _ = c * _
          rfl)).trans ModuleCat.homLinearEquiv

/-- `A` itself, read in `D(P)` along the presenting surjection, is isomorphic to `ULift A` read
there. -/
private noncomputable def singleRestrictScalarsULiftIso' {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] (p : PolynomialPresentation (algebraMap R A)) :
    (ModuleCat.restrictScalars.{u} p.toRingHom).mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
        ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))) :=
  ((ModuleCat.restrictScalars.{u} p.toRingHom).mapDerivedCategorySingleFunctor 0).app
      (ModuleCat.of A A) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).mapIso
      ((ModuleCat.restrictScalars.{u} p.toRingHom).mapIso
        (LinearEquiv.toModuleIso (ULift.moduleEquiv.{u, u, u} (R := A) (M := A)).symm))

/-- **A projective resolution of `A` over `P` and the dual it presents.**  For a flat finite type
homomorphism of Noetherian rings and a polynomial presentation `R → P → A` in `n` variables, `A`
read over `P` is represented by a complex `F` of finite projective `P`-modules in degrees
`[-n, 0]`, and `ω^•_{A/R}` read over `P` is the `n`-fold shift of the Hom complex
`Hom^•_P(F, P)`. -/
@[sga "6 VI 1.5.2" "special case"]
theorem exists_projectiveResolution_relativeDualizingComplex_iso
    {R A : Type u} [CommRing R] [IsNoetherianRing R] [CommRing A] [IsNoetherianRing A]
    [Algebra R A] [Module.Flat R A] (p : PolynomialPresentation (algebraMap R A)) :
    ∃ F : CochainComplex (ModuleCat.{u} p.Poly) ℤ,
      (∀ i, Module.Finite p.Poly (F.X i) ∧ Module.Projective p.Poly (F.X i)) ∧
      F.IsStrictlyGE (-(p.variableCount : ℤ)) ∧ F.IsStrictlyLE 0 ∧
      Nonempty (DerivedCategory.Q.obj F ≅
        (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
          ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A)))) ∧
      Nonempty ((ModuleCat.restrictScalars.{u} p.toRingHom).mapDerivedCategory.obj
          (p.upperShriekFunctor.{u, 0}.obj
            ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) ≅
        (DerivedCategory.Q.obj (CochainComplex.HomComplexR p.Poly F
          ((CochainComplex.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
            (ModuleCat.of p.Poly p.Poly))))⟦(p.variableCount : ℤ)⟧) := by
  let P := p.Poly
  let U := ModuleCat.restrictScalars.{u} p.toRingHom
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  let instM₀ : Module P (M₀ : Type u) := M₀.isModule
  have hM₀ : Module.Finite P (M₀ : Type u) := finite_restrictScalars_ulift p
  have hpc : DCAG.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} P) 0).obj M₀) :=
    isPseudoCoherent_single_of_finite M₀
  have hamp := (isPerfect_and_hasFlatRepresentative_single_restrictScalars_ulift_of_flat p).2
  obtain ⟨F, hfp, hGE, hLE, ⟨e⟩⟩ :=
    (DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension.{u, u}
      ((DerivedCategory.singleFunctor (ModuleCat.{u} P) 0).obj M₀)).2 _ _ hpc hamp
  let J := (CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj (ModuleCat.of P P)
  let Punit := (DerivedCategory.singleFunctor (ModuleCat.{u} P) 0).obj (ModuleCat.of P P)
  let (i : ℤ) := (hfp i).1
  let (i : ℤ) := (hfp i).2
  have : F.IsStrictlyLE 0 := hLE
  let n : ℤ := p.variableCount
  let e' : U.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) ≅
      DerivedCategory.Q.obj F := singleRestrictScalarsULiftIso' p ≪≫ e
  let eHom : (DCAG.DerivedHom.DerivedInternalHom.Model.hom P).obj
      (Opposite.op (U.mapDerivedCategory.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))), Punit) ≅
      DerivedCategory.Q.obj (CochainComplex.HomComplexR P F J) :=
    (DCAG.DerivedHom.derivedHomAdjunction (R := P)).hom.mapIso
        (e'.symm.op.prod (Iso.refl _)) ≪≫
      DCAG.DerivedHom.projectiveHomComparison.iso F J 0
  refine ⟨F, hfp, hGE, hLE, ⟨e.symm⟩, ⟨?_⟩⟩
  exact U.mapDerivedCategory.mapIso ((shiftFunctor (DerivedCategory (ModuleCat.{u} A)) n).mapIso
        ((derivedHom.{u, 0, u} p.toRingHom).mapIso p.derivedExtensionUnitIso)) ≪≫
      (U.mapDerivedCategory.commShiftIso n).app ((derivedHom.{u, 0, u} p.toRingHom).obj Punit) ≪≫
      (shiftFunctor (DerivedCategory (ModuleCat.{u} P)) n).mapIso
        ((nonempty_modelHomIsoRestrictScalarsDerivedHom p.toRingHom Punit).some.symm ≪≫ eHom)

/-- **`P' ⊗_P A = A'` as `P'`-modules.**  Extending scalars along `P → P'` the target `A` of a
presentation, read over `P`, gives the base-changed algebra `A' = R' ⊗_R A` read over `P'` through
the base-changed presentation. -/
noncomputable def extendScalarsTargetIso {R A R' : Type u} [CommRing R] [CommRing A]
    [CommRing R'] [Algebra R A] [Algebra R R'] (p : PolynomialPresentation (algebraMap R A)) :
    letI : Algebra p.Poly (p.baseChange (R' := R')).Poly := MvPolynomial.algebraMvPolynomial
    (ModuleCat.extendScalars.{u, u, u} (algebraMap p.Poly (p.baseChange (R' := R')).Poly)).obj
        ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))) ≅
      (ModuleCat.restrictScalars (p.baseChange (R' := R')).toRingHom).obj
        (ModuleCat.of (TensorProduct R R' A) (ULift.{u} (TensorProduct R R' A))) := by
  let P := MvPolynomial (Fin p.variableCount) R
  let p' := p.baseChange (R' := R')
  let P' := MvPolynomial (Fin p.variableCount) R'
  let : Algebra P A := p.toRingHom.toAlgebra
  let : Algebra P P' := MvPolynomial.algebraMvPolynomial
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq' p.commutes.symm
  have : IsScalarTower R P P' := inferInstance
  have : IsScalarTower R R' P' := inferInstance
  have : Algebra.IsPushout R R' P P' := inferInstance
  have hmap : algebraMap P P' = MvPolynomial.map (algebraMap R R') :=
    MvPolynomial.algebraMap_def
  have hp' := baseChange_toRingHom_eq p rfl hmap
  let c := Algebra.IsPushout.cancelBaseChangeAlg R R' P P' A
  have hc : ∀ x : P', c (x ⊗ₜ[P] (1 : A)) = p'.toRingHom x := by
    intro x
    rw [hp']
    let : Algebra P' (TensorProduct P A P') := Algebra.TensorProduct.rightAlgebra
    change _ = c ((Algebra.TensorProduct.commRight P P' A).symm ((1 : A) ⊗ₜ[P] x))
    rw [Algebra.TensorProduct.commRight_symm_tmul]
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  let e₀ : (M₀ : Type u) ≃ₗ[P] A :=
    { toFun := fun x => x.down
      invFun := fun a => ULift.up a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₁ := LinearEquiv.baseChange P P' (M₀ : Type u) A e₀
  let X := (ModuleCat.restrictScalars p'.toRingHom).obj
      (ModuleCat.of (TensorProduct R R' A) (ULift.{u} (TensorProduct R R' A)))
  letI : Module P' (X : Type u) := X.isModule
  let e₂ : TensorProduct P P' A ≃ₗ[P'] (X : Type u) :=
    { toFun := fun t => ULift.up (c t)
      invFun := fun y => c.symm y.down
      map_add' := fun t s => by
        change ULift.up (c (t + s)) = ULift.up (c t + c s)
        rw [map_add]
      map_smul' := fun x t => by
        change ULift.up (c (x • t)) = ULift.up (p'.toRingHom x * c t)
        rw [Algebra.smul_def, map_mul, Algebra.TensorProduct.algebraMap_apply, hc]
        rfl
      left_inv := fun t => by simp
      right_inv := fun y => by
        change ULift.up (c (c.symm y.down)) = y
        rw [AlgEquiv.apply_symm_apply]
        rfl }
  let iso : ModuleCat.of P' (TensorProduct P P' (M₀ : Type u)) ≅ ModuleCat.of P' (X : Type u) :=
    (e₁.trans e₂).toModuleIso
  exact iso

/-- Extending scalars termwise commutes with placing a module in degree `0` in the derived
category. -/
private noncomputable def extendScalarsSingleIso {P P' : Type u} [CommRing P] [CommRing P']
    (f : P →+* P') (M : ModuleCat.{u} P) :
    DerivedCategory.Q.obj (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M)) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} P') 0).obj
        ((ModuleCat.extendScalars.{u, u, u} f).obj M) :=
  DerivedCategory.Q.mapIso
      ((HomologicalComplex.singleMapHomologicalComplex (ModuleCat.extendScalars.{u, u, u} f)
        (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

/-- A polynomial algebra over `R` is flat, so Tor independent over `R` from every `R`-algebra. -/
private theorem torIndependent_mvPolynomial_left {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] (n : ℕ) :
    RingTheory.TorIndependence.TorIndependent R (MvPolynomial (Fin n) R) R' := by
  rw [RingTheory.TorIndependence.torIndependent_iff_isZero_tor]
  intro j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact isZero_Tor_succ_of_flat (ModuleCat.of R (MvPolynomial (Fin n) R)) (ModuleCat.of R R') k

/-- **The base change of a resolution of `A` resolves `A'`.**  Let `F` be a bounded above complex
of projective `P`-modules representing `A` over `P`.  Extending scalars along `P → P'` in each
degree gives a complex representing `A' = R' ⊗_R A` over `P'`: `A` is flat over `R` and `P` is flat
over `R`, so `A ⊗_P^L P' = A ⊗_R^L R' = A'` by the Tor independence of [Stacks, Tag 0661]. -/
theorem nonempty_extendScalars_resolution_iso
    {R A R' : Type u} [CommRing R] [CommRing A] [CommRing R'] [Algebra R A] [Algebra R R']
    [Module.Flat R A] (p : PolynomialPresentation (algebraMap R A))
    (F : CochainComplex (ModuleCat.{u} p.Poly) ℤ) (b : ℤ) [F.IsStrictlyLE b]
    [∀ i, Projective (F.X i)]
    (eF : DerivedCategory.Q.obj F ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} p.Poly) 0).obj
      ((ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A)))) :
    letI : Algebra p.Poly (p.baseChange (R' := R')).Poly := MvPolynomial.algebraMvPolynomial
    Nonempty (DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u}
          (algebraMap p.Poly (p.baseChange (R' := R')).Poly)).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj F) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (p.baseChange (R' := R')).Poly) 0).obj
        ((ModuleCat.restrictScalars (p.baseChange (R' := R')).toRingHom).obj
          (ModuleCat.of (TensorProduct R R' A) (ULift.{u} (TensorProduct R R' A))))) := by
  let P := MvPolynomial (Fin p.variableCount) R
  let P' := MvPolynomial (Fin p.variableCount) R'
  let : Algebra P P' := MvPolynomial.algebraMvPolynomial
  have : IsScalarTower R P P' := inferInstance
  have : IsScalarTower R R' P' := inferInstance
  have : Algebra.IsPushout R P R' P' :=
    (inferInstance : Algebra.IsPushout R R' P P').symm
  have hTor := torIndependent_mvPolynomial_left (R := R) (R' := R') p.variableCount
  let f := algebraMap P P'
  let DP := CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} f
  let M₀ := (ModuleCat.restrictScalars p.toRingHom).obj (ModuleCat.of A (ULift.{u} A))
  have hr (r : R) : p.toRingHom (algebraMap R P r) = algebraMap R A r :=
    congrArg (fun g : R →+* A => g r) p.commutes
  have hM : Module.Flat R ((ModuleCat.restrictScalars (algebraMap R P)).obj M₀) := by
    let eR : ((ModuleCat.restrictScalars (algebraMap R P)).obj M₀ : Type u) ≃ₗ[R] A :=
      { toFun := fun x => x.down
        invFun := fun a => ULift.up a
        map_add' := fun _ _ => rfl
        map_smul' := by
          intro r x
          change p.toRingHom (algebraMap R P r) * x.down = r • x.down
          rw [hr, Algebra.smul_def]
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Module.Flat.of_linearEquiv eR
  have h1 : IsIso (DP.comparison.app F) := DP.comparison_isIso_of_projective F b
  have h2 : IsIso (DP.comparison.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M₀)) :=
    RingTheory.TorIndependence.isIso_comparison_single_of_flat (T := P') hTor M₀ hM
  let e₁ : DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj F) ≅
      DP.functor.obj (DerivedCategory.Q.obj F) := (asIso (DP.comparison.app F)).symm
  let e₂ : DP.functor.obj (DerivedCategory.Q.obj
        ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M₀)) ≅
      DerivedCategory.Q.obj
        (((ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M₀)) :=
    @asIso _ _ _ _ (DP.comparison.app ((CochainComplex.singleFunctor (ModuleCat.{u} P) 0).obj M₀))
      h2
  exact ⟨e₁ ≪≫ DP.functor.mapIso (eF ≪≫ (DerivedCategory.singleFunctorIsoCompQ _ 0).app M₀) ≪≫
    e₂ ≪≫ extendScalarsSingleIso f M₀ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (extendScalarsTargetIso p)⟩

end Dualizing

end
