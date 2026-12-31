/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/AlgebraTranslationAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissagePointedChain
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.FiberSupportDictionary
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue

/-!
# A complete dévissage at a point in terms of rings and modules

## Main definitions

* `AlgebraicGeometry.PointedDevissageChain.toPointedCompleteDevissage`: the complete dévissage of
  the module of global sections given by a chain of stages with distinguished points

## Main results

* `AlgebraicGeometry.PointedDevissageStage.exists_toPointed`: the prime ideals of the distinguished
  points of a stage
* `Module.nonempty_completeDevissageAt_of_completeDevissageAt`: a complete dévissage of `F/X/S` at
  `x` gives one of the module of global sections at the prime ideal of `x`

## References

* [Stacks Project, Tag 05H5](https://stacks.math.columbia.edu/tag/05H5)
* [Stacks Project, Tag 05HI](https://stacks.math.columbia.edu/tag/05HI)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
* [Stacks Project, Tag 05I0](https://stacks.math.columbia.edu/tag/05I0)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace PointedDevissageStage

variable {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {s : S} {x : X}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
  {stage : DevissageStage f F s}

/-- The prime ideals of the distinguished points `y` and `z` of a stage are distinguished prime
ideals of the algebraic stage; that of `z` contracts to the prime ideal of `x`. -/
theorem exists_toPointed [IsAffine X] [IsAffine S]
    (P : PointedDevissageStage f F s x stage) (hfx : f x = s)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r)
    (q : Ideal Γ(X, ⊤)) (hqp : q.IsPrime) (hqx : (X.isoSpec.hom x).asIdeal = q) :
    ∃ Pt : (stage.oneStep.toDevissageStage r stage.rank stage.sectionsAlpha
        (stage.fiber_bijective_sectionsAlpha r hr)).Pointed,
      letI := stage.oneStep.affine_Y
      Pt.lowerPrime = (stage.oneStep.Y.isoSpec.hom P.y).asIdeal ∧
      Pt.upperPrime.comap stage.oneStep.i.appTop.hom = q := by
  obtain ⟨oneStep, rank, alpha, gp, gps, giso⟩ := stage
  obtain ⟨atPoint, hsame, y, hsameY⟩ := P
  subst hfx
  obtain rfl : atPoint.toOneStepDevissage = oneStep := eq_of_heq hsame
  obtain rfl : atPoint.y = y := eq_of_heq hsameY
  let _ := atPoint.toOneStepDevissage.affine_Y
  let _ := atPoint.toOneStepDevissage.affine_Z
  let _ := atPoint.toOneStepDevissage.algebraSmooth
  let _ := hqp
  let _ := (atPoint.toOneStepDevissage.Y.isoSpec.hom atPoint.y).isPrime
  let _ := (atPoint.toOneStepDevissage.Z.isoSpec.hom atPoint.z).isPrime
  have hover : (atPoint.toOneStepDevissage.Y.isoSpec.hom atPoint.y).asIdeal.LiesOver r :=
    ⟨(atPoint.comap_lowerPrime_appTop _ rfl r hr).symm⟩
  refine ⟨{ lowerPrime := (atPoint.toOneStepDevissage.Y.isoSpec.hom atPoint.y).asIdeal
            lowerPrime_isPrime := (atPoint.toOneStepDevissage.Y.isoSpec.hom atPoint.y).isPrime
            lowerPrime_liesOver := hover
            residueField_purelyTranscendental :=
              atPoint.purelyTranscendental_residueField _ rfl r hr
                (atPoint.comap_lowerPrime_appTop _ rfl r hr).symm
            upperPrime := (atPoint.toOneStepDevissage.Z.isoSpec.hom atPoint.z).asIdeal
            upperPrime_isPrime := (atPoint.toOneStepDevissage.Z.isoSpec.hom atPoint.z).isPrime
            upperPrime_under := atPoint.comap_upperPrime_appTop _ _ rfl rfl
            upperPrime_unique := atPoint.upperPrime_unique _ _ rfl rfl
            lowerPrime_mem_fiberSupport :=
              atPoint.lowerPrime_mem_fiberSupport r hr _ rfl hover
            relativeDimension_eq_support :=
              atPoint.relativeDimension_eq_support r hr _ rfl hover
                (atPoint.lowerPrime_mem_fiberSupport r hr _ rfl hover) }, rfl, ?_⟩
  exact comap_asIdeal_isoSpec_hom atPoint.toOneStepDevissage.i atPoint.z x atPoint.i_z
    (atPoint.toOneStepDevissage.Z.isoSpec.hom atPoint.z).asIdeal rfl q hqx

/-- The complete dévissage of `Γ(F, ⊤)` with one stage given by a stage with cokernel zero and with
distinguished points. -/
def toPointedCompleteDevissageOfIsZero [IsAffine X] [IsAffine S]
    (P : PointedDevissageStage f F s x stage) (hzero : IsZero stage.coker) (hfx : f x = s)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r)
    (q : Ideal Γ(X, ⊤)) (hqp : q.IsPrime) (hqx : (X.isoSpec.hom x).asIdeal = q) :
    letI := f.appTop.hom.toAlgebra
    letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
    letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
      DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
    letI := hqp
    Module.PointedCompleteDevissage Γ(S, ⊤) Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) r q :=
  letI := f.appTop.hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
  letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  letI := hqp
  Module.PointedCompleteDevissage.ofStage
    (stage.oneStep.toDevissageStage r stage.rank stage.sectionsAlpha
      (stage.fiber_bijective_sectionsAlpha r hr))
    (P.exists_toPointed hfx r hr q hqp hqx).choose
    stage.oneStep.closedAlgHom stage.oneStep.surjective_i_appTop
    stage.oneStep.finitePresentation_i_appTop stage.oneStep.closedSectionsLinearEquiv
    (stage.surjective_sectionsAlpha_of_isZero hzero)
    (P.exists_toPointed hfx r hr q hqp hqx).choose_spec.2

end PointedDevissageStage

/-- The complete dévissage of `Γ(F, ⊤)` given by a stage, distinguished primes of its algebraic
stage and a complete dévissage of the global sections of its cokernel at the lower prime. -/
def DevissageStage.consPointedCompleteDevissage {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {s : S} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] [IsAffine X] [IsAffine S]
    (stage : DevissageStage f F s) (hqc : stage.coker.IsQuasicoherent)
    (hft : stage.coker.IsFiniteType)
    (r : Ideal Γ(S, ⊤)) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r)
    (q : Ideal Γ(X, ⊤)) (hqp : q.IsPrime)
    (P : (stage.oneStep.toDevissageStage r stage.rank stage.sectionsAlpha
      (stage.fiber_bijective_sectionsAlpha r hr)).Pointed)
    (hP : P.upperPrime.comap stage.oneStep.i.appTop.hom = q)
    (p : Ideal Γ(stage.oneStep.Y, ⊤)) (hpp : p.IsPrime) (hp : P.lowerPrime = p)
    (tail : letI := stage.oneStep.affine_Y
      letI : Algebra Γ(S, ⊤) Γ(stage.oneStep.Y, ⊤) := stage.oneStep.g.appTop.hom.toAlgebra
      letI : Algebra.FiniteType Γ(S, ⊤) Γ(stage.oneStep.Y, ⊤) :=
        HasRingHomProperty.appTop (P := @LocallyOfFiniteType) stage.oneStep.g
          (have := stage.oneStep.smooth; inferInstance)
      letI : Module.Finite Γ(stage.oneStep.Y, ⊤) Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens)) :=
        DCAG.AlgebraicGeometry.CoherentFinite.finite_sections stage.coker
          (isAffineOpen_top stage.oneStep.Y)
      Module.PointedCompleteDevissage Γ(S, ⊤) Γ(stage.oneStep.Y, ⊤)
        Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens)) r p) :
    letI := f.appTop.hom.toAlgebra
    letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
    letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
      DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
    letI := hqp
    Module.PointedCompleteDevissage Γ(S, ⊤) Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) r q :=
  letI := f.appTop.hom.toAlgebra
  letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f inferInstance
  letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  letI := hqp
  letI := stage.oneStep.affine_Y
  letI : Module.Finite Γ(stage.oneStep.Y, ⊤) Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections stage.coker
      (isAffineOpen_top stage.oneStep.Y)
  @Module.PointedCompleteDevissage.cons _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (stage.oneStep.toDevissageStage r stage.rank stage.sectionsAlpha
      (stage.fiber_bijective_sectionsAlpha r hr))
    P stage.oneStep.closedAlgHom stage.oneStep.surjective_i_appTop
    stage.oneStep.finitePresentation_i_appTop stage.oneStep.closedSectionsLinearEquiv
    Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens)) inferInstance
    (inferInstanceAs (Module Γ(stage.oneStep.Y, ⊤) Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens))))
    (inferInstanceAs
      (Module.Finite Γ(stage.oneStep.Y, ⊤) Γ(stage.coker, (⊤ : stage.oneStep.Y.Opens))))
    stage.cokerSectionsEquiv (hp ▸ tail) hP

/-- The complete dévissage of `Γ(F, ⊤)` over the prime ideal `r` of `s`, pointed at the prime ideal
`q` of `x`, given by a chain of stages with distinguished points ([Stacks, Tag 05HZ]). -/
def PointedDevissageChain.toPointedCompleteDevissage {S : Scheme.{u}} [IsAffine S] {s : S}
    (r : Ideal Γ(S, ⊤)) [r.IsPrime] (hr : (S.isoSpec.hom s).asIdeal = r) :
    {X : Scheme.{u}} → [IsAffine X] → {f : X ⟶ S} → {F : X.Modules} →
      {hl : LocallyOfFiniteType f} → {hq : F.IsQuasicoherent} → {ht : F.IsFiniteType} →
      {x : X} → (q : Ideal Γ(X, ⊤)) → (hqp : q.IsPrime) →
      ((X.isoSpec.hom x).asIdeal = q) → (f x = s) →
      {chain : DevissageChain s X f F hl hq ht} →
      PointedDevissageChain s X f F hl hq ht x chain →
      letI := f.appTop.hom.toAlgebra
      letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
        HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
      letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
        letI := hq
        letI := ht
        DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
      letI := hqp
      Module.PointedCompleteDevissage Γ(S, ⊤) Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) r q
  | _, _, _, _, _, _, _, _, q, hqp, hqx, hfx, _, .last _ _ hzero pointed =>
      pointed.toPointedCompleteDevissageOfIsZero hzero hfx r hr q hqp hqx
  | _, _, _, _, _, _, _, _, q, hqp, hqx, hfx, _, .more _ stage hqc hft _ _ pointed tail =>
      letI := stage.oneStep.affine_Y
      have hP := pointed.exists_toPointed hfx r hr q hqp hqx
      stage.consPointedCompleteDevissage hqc hft r hr q hqp hP.choose hP.choose_spec.2 _
        hP.choose.lowerPrime_isPrime rfl
        (tail.toPointedCompleteDevissage r hr hP.choose.lowerPrime hP.choose.lowerPrime_isPrime
          hP.choose_spec.1.symm (pointed.g_y hfx))

end AlgebraicGeometry

namespace Module

/-- A nonempty complete dévissage of `F/X/S` at `x` gives a nonempty one of `Γ(F, ⊤)` at the prime
ideal of `x`. -/
theorem nonempty_completeDevissageAt_of_nonemptyCompleteDevissageAt {X S : Scheme.{u}}
    [IsAffine X] [IsAffine S] {f : X ⟶ S} {F : X.Modules} {x : X}
    [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType]
    (q : Ideal Γ(X, ⊤)) (hqp : q.IsPrime) (hqx : (X.isoSpec.hom x).asIdeal = q)
    (D : AlgebraicGeometry.NonemptyCompleteDevissageAt f F x) :
    letI := f.appTop.hom.toAlgebra
    letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
    letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
      DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
    letI := hqp
    Nonempty (Module.NonemptyCompleteDevissageAt Γ(S, ⊤) Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) q) := by
  let _ := f.appTop.hom.toAlgebra
  let _ : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
  let _ : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  let _ := hqp
  let _ := (S.isoSpec.hom (f x)).isPrime
  exact ⟨(D.pointed.toPointedCompleteDevissage (S.isoSpec.hom (f x)).asIdeal rfl q hqp hqx
      rfl).toNonemptyCompleteDevissageAt
    (AlgebraicGeometry.comap_asIdeal_isoSpec_hom f x (f x) rfl q hqx
      (S.isoSpec.hom (f x)).asIdeal rfl)⟩

/-- Let `X` and `S` be affine. A complete dévissage of `F/X/S` at `x` gives a complete dévissage of
`Γ(F, ⊤)` at the prime ideal of `x` ([Stacks, Tag 05I0], (2)). -/
@[stacks 05I0 "(2): a geometric complete dévissage at a point gives an algebraic one"]
theorem nonempty_completeDevissageAt_of_completeDevissageAt {X S : Scheme.{u}}
    [IsAffine X] [IsAffine S] {f : X ⟶ S} {F : X.Modules} {x : X}
    [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent] [ht : F.IsFiniteType]
    (q : Ideal Γ(X, ⊤)) (hqp : q.IsPrime) (hqx : (X.isoSpec.hom x).asIdeal = q)
    (D : AlgebraicGeometry.CompleteDevissageAt f F x) :
    letI := f.appTop.hom.toAlgebra
    letI : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
    letI : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
      DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
    letI := hqp
    Nonempty (Module.CompleteDevissageAt Γ(S, ⊤) Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) q) := by
  let _ := f.appTop.hom.toAlgebra
  let _ : Algebra.FiniteType Γ(S, ⊤) Γ(X, ⊤) :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) f hl
  let _ : Module.Finite Γ(X, ⊤) Γ(F, (⊤ : X.Opens)) :=
    DCAG.AlgebraicGeometry.CoherentFinite.finite_sections F (isAffineOpen_top X)
  let _ := hqp
  cases D with
  | empty hF => exact ⟨.empty
    (DCAG.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero hF ⊤)⟩
  | nonempty data =>
      exact (nonempty_completeDevissageAt_of_nonemptyCompleteDevissageAt q hqp hqx data).elim
        fun E => ⟨.nonempty E⟩

end Module

end
