/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/CompleteDevissageChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissage

/-!
# Constructing a complete dévissage stage by stage

## Main definitions

* `Module.DevissageStageData R r`: one stage `(A, B, M, α)` of a complete dévissage over `r`, with
  the conditions of Stacks 05HX on a single stage.
* `Module.DevissageStageData.coker`: the cokernel of `α`, the module of the next stage.
* `Module.DevissageStageData.Pointed`: primes of a stage with the conditions of Stacks 05HZ on a
  single stage.
* `Module.CompleteDevissage.stages`: the stages of a dévissage.
* `Module.CompleteDevissage.ofStage`, `Module.NonemptyCompleteDevissageAt.ofStage`: the dévissage
  with one stage.
* `Module.CompleteDevissage.consStageData`, `Module.NonemptyCompleteDevissageAt.cons`: a stage
  followed by a dévissage of its cokernel.

## Implementation notes

* The stages are prepended with `Fin.cons` as one family, and each field is a projection of it.
  Prepending field by field is slow, since the fields have large dependent types.
* The second dévissage is one of a module isomorphic to the cokernel.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry

universe u v w

namespace Module

/-- A stage `(A, B, M, α)` of a complete dévissage over a prime `r` of `R`: `R`-algebras `A` and
`B`, a finite `A`-module `M`, a finite map `B → A` with `B` smooth over `R` with geometrically
irreducible fibres, and a map `α : B^(⊕ multiplicity) → M` that is an isomorphism over the residue
field of the prime `rB`. -/
structure DevissageStageData (R : Type u) [CommRing R] (r : Ideal R) [r.IsPrime] where
  /-- The upper `R`-algebra of the stage. -/
  A : Type u
  /-- The lower `R`-algebra of the stage. -/
  B : Type u
  /-- The ring structure of `A`. -/
  [commRingA : CommRing A]
  /-- The ring structure of `B`. -/
  [commRingB : CommRing B]
  /-- The `R`-algebra structure of `A`. -/
  [algebraRA : Algebra R A]
  /-- The `R`-algebra structure of `B`. -/
  [algebraRB : Algebra R B]
  /-- The module of the stage. -/
  M : Type w
  /-- The addition of `M`. -/
  [addCommGroupM : AddCommGroup M]
  /-- The action of `A` on `M`. -/
  [moduleAM : Module A M]
  /-- The map from the lower to the upper algebra. -/
  toLeft : B →ₐ[R] A
  /-- The rank of the finite free module of the stage. -/
  multiplicity : ℕ
  /-- The map from the finite free `B`-module into `M`. -/
  alpha : letI : Module B M := Module.compHom M toLeft.toRingHom
    (Fin multiplicity →₀ B) →ₗ[B] M
  /-- The module of the stage is finite over the upper algebra. -/
  finiteM : Module.Finite A M
  /-- The map from the lower to the upper algebra is finite. -/
  finite_toLeft : toLeft.toRingHom.Finite
  /-- The lower algebra is smooth over `R`. -/
  smooth : Algebra.Smooth R B
  /-- The morphism `Spec B → Spec R` has geometrically irreducible fibres. -/
  geometricallyIrreducibleFibers :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R B)))
  /-- The extended ideal `rB` is prime. -/
  map_isPrime : (Ideal.map (algebraMap R B) r).IsPrime
  /-- After passing to the residue field of `rB`, the map of the stage is an isomorphism. -/
  fiber_bijective : let p := Ideal.map (algebraMap R B) r
    letI : p.IsPrime := map_isPrime
    letI : Module B M := Module.compHom M toLeft.toRingHom
    Function.Bijective (alpha.baseChange p.ResidueField)

namespace DevissageStageData

variable {R : Type u} [CommRing R] {r : Ideal R} [r.IsPrime] (st : DevissageStageData.{u, w} R r)

/-- The ring structure of the upper algebra of a stage. -/
instance : CommRing st.A := st.commRingA

/-- The ring structure of the lower algebra of a stage. -/
instance : CommRing st.B := st.commRingB

/-- The `R`-algebra structure of the upper algebra of a stage. -/
instance : Algebra R st.A := st.algebraRA

/-- The `R`-algebra structure of the lower algebra of a stage. -/
instance : Algebra R st.B := st.algebraRB

/-- The additive group structure of the module of a stage. -/
instance : AddCommGroup st.M := st.addCommGroupM

/-- The module of a stage is a module over the upper algebra. -/
instance : Module st.A st.M := st.moduleAM

/-- The module of a stage is finite over the upper algebra. -/
instance : Module.Finite st.A st.M := st.finiteM

/-- The lower algebra of a stage is smooth over `R`. -/
instance : Algebra.Smooth R st.B := st.smooth

/-- The morphism `Spec B → Spec R` of a stage has geometrically irreducible fibres. -/
instance :
    GeometricallyIrreducible (Spec.map (CommRingCat.ofHom (algebraMap R st.B))) :=
  st.geometricallyIrreducibleFibers

/-- The extension `rB` of the prime `r` to the lower algebra of a stage is prime. -/
instance : (Ideal.map (algebraMap R st.B) r).IsPrime := st.map_isPrime

/-- The module of a stage, as a module over the lower algebra via the map of algebras. -/
instance moduleBM : Module st.B st.M := Module.compHom st.M st.toLeft.toRingHom

/-- The module of a stage is finite over the lower algebra, because it is finite over the upper
one and the upper algebra is finite over the lower one. -/
instance : Module.Finite st.B st.M := by
  let _ : Algebra st.B st.A := st.toLeft.toRingHom.toAlgebra
  have : Module.Finite st.B st.A := st.finite_toLeft
  have : IsScalarTower st.B st.A st.M := ⟨fun x y z ↦ by
    change (st.toLeft x * y) • z = st.toLeft x • y • z
    rw [mul_smul]⟩
  exact Module.Finite.trans st.A st.M

/-- The cokernel of the map of a stage, as a module over the lower algebra. It is the module
dévissed by the next stage. -/
abbrev coker : Type w := st.M ⧸ LinearMap.range st.alpha

/-- Primes for a stage of a complete dévissage at a prime: a prime of `B` over `r` with purely
transcendental residue field extension and the unique prime of `A` above it, such that the relative
dimension of `B` is the local dimension of the support of the fibre module. -/
structure Pointed where
  /-- The chosen prime of the lower algebra. -/
  lowerPrime : Ideal st.B
  /-- The chosen lower ideal is prime. -/
  lowerPrime_isPrime : lowerPrime.IsPrime
  /-- The chosen lower prime lies over `r`. -/
  lowerPrime_liesOver : lowerPrime.LiesOver r
  /-- The residue field at the chosen lower prime is purely transcendental over the residue
  field of `r`. -/
  residueField_purelyTranscendental :
    letI : lowerPrime.IsPrime := lowerPrime_isPrime
    letI : Algebra r.ResidueField lowerPrime.ResidueField :=
      (Ideal.ResidueField.mapₐ r lowerPrime (Algebra.ofId R st.B)
        lowerPrime_liesOver.over).toRingHom.toAlgebra
    PurelyTranscendental r.ResidueField lowerPrime.ResidueField
  /-- The chosen prime of the upper algebra. -/
  upperPrime : Ideal st.A
  /-- The chosen upper ideal is prime. -/
  upperPrime_isPrime : upperPrime.IsPrime
  /-- The chosen upper prime lies over the chosen lower prime. -/
  upperPrime_under : upperPrime.comap st.toLeft.toRingHom = lowerPrime
  /-- The chosen upper prime is the unique prime above the chosen lower prime. -/
  upperPrime_unique : ∀ p : Ideal st.A, p.IsPrime →
    p.comap st.toLeft.toRingHom = lowerPrime → p = upperPrime
  /-- The point of the fibre ring corresponding to the chosen lower prime belongs to the
  support of the fibre module. -/
  lowerPrime_mem_fiberSupport :
    letI : Module st.B st.M := Module.compHom st.M st.toLeft.toRingHom
    letI : Algebra st.B (r.Fiber st.B) := Algebra.TensorProduct.rightAlgebra
    (PrimeSpectrum.primesOverOrderIsoFiber R st.B r
        ⟨lowerPrime, lowerPrime_isPrime, lowerPrime_liesOver⟩) ∈
      Module.support (r.Fiber st.B) (TensorProduct st.B (r.Fiber st.B) st.M)
  /-- The relative dimension of the lower algebra is the local dimension of the support of the
  fibre module at the chosen lower prime. -/
  relativeDimension_eq_support :
    letI : lowerPrime.IsPrime := lowerPrime_isPrime
    letI : Module st.B st.M := Module.compHom st.M st.toLeft.toRingHom
    letI : Algebra st.B (r.Fiber st.B) := Algebra.TensorProduct.rightAlgebra
    Algebra.relativeDimension R st.B =
      topologicalKrullDimAt
        (↥(Module.support (r.Fiber st.B) (TensorProduct st.B (r.Fiber st.B) st.M)))
        ⟨PrimeSpectrum.primesOverOrderIsoFiber R st.B r
            ⟨lowerPrime, lowerPrime_isPrime, lowerPrime_liesOver⟩,
          lowerPrime_mem_fiberSupport⟩

/-- Prepending a stage to a family of stages. -/
def consStages {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r) :
    Fin (n + 1 + 1) → DevissageStageData.{u, w} R r :=
  Fin.cons st T

/-- The first stage of a family with a stage prepended is that stage. -/
@[simp]
lemma consStages_zero {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r) :
    st.consStages T 0 = st := rfl

/-- The later stages of a family with a stage prepended are the stages of the family. -/
@[simp]
lemma consStages_succ {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r)
    (i : Fin (n + 1)) : st.consStages T i.succ = T i := rfl

/-- Prepending the pointed data of a stage to a family of pointed data. -/
def consPointed {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r) (P : st.Pointed)
    (PT : ∀ i, (T i).Pointed) : ∀ i, (st.consStages T i).Pointed :=
  Fin.cons P PT

/-- The first pointed datum of a family with a pointed datum prepended is that datum. -/
@[simp]
lemma consPointed_zero {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r)
    (P : st.Pointed) (PT : ∀ i, (T i).Pointed) : st.consPointed T P PT 0 = P := rfl

/-- The later pointed data of a family with a pointed datum prepended are those of the family. -/
@[simp]
lemma consPointed_succ {n : ℕ} (T : Fin (n + 1) → DevissageStageData.{u, w} R r)
    (P : st.Pointed) (PT : ∀ i, (T i).Pointed) (i : Fin (n + 1)) :
    st.consPointed T P PT i.succ = PT i := rfl

end DevissageStageData

namespace CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime]

/-- The stages of a complete dévissage, one at a time. -/
def stages (D : CompleteDevissage R S N r) (i : Fin (D.stepCount + 1)) :
    DevissageStageData.{u, w} R r where
  A := D.A i
  B := D.B i
  commRingA := D.commRingA i
  commRingB := D.commRingB i
  algebraRA := D.algebraRA i
  algebraRB := D.algebraRB i
  M := D.M i
  addCommGroupM := D.addCommGroupM i
  moduleAM := D.moduleAM i
  toLeft := D.toLeft i
  multiplicity := D.multiplicity i
  alpha := D.alpha i
  finiteM := D.finiteM i
  finite_toLeft := D.left_finite i
  smooth := D.smooth i
  geometricallyIrreducibleFibers := D.geometricallyIrreducibleFibers i
  map_isPrime := D.map_isPrime i
  fiber_bijective := D.fiber_bijective i

/-- A stage with `α` surjective, a surjection `S → A` of finite presentation and an isomorphism
`N ≅ M` give a complete dévissage of `N`. -/
def ofStage (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    (hfinal : Function.Surjective st.alpha) : CompleteDevissage R S N r where
  stepCount := 0
  A := fun _ ↦ st.A
  B := fun _ ↦ st.B
  M := fun _ ↦ st.M
  toA₀ := toA
  toLeft := fun _ ↦ st.toLeft
  toRight := fun i ↦ i.elim0
  multiplicity := fun _ ↦ st.multiplicity
  alpha := fun _ ↦ st.alpha
  finiteM := fun _ ↦ st.finiteM
  initial_surjective := hsurj
  initial_finitePresentation := hfp
  transition_surjective := fun i ↦ i.elim0
  transition_finitePresentation := fun i ↦ i.elim0
  left_finite := fun _ ↦ st.finite_toLeft
  smooth := fun _ ↦ st.smooth
  geometricallyIrreducibleFibers := fun _ ↦ st.geometricallyIrreducibleFibers
  initialEquiv := equiv
  cokerEquiv := fun i ↦ i.elim0
  map_isPrime := fun _ ↦ st.map_isPrime
  fiber_bijective := fun _ ↦ st.fiber_bijective
  final_surjective := hfinal

/-- A stage, a surjection `S → A` of finite presentation, an isomorphism `N ≅ M` and a complete
dévissage of a module `N'` isomorphic to the cokernel of `α` give a complete dévissage of `N`. -/
def consStageData (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    {N' : Type w} [AddCommGroup N'] [Module st.B N'] [Module.Finite st.B N']
    (e : st.coker ≃ₗ[st.B] N') (D : CompleteDevissage R st.B N' r) :
    CompleteDevissage R S N r :=
  letI : Module st.B (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
  { stepCount := D.stepCount + 1
    A := fun i ↦ (st.consStages D.stages i).A
    B := fun i ↦ (st.consStages D.stages i).B
    M := fun i ↦ (st.consStages D.stages i).M
    commRingA := fun i ↦ (st.consStages D.stages i).commRingA
    commRingB := fun i ↦ (st.consStages D.stages i).commRingB
    algebraRA := fun i ↦ (st.consStages D.stages i).algebraRA
    algebraRB := fun i ↦ (st.consStages D.stages i).algebraRB
    addCommGroupM := fun i ↦ (st.consStages D.stages i).addCommGroupM
    moduleAM := fun i ↦ (st.consStages D.stages i).moduleAM
    toA₀ := toA
    toLeft := fun i ↦ (st.consStages D.stages i).toLeft
    toRight := Fin.cons D.toA₀ D.toRight
    multiplicity := fun i ↦ (st.consStages D.stages i).multiplicity
    alpha := fun i ↦ (st.consStages D.stages i).alpha
    finiteM := fun i ↦ (st.consStages D.stages i).finiteM
    initial_surjective := hsurj
    initial_finitePresentation := hfp
    transition_surjective := Fin.cons D.initial_surjective D.transition_surjective
    transition_finitePresentation :=
      Fin.cons D.initial_finitePresentation D.transition_finitePresentation
    left_finite := fun i ↦ (st.consStages D.stages i).finite_toLeft
    smooth := fun i ↦ (st.consStages D.stages i).smooth
    geometricallyIrreducibleFibers i := (st.consStages D.stages i).geometricallyIrreducibleFibers
    initialEquiv := equiv
    cokerEquiv := Fin.cons (e.trans D.initialEquiv : st.coker ≃ₗ[st.B] D.M 0) D.cokerEquiv
    map_isPrime := fun i ↦ (st.consStages D.stages i).map_isPrime
    fiber_bijective := fun i ↦ (st.consStages D.stages i).fiber_bijective
    final_surjective := D.final_surjective }

/-- A one-stage dévissage has one stage. -/
@[simp]
lemma stepCount_ofStage (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    (hfinal : Function.Surjective st.alpha) :
    (ofStage (N := N) st toA hsurj hfp equiv hfinal).stepCount = 0 := rfl

/-- The only stage of a one-stage dévissage is the given one. -/
@[simp]
lemma stages_ofStage (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    (hfinal : Function.Surjective st.alpha) (i : Fin 1) :
    (ofStage (N := N) st toA hsurj hfp equiv hfinal).stages i = st := rfl

/-- Prepending a stage lengthens a dévissage by one stage. -/
@[simp]
lemma stepCount_consStageData (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    {N' : Type w} [AddCommGroup N'] [Module st.B N'] [Module.Finite st.B N']
    (e : st.coker ≃ₗ[st.B] N') (D : CompleteDevissage R st.B N' r) :
    (consStageData (N := N) st toA hsurj hfp equiv e D).stepCount = D.stepCount + 1 := rfl

/-- The first stage of a dévissage with a stage prepended is that stage. -/
@[simp]
lemma stages_consStageData_zero (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    {N' : Type w} [AddCommGroup N'] [Module st.B N'] [Module.Finite st.B N']
    (e : st.coker ≃ₗ[st.B] N') (D : CompleteDevissage R st.B N' r) :
    (consStageData (N := N) st toA hsurj hfp equiv e D).stages 0 = st := rfl

/-- The later stages of a dévissage with a stage prepended are the stages of the tail. -/
@[simp]
lemma stages_consStageData_succ (st : DevissageStageData.{u, w} R r) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    {N' : Type w} [AddCommGroup N'] [Module st.B N'] [Module.Finite st.B N']
    (e : st.coker ≃ₗ[st.B] N') (D : CompleteDevissage R st.B N' r)
    (i : Fin (D.stepCount + 1)) :
    (consStageData (N := N) st toA hsurj hfp equiv e D).stages i.succ = D.stages i := rfl

end CompleteDevissage

end Module
