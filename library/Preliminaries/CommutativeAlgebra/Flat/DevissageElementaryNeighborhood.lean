/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/DevissageElementaryNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissage
public import Preliminaries.CommutativeAlgebra.IntegralClosure.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Finiteness properties of a complete dévissage

Let `N/S/R` have a complete dévissage.

## Main results

* `Module.CompleteDevissage.upperAlgebra_finitePresentation`,
  `Module.CompleteDevissage.initialUpperAlgebra_finitePresentation`: the algebras `A i` are of
  finite presentation over `R`, the first one if `S` is.
* `Module.CompleteDevissage.left_finitePresentation`: the maps `B i → A i` are of finite
  presentation if `S` is of finite presentation over `R`.

If `S` is of finite presentation over `R`, then `N` is of finite presentation if and only if the
modules of all stages are, over `A i` or over `B i`.

## References

* [Stacks Project, Tag 05HY](https://stacks.math.columbia.edu/tag/05HY)
-/

@[expose] public section

universe u v w

namespace Module.CompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N]
  {r : Ideal R} [r.IsPrime]

add_to_stacks 05HY "finite presentation of the initial map"
  Module.CompleteDevissage.initial_finitePresentation

add_to_stacks 05HY "finite presentation of the transition maps"
  Module.CompleteDevissage.transition_finitePresentation

add_to_stacks 05HY "finite presentation of the lower algebras"
  Algebra.Smooth.finitePresentation

/-- For a finite, finitely presented ring map `f : B →+* A`, a module over `A` is finitely presented
over `A` if and only if it is finitely presented over `B` via restriction of scalars along `f`. -/
private theorem finitePresentation_compHom_iff {B A : Type*} [CommRing B] [CommRing A]
    (f : B →+* A) (hfp : f.FinitePresentation) (hf : f.Finite) (M : Type*) [AddCommGroup M]
    [Module A M] :
    letI : Module B M := Module.compHom M f
    Module.FinitePresentation A M ↔ Module.FinitePresentation B M := by
  let : Algebra B A := f.toAlgebra
  let : Module B M := Module.compHom M f
  let : IsScalarTower B A M :=
    ⟨fun b a m ↦ by change (f b * a) • m = f b • (a • m); rw [mul_smul]⟩
  let : Algebra.FinitePresentation B A := RingHom.finitePresentation_algebraMap.mp hfp
  let : Module.Finite B A := RingHom.finite_algebraMap.mp hf
  exact (Module.FinitePresentation.restrictScalars_iff B A M).symm

/-- Except for the first one, every upper algebra in a complete dévissage is finitely
presented over the base. -/
@[stacks 05HY]
theorem upperAlgebra_finitePresentation (D : CompleteDevissage R S N r)
    (i : Fin D.stepCount) :
    Algebra.FinitePresentation R (D.A i.succ) := by
  let : Algebra (D.B i.castSucc) (D.A i.succ) := (D.toRight i).toRingHom.toAlgebra
  have hBA : Algebra.FinitePresentation (D.B i.castSucc) (D.A i.succ) :=
    RingHom.finitePresentation_algebraMap.mp (D.transition_finitePresentation i)
  exact Algebra.FinitePresentation.trans R (D.B i.castSucc) (D.A i.succ)

/-- If the original algebra is finitely presented over the base, so is the first upper
algebra in a complete dévissage. -/
@[stacks 05HY]
theorem initialUpperAlgebra_finitePresentation [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) :
    Algebra.FinitePresentation R (D.A 0) := by
  let : Algebra S (D.A 0) := D.toA₀.toRingHom.toAlgebra
  have hSA : Algebra.FinitePresentation S (D.A 0) :=
    RingHom.finitePresentation_algebraMap.mp D.initial_finitePresentation
  exact Algebra.FinitePresentation.trans R S (D.A 0)

/-- When the original algebra is finitely presented over the base, every same-stage map
`B i → A i` in a complete dévissage is finitely presented. -/
@[stacks 05HY]
theorem left_finitePresentation [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) (i : Fin (D.stepCount + 1)) :
    (D.toLeft i).toRingHom.FinitePresentation := by
  have hcomp : (D.toLeft i).toRingHom.comp (algebraMap R (D.B i)) =
      algebraMap R (D.A i) := by ext; simp
  have : Algebra.FinitePresentation R (D.A i) := by
    refine Fin.cases (initialUpperAlgebra_finitePresentation D) (fun j ↦ ?_) i
    exact upperAlgebra_finitePresentation D j
  refine RingHom.FinitePresentation.of_comp_finiteType (algebraMap R (D.B i)) ?_
    (RingHom.finiteType_algebraMap.mpr Algebra.FiniteType.of_finitePresentation)
  rw [hcomp, RingHom.finitePresentation_algebraMap]
  infer_instance

/-- Condition (1) of Tag 05HY is equivalent to condition (2): finite presentation of the
original module is equivalent to finite presentation of the first stage over its upper
algebra. -/
@[stacks 05HY "equivalence of conditions (1) and (2)"]
theorem finitePresentation_iff_initial_over_upper [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) :
    Module.FinitePresentation S N ↔ Module.FinitePresentation (D.A 0) (D.M 0) := by
  let : Module S (D.M 0) := Module.compHom (D.M 0) D.toA₀.toRingHom
  exact (LinearEquiv.finitePresentation_iff D.initialEquiv).trans
    (finitePresentation_compHom_iff D.toA₀.toRingHom D.initial_finitePresentation
      (RingHom.Finite.of_surjective _ D.initial_surjective) (D.M 0)).symm

/-- At every stage of a complete dévissage whose original algebra is finitely presented, finite
presentation of the module over the upper algebra is equivalent to finite presentation over the
lower algebra. -/
private theorem finitePresentation_iff_restrictLeft [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) (i : Fin (D.stepCount + 1)) :
    letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
    Module.FinitePresentation (D.A i) (D.M i) ↔ Module.FinitePresentation (D.B i) (D.M i) := by
  exact finitePresentation_compHom_iff (D.toLeft i).toRingHom (left_finitePresentation D i)
    (D.left_finite i) (D.M i)

/-- Conditions (2) and (3) of Tag 05HY are equivalent: at the first stage, finite
presentation over the upper algebra is equivalent to finite presentation after restriction
of scalars to the lower algebra. -/
@[stacks 05HY "equivalence of conditions (2) and (3)"]
theorem finitePresentation_iff_initial_over_lower [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) :
    letI : Module (D.B 0) (D.M 0) :=
      Module.compHom (D.M 0) (D.toLeft 0).toRingHom
    Module.FinitePresentation (D.A 0) (D.M 0) ↔
      Module.FinitePresentation (D.B 0) (D.M 0) := finitePresentation_iff_restrictLeft D 0

/-- Condition (3) of Tag 05HY is equivalent to condition (4): finite presentation at the
first lower algebra propagates precisely to finite presentation over both algebras at every
stage. -/
@[stacks 05HY "equivalence of conditions (3) and (4)"]
theorem finitePresentation_iff_all_stages [Algebra.FinitePresentation R S]
    (D : CompleteDevissage R S N r) :
    (letI : Module (D.B 0) (D.M 0) := Module.compHom (D.M 0) (D.toLeft 0).toRingHom
     Module.FinitePresentation (D.B 0) (D.M 0)) ↔
      ∀ i : Fin (D.stepCount + 1), Module.FinitePresentation (D.A i) (D.M i) ∧
        (letI : Module (D.B i) (D.M i) := Module.compHom (D.M i) (D.toLeft i).toRingHom
         Module.FinitePresentation (D.B i) (D.M i)) := by
  refine ⟨fun h i ↦ ?_, fun h ↦ (h 0).2⟩
  let : ∀ i, Module (D.B i) (D.M i) := fun i ↦ Module.compHom (D.M i) (D.toLeft i).toRingHom
  suffices hb : Module.FinitePresentation (D.B i) (D.M i) from
    ⟨(finitePresentation_iff_restrictLeft D i).mpr hb, hb⟩
  induction i using Fin.induction with
  | zero => exact h
  | succ i ih =>
    refine (finitePresentation_iff_restrictLeft D i.succ).mp ?_
    let : Module (D.B i.castSucc) (D.M i.succ) :=
      Module.compHom (D.M i.succ) (D.toRight i).toRingHom
    have hq : Module.FinitePresentation (D.B i.castSucc)
        (D.M i.castSucc ⧸ LinearMap.range (D.alpha i.castSucc)) :=
      Module.finitePresentation_of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
        (by rw [Submodule.ker_mkQ]; exact Submodule.fg_range (D.alpha i.castSucc))
    exact (finitePresentation_compHom_iff (D.toRight i).toRingHom
      (D.transition_finitePresentation i)
      (RingHom.Finite.of_surjective _ (D.transition_surjective i)) (D.M i.succ)).mpr
      ((LinearEquiv.finitePresentation_iff (D.cokerEquiv i)).mp hq)

end Module.CompleteDevissage
