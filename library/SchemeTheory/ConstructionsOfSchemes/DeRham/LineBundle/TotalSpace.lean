/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/TotalSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.Schemes.AffinePreimageGluing

/-!
# Commutative graded algebras as commutative rings of sections, and invertible modules

## Main definitions

* `DCAG.GradedAlgebra.commRingTotal`: the commutative ring of sections of the direct sum of the
  pieces of a commutative graded algebra.
* `DCAG.LineBundle.Situation`: a morphism of schemes with an invertible module on its source.

## Main results

* `DCAG.GradedAlgebra.mul_comm_total_of_addCommMonoid`: the direct sum is commutative if the
  products of homogeneous sections commute.
* `DCAG.LineBundle.Situation.isQuasicoherent_lineBundle`: an invertible module is quasi-coherent.

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe w v u

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddCommMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)

/-- Homogeneous sections of equal degrees that are heterogeneously equal have the same image in the
direct sum of the pieces. -/
private theorem incl_congr_heq {U : Cᵒᵖ} {i j : ι} (h : i = j) {x : (P i).obj U} {y : (P j).obj U}
    (hxy : HEq x y) : A.incl i x = A.incl j y := by
  subst h
  rw [eq_of_heq hxy]

/-- The direct sum of the pieces of a graded algebra is commutative if the products of homogeneous
sections commute. -/
theorem mul_comm_total_of_addCommMonoid
    (hcomm : ∀ (i j : ι) (U : Cᵒᵖ) (x : (P i).obj U) (y : (P j).obj U),
      HEq ((A.mul i j).app U x y) ((A.mul j i).app U y x))
    {U : Cᵒᵖ} (a b : A.Total U) : a * b = b * a := by
  induction a using A.incl_induction with
  | zero => simp
  | incl i x =>
    induction b using A.incl_induction with
    | zero => simp
    | incl j y =>
      rw [A.incl_mul_incl, A.incl_mul_incl]
      exact A.incl_congr_heq (add_comm i j) (hcomm i j U x y)
    | add b b' hb hb' => rw [mul_add, add_mul, hb, hb']
  | add a a' ha ha' => rw [add_mul, mul_add, ha, ha']

/-- The commutative ring of sections of the direct sum of the pieces of a graded algebra in which
the products of homogeneous sections commute. -/
@[instance_reducible]
def commRingTotal
    (hcomm : ∀ (i j : ι) (U : Cᵒᵖ) (x : (P i).obj U) (y : (P j).obj U),
      HEq ((A.mul i j).app U x y) ((A.mul j i).app U y x)) (U : Cᵒᵖ) :
    CommRing (A.Total U) :=
  { (inferInstance : Ring (A.Total U)) with
    mul_comm a b := A.mul_comm_total_of_addCommMonoid hcomm a b }

/-- Restriction of sections of the direct sum along a composite is the composite of the
restrictions. -/
theorem totalRestrict_comp {U V W : Cᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) (a : A.Total U) :
    A.totalRestrict (f ≫ g) a = A.totalRestrict g (A.totalRestrict f a) := by
  induction a using A.incl_induction with
  | zero => simp
  | incl i y =>
    rw [A.totalRestrict_incl, A.totalRestrict_incl, A.totalRestrict_incl, sectionRestrict_comp]
  | add a a' ha ha' => rw [map_add, map_add, map_add, ha, ha']

end DCAG.GradedAlgebra

namespace DCAG.LineBundle

/-- A morphism of schemes together with an invertible module on its source. -/
structure Situation where
  /-- The source of the morphism, on which the invertible module lives. -/
  X : Scheme.{u}
  /-- The base scheme. -/
  S : Scheme.{u}
  /-- The structure morphism to the base. -/
  f : X ⟶ S
  /-- The invertible module. -/
  L : X.Modules
  /-- The module is invertible. -/
  [invertible :
    DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

attribute [instance] Situation.invertible

variable (D : Situation.{u})

/-- The invertible module of a `Situation` is quasi-coherent. -/
instance isQuasicoherent_lineBundle : D.L.IsQuasicoherent :=
  DCAG.Divisors.isQuasicoherent_of_isInvertible D.L

end DCAG.LineBundle
