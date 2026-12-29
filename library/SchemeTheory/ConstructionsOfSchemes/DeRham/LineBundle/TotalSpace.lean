/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/LineBundle/TotalSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealization
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.Schemes.AffinePreimageGluing
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The algebra sheaf of a line bundle

Let `f : X ⟶ S` be a morphism of schemes and let `L` be an invertible `𝒪_X`-module. The total
space of the line bundle attached to `L` is the relative spectrum of the symmetric algebra
`Sym(L) = ⨁_{n ≥ 0} L^{⊗ n}`, so a sheaf of commutative `𝒪_X`-algebras has to be extracted from
the sheaf of *graded* algebras `Sym(L)`. This file carries out that passage.

The ungraded realization of a sheaf of graded algebras is a sheaf of possibly noncommutative
rings, `SheafOfModules.GradedAlgebra.ungradedSheaf`. When homogeneous multiplication commutes in
every pair of degrees — which is the case for a symmetric algebra — the direct sum of the
homogeneous components is a presheaf of *commutative* rings, and its sheafification in
`CommRingCat`, together with the structure map `r ↦ r • 1`, is an object of
`DCAG.RelativeSpec.AlgebraSheaf X`.

## Main definitions

* `DCAG.LineBundle.Situation`: a morphism of schemes together with an invertible module on its
  source.

## Main results

* `DCAG.GradedAlgebra.mul_comm_total_of_addCommMonoid`: the ungraded realization of a graded
  algebra is commutative as soon as homogeneous multiplication is, in every pair of degrees.
* `DCAG.LineBundle.Situation.isQuasicoherent_lineBundle`: an invertible module on a scheme is
  quasi-coherent.

## Implementation notes

Commutativity of the ungraded realization is proved on the direct sum, not on its sheafification:
every section of `DCAG.GradedAlgebra.Total` is a finite sum of homogeneous ones, so the double
induction `DCAG.GradedAlgebra.incl_induction` reduces the statement to the homogeneous case,
where it is the hypothesis transported along `i + j = j + i`. Sheafifying afterwards in
`CommRingCat` rather than transporting commutativity across a sheafification is what avoids the
separatedness argument of `DCAG.GradedAlgebra.mul_comm_totalSheaf`.

Homogeneous multiplication of a symmetric algebra commutes in every pair of degrees, not only in
degree one: that is `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm`, which comes from
the sectionwise symmetric algebra and not from the graded universal property.

A relative spectrum requires its algebra sheaf to be quasi-coherent, and that is not proved here:
`DCAG.LineBundle.Situation.isQuasicoherent_algebraSheaf` identifies the module underlying the
algebra sheaf below with the coproduct `⨁_{n ≥ 0} Sym^n L`, and
`DCAG.LineBundle.Situation.totalSpace` constructs the total space from it.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 01LM](https://stacks.math.columbia.edu/tag/01LM)
* [Stacks Project, Tag 01M2](https://stacks.math.columbia.edu/tag/01M2)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe w v u

namespace DCAG.GradedAlgebra

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{w}} {ι : Type} [DecidableEq ι]
  [AddCommMonoid ι] {P : ι → PresheafOfModules.{w} R} (A : GradedAlgebra P)

/-- Two homogeneous local sections of equal degree which are heterogeneously equal have the same
image in the ungraded realization. -/
theorem incl_congr_heq {U : Cᵒᵖ} {i j : ι} (h : i = j) {x : (P i).obj U} {y : (P j).obj U}
    (hxy : HEq x y) : A.incl i x = A.incl j y := by
  subst h
  rw [eq_of_heq hxy]

/-- **The ungraded realization of a graded algebra is commutative as soon as homogeneous
multiplication is**, in every pair of degrees. Every section is a finite sum of homogeneous
ones, so the statement reduces to the homogeneous case.

This is the universe-polymorphic form over an `AddCommMonoid` of degrees; the single-universe
`DCAG.GradedAlgebra.mul_comm_total` in `Constructions.GradedAlgebraToAlgebraSheaf` takes the
commutativity of the degree monoid as an explicit hypothesis instead. -/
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

/-- The commutative ring of sections of the ungraded realization of a graded algebra whose
homogeneous multiplication commutes. -/
@[instance_reducible]
def commRingTotal
    (hcomm : ∀ (i j : ι) (U : Cᵒᵖ) (x : (P i).obj U) (y : (P j).obj U),
      HEq ((A.mul i j).app U x y) ((A.mul j i).app U y x)) (U : Cᵒᵖ) :
    CommRing (A.Total U) :=
  { (inferInstance : Ring (A.Total U)) with
    mul_comm := fun a b => A.mul_comm_total_of_addCommMonoid hcomm a b }

/-- Restriction along a composite is the composite of the restrictions, on sections of the
ungraded realization. -/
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
    AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

attribute [instance] Situation.invertible

variable (D : Situation.{u})

/-- **An invertible module on a scheme is quasi-coherent**, and in particular the line bundle of
a situation is. -/
instance isQuasicoherent_lineBundle : D.L.IsQuasicoherent :=
  DCAG.Divisors.isQuasicoherent_of_isInvertible D.L

end DCAG.LineBundle
