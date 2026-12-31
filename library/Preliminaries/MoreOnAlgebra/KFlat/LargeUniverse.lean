/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/LargeUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.ModulesOnSites.Monoidal.LargeUniverse
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent

/-!
# K-flatness and change of scalars above the ring universe

Let `f : R →+* A` be a homomorphism of commutative rings.  Tensor products of complexes and change
of scalars along `f` are defined for modules in a universe above those of the rings.  A complex is
acyclic if and only if its restriction of scalars is.

## Main definitions

* `CochainComplex.tensorRightLarge`: tensoring a complex on the
  right and totalizing, at a module universe above the ring's.
* `CochainComplex.extendScalarsLarge`, `CochainComplex.restrictScalarsLarge`: change of scalars
  along `f : R →+* A` on complexes whose modules are large enough for both rings.

## Main results

* `CochainComplex.restrictScalarsLarge_acyclic_iff`: restriction of scalars preserves and reflects
  acyclicity.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct ChangeOfRings

universe u v uR uA

namespace CochainComplex

section KFlat

variable {R : Type u} [CommRing R]

/-- Tensoring on the right with `N` and totalizing, on complexes of `R`-modules in a universe
above the ring's. -/
abbrev tensorRightLarge (N : CochainComplex (ModuleCat.{max u v} R) ℤ) :=
  letI := ModuleCat.liftedModuleMonoidalStruct.{u, v} (R := R)
  letI := ModuleCat.liftedModuleMonoidal.{u, v} (R := R)
  CochainComplex.trightCochain N

end KFlat

section ChangeOfScalars

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A]

/-- Degreewise extension of scalars along `f : R →+* A` on complexes, at any module universe
large enough to hold the modules of both rings. -/
def extendScalarsLarge (f : R →+* A) :
    CochainComplex (ModuleCat.{max v uR uA} R) ℤ ⥤
      CochainComplex (ModuleCat.{max v uR uA} A) ℤ :=
  letI : (ModuleCat.extendScalars.{uR, uA, max v uR uA} f).Additive := by
    let _ := f.toAlgebra
    refine ⟨fun {_ _ a b} ↦ ?_⟩
    ext x
    change (1 : A) ⊗ₜ[R,f] ((a + b) x) =
      (1 : A) ⊗ₜ[R,f] a x + (1 : A) ⊗ₜ[R,f] b x
    exact TensorProduct.tmul_add _ _ _
  (ModuleCat.extendScalars.{uR, uA, max v uR uA} f).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- Degreewise restriction of scalars along `f : R →+* A` on complexes, at any module universe
large enough to hold the modules of both rings. It changes neither the underlying abelian
groups nor the differentials. -/
def restrictScalarsLarge (f : R →+* A) :
    CochainComplex (ModuleCat.{max v uR uA} A) ℤ ⥤
      CochainComplex (ModuleCat.{max v uR uA} R) ℤ :=
  (ModuleCat.restrictScalars.{max v uR uA} f).mapHomologicalComplex
    (ComplexShape.up ℤ)

/-- Restriction of scalars both preserves and reflects acyclicity: in each degree the short
complex whose exactness is at stake has the same underlying maps of abelian groups before and
after restriction. -/
theorem restrictScalarsLarge_acyclic_iff (f : R →+* A)
    (K : CochainComplex (ModuleCat.{max v uR uA} A) ℤ) :
    ((restrictScalarsLarge.{v} f).obj K).Acyclic ↔ K.Acyclic := by
  refine forall_congr' fun i ↦ ?_
  rw [HomologicalComplex.exactAt_iff, HomologicalComplex.exactAt_iff,
    ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl

end ChangeOfScalars

end CochainComplex
