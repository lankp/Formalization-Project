/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/KFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.Tactic.CrossRefAttribute
public import Preliminaries.ModulesOnSites.Monoidal.LargeUniverse
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# K-flat complexes of modules

## Main definitions

* `CochainComplex.KFlat`: a complex `K` of `R`-modules is K-flat if `M ⊗ K` is acyclic for every
  acyclic complex `M`.
* `CochainComplex.restrictScalars`, `CochainComplex.extendScalars`: restriction and extension of
  scalars, term by term.

## Main results

* `HomologicalComplex.Acyclic.of_iso`: acyclicity is invariant under isomorphisms.
* `CochainComplex.restrictScalars_acyclic_iff`: a complex is acyclic if and only if its restriction
  of scalars is.

## References

* [Stacks Project, Tag 06XZ](https://stacks.math.columbia.edu/tag/06XZ)
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u v

variable {R R' : Type u} [CommRing R] [CommRing R']

/-- A complex `K` of `R`-modules is *K-flat* if the total complex of `M ⊗ K` is acyclic for every
acyclic complex `M` of `R`-modules. -/
@[stacks 06XZ]
def CochainComplex.KFlat (K : CochainComplex (ModuleCat.{max u v} R) ℤ) : Prop :=
  letI := ModuleCat.liftedModuleMonoidalStruct.{u, v} (R := R)
  letI := ModuleCat.liftedModuleMonoidal.{u, v} (R := R)
  ∀ M : CochainComplex (ModuleCat.{max u v} R) ℤ,
    M.Acyclic → (HomologicalComplex.tensorObj M K).Acyclic

/-- A complex isomorphic to an acyclic complex is acyclic. -/
theorem HomologicalComplex.Acyclic.of_iso {M N : CochainComplex (ModuleCat.{v} R) ℤ}
    (e : M ≅ N) (h : M.Acyclic) : N.Acyclic :=
  fun i ↦ HomologicalComplex.ExactAt.of_iso (h i) e

/-- Restriction of scalars of complexes along `φ : R →+* R'`, term by term. -/
@[ega "III 6.3.10"]
noncomputable def CochainComplex.restrictScalars (φ : R →+* R') :
    CochainComplex (ModuleCat R') ℤ ⥤ CochainComplex (ModuleCat R) ℤ :=
  (ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Extension of scalars of complexes along `φ : R →+* R'`, term by term. -/
@[ega "III 7.4.1"]
noncomputable def CochainComplex.extendScalars (φ : R →+* R') :
    CochainComplex (ModuleCat R) ℤ ⥤ CochainComplex (ModuleCat R') ℤ :=
  (ModuleCat.extendScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)

/-- A complex of modules is acyclic if and only if its restriction of scalars is. -/
theorem CochainComplex.restrictScalars_acyclic_iff (φ : R →+* R')
    (L : CochainComplex (ModuleCat R') ℤ) :
    ((CochainComplex.restrictScalars φ).obj L).Acyclic ↔ L.Acyclic := by
  refine forall_congr' fun i ↦ ?_
  rw [HomologicalComplex.exactAt_iff, HomologicalComplex.exactAt_iff,
    ShortComplex.moduleCat_exact_iff, ShortComplex.moduleCat_exact_iff]
  rfl
