/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Module/FinitePresentationRel/Finite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.MoreOnAlgebra.FinitePresentationRel.Basic

/-!
# Relative finite presentation along a finite ring map

Let `A → B` be a finite map of `R`-algebras and `M` a `B`-module.

## Main results

* `Module.finitePresentationRel_iff_of_finite`: `M` is finitely presented relative to `R` as an
  `A`-module if and only if it is so as a `B`-module.

## References

* [Stacks Project, Tag 05H0](https://stacks.math.columbia.edu/tag/05H0)
-/

public section

/-- Let `A → B` be a finite map of `R`-algebras of finite type and `M` a `B`-module.  Then `M` is
finitely presented relative to `R` as an `A`-module if and only if it is so as a `B`-module. -/
@[stacks 05H0]
theorem Module.finitePresentationRel_iff_of_finite
    (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FiniteType R A] [Module.Finite A B]
    (M : Type*) [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M] :
    Module.FinitePresentationRel R A M ↔ Module.FinitePresentationRel R B M := by
  obtain ⟨n, α, hα⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := R) (S := A)).mp inferInstance
  let P := MvPolynomial (Fin n) R
  let : Algebra P A := α.toRingHom.toAlgebra
  let : Algebra P B := ((algebraMap A B).comp α.toRingHom).toAlgebra
  let : Module P M := Module.compHom M α.toRingHom
  have : IsScalarTower R P A := .of_algebraMap_eq' α.comp_algebraMap.symm
  have : IsScalarTower P A B := .of_algebraMap_eq' rfl
  have : IsScalarTower P A M := ⟨fun p a m ↦ mul_smul (α p) a m⟩
  have : IsScalarTower P B M := .to₁₃₄ P A B M
  have : Module.Finite P A := .of_surjective (Algebra.linearMap P A) hα
  have : Module.Finite P B := .trans A B
  obtain ⟨C, _, _, _, _, _, f, hf⟩ := Module.Finite.exists_free_surjective P B
  let : Algebra C B := f.toRingHom.toAlgebra
  let : Module C M := Module.compHom M f.toRingHom
  let : Algebra R C := ((algebraMap P C).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P C := .of_algebraMap_eq' rfl
  have : IsScalarTower P C B := .of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower R P B := .to₁₂₄ R P A B
  have : IsScalarTower R C B := .to₁₃₄ R P C B
  have : IsScalarTower C B M := ⟨fun c b m ↦ mul_smul (f c) b m⟩
  have : IsScalarTower P C M := .to₁₂₄ P C B M
  have : Module.FinitePresentation P C := Module.finitePresentation_of_projective P C
  have : Algebra.FinitePresentation R C := .trans R P C
  rw [finitePresentationRel_iff_of_surjective P hα, finitePresentationRel_iff_of_surjective C hf]
  exact ⟨fun _ ↦ .of_restrictScalars_of_finiteType P, fun _ ↦ .trans P M C⟩
