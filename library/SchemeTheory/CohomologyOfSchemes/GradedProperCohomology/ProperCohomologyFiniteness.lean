/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedProperCohomology/ProperCohomologyFiniteness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedFiniteType
public import SchemeTheory.CohomologyOfSchemes.GradedProperCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# Finiteness of the cohomology of graded modules

Let `B` be a Noetherian ring and `X'` proper over `Spec B`.  The cohomology of a coherent module on
`X'` is finite over `B`.  Hence so is that of a graded module on a scheme `X`, if the two agree.

## Main results

* `DCAG.AlgebraicGeometry.GradedProperCohomology.moduleFinite_cohomologyOf`: coherent modules on
  `X'`.
* `DCAG.AlgebraicGeometry.GradedProperCohomology.moduleFinite_gradedCohomologySum`: graded modules
  on `X`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02O6, 0897
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GradedProperCohomology

/-- Let `g : Y ⟶ Spec R` be proper with `R` Noetherian, and `G` a coherent module on `Y`.  Then
`Hⁱ(Y, G)` is a finite `R`-module. -/
theorem moduleFinite_cohomologyOf {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}}
    (g : Y ⟶ Spec (.of R)) [IsProper g] (G : Y.Modules) [G.IsCoherent] (i : ℕ) :
    Module.Finite R
      ↥((ModuleCat.restrictScalars (specAlgebraRingHom R g)).obj (cohomologyOf Y i G)) := by
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr inferInstance
  have := _root_.AlgebraicGeometry.ProperCoherenceWitness.moduleFinite_cohomology g G i
  have key : ∀ a : Γ(Spec (.of R), ⊤),
      specAlgebraRingHom R g ((Scheme.ΓSpecIso (.of R)).hom a) = g.appTop.hom a :=
    fun a ↦ congrArg g.appTop.hom (Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of R)) a)
  exact Module.Finite.of_surjective
    (M := ↥((ModuleCat.restrictScalars g.appTop.hom).obj (cohomologyOf Y i G)))
    (σ := (Scheme.ΓSpecIso (.of R)).hom.hom)
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a x ↦ by
        change g.appTop.hom a • (show cohomologyOf Y i G from x)
          = specAlgebraRingHom R g ((Scheme.ΓSpecIso (.of R)).hom a) •
            (show cohomologyOf Y i G from x)
        rw [key] }
    Function.surjective_id

/-- Let `B` be a Noetherian ring that acts on the cohomology `Hᵖ(X, F)` of a graded module.  If this
module is the cohomology of a coherent module on a scheme proper over `Spec B`, then it is finite
over `B`. -/
theorem moduleFinite_gradedCohomologySum {B : Type u} [CommRing B] [IsNoetherianRing B]
    {X : Scheme.{u}} {𝓑 : _root_.SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf}
    (F : _root_.SheafOfModules.GradedModule 𝓑) (p : ℕ) {X' : Scheme.{u}}
    (f' : X' ⟶ Spec (.of B)) [IsProper f'] (F' : X'.Modules) [F'.IsCoherent]
    [Module B (gradedCohomologySum F p)]
    (cmp : gradedCohomologySum F p ≃ₗ[B]
      ↥((ModuleCat.restrictScalars (specAlgebraRingHom B f')).obj (cohomologyOf X' p F'))) :
    Module.Finite B (gradedCohomologySum F p) :=
  have := moduleFinite_cohomologyOf f' F' p
  Module.Finite.equiv cmp.symm

end DCAG.AlgebraicGeometry.GradedProperCohomology
