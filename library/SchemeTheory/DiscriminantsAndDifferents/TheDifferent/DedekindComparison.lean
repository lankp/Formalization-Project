/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/DedekindComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.FinitePresentationLocal
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.Trace.Basic
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationIndependence
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule0BVG
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import Mathlib.RingTheory.Flat.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport

/-!
# The different on an affine chart is the Dedekind different

Let `f : Y ⟶ X` be a flat locally quasi-finite morphism of locally Noetherian schemes with
relative dualizing module `ω_{Y/X}` and trace element `τ_{Y/X}`, and let `V = Spec B` and
`U = Spec A` be affine opens with `f(V) ⊆ U`.  If the Dedekind different of `A → B` is defined,
then the different `𝔇_f` of Tag 0BW4 agrees on `V` with the Dedekind different `𝔇_{B/A}` of
Tag 0BW1.

## Implementation notes

Tag 0BW5 states the conclusion as an equality `𝔇_f|_V = (𝔇_{B/A})~` of coherent ideal sheaves
on `V`.  The different is coherent (`DCAG.Discriminant.isCoherent_different`) and a coherent
sheaf on an affine scheme is the tilde of its module of sections, so that equality holds exactly
when the two ideals of sections over `V` agree; the statement below is that equality of ideals
of `Γ(Y, V)`, which is the same content without any transport of sheaves along `V ≅ Spec B`.

The proof is the Stacks one.  The different is the annihilator of the cokernel of
`τ_{Y/X} : 𝒪_Y → ω_{Y/X}`, and on a coherent module over an affine open the sections of the
annihilator sheaf are the annihilator of the module of sections.  On the chart the map
`Γ(Y, V) → Γ(ω_{Y/X}, V)` becomes `B → Hom_A(B, A)`, `1 ↦ Tr_{B/A}`: the identification of
`Γ(ω_{Y/X}, V)` with `Hom_A(B, A)` is the factorization of `A → B` through itself
(`DCAG.Discriminant.selfFactorization`), and the image of the trace element is the ordinary
trace by uniqueness of trace elements (Tag 0BT7) together with Tag 0BT8; under the trace-pairing
identification of the complementary module this is the image of `1`
(`DCAG.Discriminant.selfFactorizationDualEquiv_finiteFlatTraceElement`), which is Tag 0BW3 (1)
(`DCAG.Discriminant.complementaryModuleEquivDualizingModule_one_eq_traceElement`).  Tag 0BW3
(2) then says that the annihilator of `Hom_A(B, A) / B·Tr_{B/A}` is the Dedekind different
ideal.

## References

* [Stacks Project, Tag 0BW5](https://stacks.math.columbia.edu/tag/0BW5)
* [Stacks Project, Tag 0BW1](https://stacks.math.columbia.edu/tag/0BW1)
* [Stacks Project, Tag 0BW3](https://stacks.math.columbia.edu/tag/0BW3)
* [Stacks Project, Tag 0BT7](https://stacks.math.columbia.edu/tag/0BT7)
* [Stacks Project, Tag 0BT8](https://stacks.math.columbia.edu/tag/0BT8)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
  RingedSpaceModuleAdjunction TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

universe u v

namespace DCAG.Discriminant

attribute [local instance] algebraDualModule

/-! ### The generic-fibre trace of a flat finite algebra -/

section Algebraic

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- For a module-finite algebra the relative dualizing module of the identity factorization is
`Hom_A(B, A) ⊗_B B`, hence canonically `Hom_A(B, A)`. -/
def selfFactorizationDualEquiv [Module.Finite A B] :
    dualizingModule (selfFactorization A B) ≃ₗ[B] Module.Dual A B := by
  let eAdd : (Module.Dual A B ⊗[B] B) ≃+ Module.Dual A B :=
    (TensorProduct.comm B (Module.Dual A B) B).toAddEquiv.trans
      (TensorProduct.lid B (Module.Dual A B)).toAddEquiv
  refine { toAddEquiv := eAdd, map_smul' := fun c x => ?_ }
  change TensorProduct.lid B (Module.Dual A B)
      ((TensorProduct.comm B (Module.Dual A B) B).toAddEquiv
        ((TensorProduct.comm B (Module.Dual A B) B).toAddEquiv.symm
          (c • (TensorProduct.comm B (Module.Dual A B) B).toAddEquiv x))) = _
  simp [eAdd]
  rfl

end Algebraic

end DCAG.Discriminant

end
