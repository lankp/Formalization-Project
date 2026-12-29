/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/FormalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import SchemeTheory.AlgebraicAndFormalGeometry.IdealPowerQuotient
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.PropertiesOfSchemes.SubmoduleCompleteLattice
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import Preliminaries.SheavesOfModules.Coherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealPowerAnnihilation
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.LeftQuasiInverse
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.UnitIdeal
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingCategory.GlueingDatum
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingCategory.Adjunction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Basic
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex.Exact
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Modules
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence.MainTheorem
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import SchemeTheory.ConstructionsOfSchemes.CoherentAbelian.SchemeModules

/-!
# The formal pullback of an algebraization

Let `X` be a locally Noetherian scheme, `ℐ` a quasi-coherent sheaf of ideals on `X` and `G` a
coherent `𝒪_X`-module. The completion functor of Stacks 0880 sends `G` to the inverse system
`n ↦ G / ℐ ⁿ⁺¹ G` of coherent modules, and `DCAG.Algebraization.completionToLimit` is the
canonical map from `G` to the limit of that system. Given a coherent `ℐ`-adic system `(F_n)`
together with a map `α : (F_n) ⟶ (G / ℐ ⁿ⁺¹ G)` of inverse systems, the *formal pullback* is the
fibre product

`P = G ×_{lim G / ℐ ⁿ⁺¹ G} lim F_n`

formed in the abelian category of `𝒪_X`-modules.

A coherent module `F` with a map `a : F ⟶ G` and an identification `β` of `(F_n)` with the
completion of `F` compatible with `α` maps canonically to `P`. That map is an isomorphism as soon
as, over every affine open `U`, the kernel and the cokernel of `a` on sections are `ℐ(U)`-power
torsion. Consequently any two such algebraizations of `(F_n)` over `G` are related by a unique
isomorphism compatible with the maps to `G` and with the identifications of the formal system,
which is the uniqueness clause of Stacks 0889.

The formal pullback commutes with restriction to an open subscheme, and it is coherent as soon
as such an algebraization exists over every affine open.

## References

* [Stacks Project, Tag 0889](https://stacks.math.columbia.edu/tag/0889)
* [Stacks Project, Tag 0880](https://stacks.math.columbia.edu/tag/0880)
* [Stacks Project, Tag 087W](https://stacks.math.columbia.edu/tag/087W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  monoSubmoduleι sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal

/-! ### Restriction to an open subscheme -/

/-- Restriction along an open immersion preserves limits indexed by `ℕᵒᵖ`. -/
public theorem preservesLimitsOfShape_natOp_restrictFunctor {Y Z : Scheme.{u}} (r : Z ⟶ Y)
    [IsOpenImmersion r] : PreservesLimitsOfShape ℕᵒᵖ (Scheme.Modules.restrictFunctor r) := by
  have h₀ : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.toPresheaf Y) :=
    preservesLimitsOfSize_shrink _
  have h₁ : PreservesLimitsOfShape ℕᵒᵖ
      ((Functor.whiskeringLeft _ _ Ab.{u}).obj r.opensFunctor.op) := inferInstance
  have e : Scheme.Modules.restrictFunctor r ⋙ Scheme.Modules.toPresheaf Z ≅
      Scheme.Modules.toPresheaf Y ⋙
        (Functor.whiskeringLeft _ _ _).obj r.opensFunctor.op := Iso.refl _
  have h₂ : PreservesLimitsOfShape ℕᵒᵖ
      (Scheme.Modules.restrictFunctor r ⋙ Scheme.Modules.toPresheaf Z) :=
    preservesLimitsOfShape_of_natIso e.symm
  have h₃ : PreservesLimitsOfSize.{0, 0} (Scheme.Modules.toPresheaf Z) :=
    preservesLimitsOfSize_shrink _
  have h₄ : ReflectsLimitsOfShape ℕᵒᵖ (Scheme.Modules.toPresheaf Z) :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (Scheme.Modules.toPresheaf Z)

attribute [local instance] preservesLimitsOfShape_natOp_restrictFunctor

/-! ### An affine-local criterion for the comparison to be invertible -/

/-- A morphism of `𝒪_X`-modules which is bijective on the sections over every affine open is an
isomorphism. -/
public theorem isIso_of_affine_sections_bijective {X : Scheme.{u}} {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ U : X.affineOpens, Function.Bijective (a.val.app (op U.1)).hom) : IsIso a := by
  let M' : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let a' : M' ⟶ N' := ⟨a.mapPresheaf⟩
  have ha' : IsIso a' := TopCat.Sheaf.isIso_iff_isIso_basis
    (B := fun U : X.affineOpens => U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.isBasis_affineOpens)
    (fun U => (ConcreteCategory.isIso_iff_bijective _).2 (ha U))
  have : IsIso ((Scheme.Modules.toPresheaf X).map a) :=
    (TopCat.Sheaf.forget AddCommGrpCat X).map_isIso a'
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf X)

end DCAG.Algebraization

end
