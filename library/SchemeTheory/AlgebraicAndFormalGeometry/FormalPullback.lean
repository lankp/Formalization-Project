/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/FormalPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotientBijective
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingComplex
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingConstruction
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingEquivalence
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientMap
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.RestrictOpen
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFunctor.AffineSections
public import SchemeTheory.CohomologyOfSchemes.FormalGeometry.PowerAnnihilated
public import SchemeTheory.ConstructionsOfSchemes.CoherentAbelian.SchemeModules
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple

/-!
# Isomorphisms of sheaves of modules on affine opens
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.submoduleCompleteLattice

namespace DCAG.Algebraization

attribute [local instance] sectionsModuleΓ sectionsModuleΓSheaf sectionsSMulCommClassΓ
  sectionsModuleΓPresheaf sectionsModuleΓSheafPresheaf sectionsModuleΓSheafVal

/-- A morphism of sheaves of modules is an isomorphism if it is bijective on sections over affine
opens. -/
theorem isIso_of_affine_sections_bijective {X : Scheme.{u}} {M N : X.Modules} (a : M ⟶ N)
    (ha : ∀ U : X.affineOpens, Function.Bijective (a.val.app (op U.1)).hom) : IsIso a := by
  let M' : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
  let N' : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let a' : M' ⟶ N' := ⟨a.mapPresheaf⟩
  have ha' : IsIso a' := TopCat.Sheaf.isIso_iff_isIso_basis
    (B := fun U : X.affineOpens ↦ U.1)
    (by simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using X.isBasis_affineOpens)
    (fun U ↦ (ConcreteCategory.isIso_iff_bijective _).2 (ha U))
  have : IsIso ((Scheme.Modules.toPresheaf X).map a) :=
    (TopCat.Sheaf.forget AddCommGrpCat X).map_isIso a'
  exact isIso_of_reflects_iso a (Scheme.Modules.toPresheaf X)

end DCAG.Algebraization
