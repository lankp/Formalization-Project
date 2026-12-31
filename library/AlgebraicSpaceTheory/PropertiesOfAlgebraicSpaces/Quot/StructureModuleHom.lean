/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/StructureModuleEndomorphisms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.InvertibleModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.Categories.Comma.CostructuredArrowIsoTerminal
public import SchemeTheory.Descent.BigSiteColimits.PresentationLifting
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# Morphisms from the structure module of a scheme

Let `V` be a scheme of the site, regarded as an algebraic space.  Morphisms from the structure
module of `V` to a module `M` are the sections of `M` over the identity of `V`.

## Main definitions

* `AlgebraicGeometry.Space.idEtaleChartIsTerminal`: the identity of `V` is a terminal object of the
  small étale site of `V`.
* `AlgebraicGeometry.Space.structureModuleHomEquiv`: morphisms from the structure module are
  sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The identity of a scheme is a terminal object of the small étale site of the algebraic space
which the scheme represents. -/
def idEtaleChartIsTerminal (V : BigFppfOver B S hS) : IsTerminal (idEtaleChart B S hS V) :=
  ObjectProperty.isTerminalOfIsTerminalObj _
    (CostructuredArrow.mkIdTerminal (S := yoneda) (Y := V))

variable (V : BigFppfOver B S hS) (M : Modules.{u, u} B S hS ((schemeSpaceFunctor B S hS).obj V).1
  ((schemeSpaceFunctor B S hS).obj V).2)

/-- A morphism `f` from the structure module of a scheme to `M` corresponds to the section $f(1)$ of
`M` over the identity. -/
def structureModuleHomEquiv : (structureModule ((schemeSpaceFunctor B S hS).obj V) ⟶ M) ≃
    M.val.obj (op (idEtaleChart B S hS V)) :=
  (SheafOfModules.unitHomEquiv M).trans
    (PresheafOfModules.sectionsEquivObjOfIsTerminal M.val (idEtaleChartIsTerminal B S hS V))

/-- The morphisms from the structure module of a scheme form a `u`-small type. -/
instance small_structureModule_hom :
    Small.{u} (structureModule ((schemeSpaceFunctor B S hS).obj V) ⟶ M) :=
  small_of_injective (structureModuleHomEquiv V M).injective

/-- The isomorphisms from the structure module of a scheme form a `u`-small type. -/
instance small_structureModule_iso :
    Small.{u} (structureModule ((schemeSpaceFunctor B S hS).obj V) ≅ M) :=
  small_of_injective (f := Iso.hom) fun _ _ h ↦ Iso.ext h

end AlgebraicGeometry.Space
