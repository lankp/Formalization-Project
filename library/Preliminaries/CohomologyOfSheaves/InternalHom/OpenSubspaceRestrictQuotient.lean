/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/OpenSubspaceRestrictQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedIsoOpenSubspace
public import Preliminaries.ModulesOnSites.Sheaf.CokernelLocalClosureRecognition
public import Preliminaries.ModulesOnSites.Sheaf.QuotientRingSheafOpenSubspaceIdeal
public import Preliminaries.ModulesOnSites.OverFunctorExact

/-!
# The restriction of a quotient of the structure sheaf to an open subspace

Let `U` be an open of a ringed space `X`, let `Φ : F ⟶ O_X` be a morphism of modules and let `Ψ` be
a morphism to the structure sheaf of `X|_U`. If `Ψ` and the restriction of `Φ` have the same image,
then the restriction of the cokernel of `Φ` to `X|_U` is the cokernel of `Ψ`.

## Main definitions

* `DCAG.SheafOfModules.openSubspaceRestrictCokernelIso`: the restriction commutes with cokernels.
* `DCAG.SheafOfModules.openSubspaceRestrictQuotientIso`: the statement above.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

open DCAG.Sites

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) AddCommGrpCat.{u}]
  [((Opens.grothendieckTopology X.carrier).over U).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The restriction to `X|_U` of a morphism to the structure sheaf of `X`. It is reducible since it
only abbreviates the image under two functors. -/
abbrev openSubspaceRestrictHom {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X)) :
    openSubspaceRestrictModule U F ⟶ _root_.SheafOfModules.unit (openSubspaceRing U) :=
  (openSubspaceEquiv U).functor.map
    ((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).map Φ)

/-- The restriction to an open subspace commutes with the cokernel of a morphism to the structure
sheaf. -/
def openSubspaceRestrictCokernelIso {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X)) :
    openSubspaceRestrictModule U (cokernel Φ) ≅ cokernel (openSubspaceRestrictHom U Φ) :=
  (openSubspaceEquiv U).functor.mapIso
      (PreservesCokernel.iso (_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U) Φ) ≪≫
    PreservesCokernel.iso (openSubspaceEquiv U).functor
      ((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).map Φ)

omit [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology ↥U) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology ↥U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) AddCommGrpCat.{u}]
  [((Opens.grothendieckTopology X.carrier).over U).WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- The image of the restriction of a morphism to the open subspace `U` has the same sections as the
image of its restriction to the slice site over `U`. -/
theorem sectionIdeal_idealOfHom_openSubspaceRestrictHom
    {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X)) (V : (Opens ↥U)ᵒᵖ) :
    sectionIdeal (idealOfHom (O := openSubspaceSheaf U) (openSubspaceRestrictHom U Φ)) V =
      sectionIdeal (idealOfHom (O := X.sheaf.over U)
          ((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).map Φ))
        (op ((openSubspaceSiteFunctor U).obj V.unop)) :=
  sectionIdeal_idealOfHom_openSubspaceEquiv U _ V

/-- If a morphism `Ψ` to the structure sheaf of `X|_U` has the same image as the restriction of `Φ`,
then the restriction of the cokernel of `Φ` is the cokernel of `Ψ`. -/
def openSubspaceRestrictQuotientIso {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X))
    {F' : _root_.SheafOfModules.{u} (openSubspaceRing U)}
    (φ : F' ⟶ _root_.SheafOfModules.unit (openSubspaceRing U))
    (h : ∀ V : (Opens ↥U)ᵒᵖ,
      sectionIdeal (idealOfHom (O := openSubspaceSheaf U)
          (openSubspaceRestrictHom U Φ)) V =
        sectionIdeal (idealOfHom (O := openSubspaceSheaf U) φ) V) :
    openSubspaceRestrictModule U (cokernel Φ) ≅ cokernel φ :=
  openSubspaceRestrictCokernelIso U Φ ≪≫
    cokernelIsoOfSectionIdealEq (openSubspaceRestrictHom U Φ) φ h

/-- The isomorphism `openSubspaceRestrictQuotientIso`, where the images are compared on the slice
site over `U`. -/
def openSubspaceRestrictQuotientIsoOfSlice {F : _root_.SheafOfModules.{u} (structureSheafRing X)}
    (Φ : F ⟶ _root_.SheafOfModules.unit (structureSheafRing X))
    {F' : _root_.SheafOfModules.{u} (openSubspaceRing U)}
    (φ : F' ⟶ _root_.SheafOfModules.unit (openSubspaceRing U))
    (h : ∀ V : (Opens ↥U)ᵒᵖ,
      sectionIdeal (idealOfHom (O := openSubspaceSheaf U) φ) V =
        sectionIdeal (idealOfHom (O := X.sheaf.over U)
            ((_root_.SheafOfModules.overFunctor.{u} (structureSheafRing X) U).map Φ))
          (op ((openSubspaceSiteFunctor U).obj V.unop))) :
    openSubspaceRestrictModule U (cokernel Φ) ≅ cokernel φ :=
  openSubspaceRestrictQuotientIso U Φ φ fun V ↦
    (sectionIdeal_idealOfHom_openSubspaceRestrictHom U Φ V).trans (h V).symm

end DCAG.SheafOfModules

end
