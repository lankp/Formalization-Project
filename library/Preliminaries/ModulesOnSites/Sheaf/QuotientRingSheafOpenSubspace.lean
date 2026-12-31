/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/QuotientRingSheafOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.QuotientRingSheafPushforward
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentOpenSubspace

/-!
# The quotient of the structure sheaf by an ideal on an open subspace
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

open DCAG.Sites

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  [HasWeakSheafify (Opens.grothendieckTopology ↥U) CommRingCat.{u}]
  [HasWeakSheafify ((Opens.grothendieckTopology X.carrier).over U) CommRingCat.{u}]
  (I : DCAG.Sites.IdealSubsheaf.{u, u, u} (X.sheaf.over U))

/-- Let `I'` have the sections of the ideal `I` on `U`. Then the quotient of `O_U` by `I'` is that
of `O_X` by `I` on `U`. -/
def openSubspaceQuotientRingIso (I' : DCAG.Sites.IdealSubsheaf.{u, u, u} (openSubspace U).sheaf)
    (hI' : ∀ V : (Opens ↥U)ᵒᵖ, sectionIdeal I' V =
      sectionIdeal I (op ((openSubspaceSiteFunctor U).obj V.unop))) :
    quotientRingSheaf.{u, u, u} I' ≅
      (commRingPushforward (Opens.grothendieckTopology ↥U)
        (openSubspaceSiteFunctor U)).obj (quotientRingSheaf.{u, u, u} I) :=
  pushforwardQuotientRingIso (Opens.grothendieckTopology ↥U) (openSubspaceSiteFunctor U) I I' hI'

/-- The isomorphism of the two quotients as sheaves of rings, not necessarily commutative. -/
def openSubspaceRingQuotientIso (I' : DCAG.Sites.IdealSubsheaf.{u, u, u} (openSubspace U).sheaf)
    (hI' : ∀ V : (Opens ↥U)ᵒᵖ, sectionIdeal I' V =
      sectionIdeal I (op ((openSubspaceSiteFunctor U).obj V.unop))) :
    toRingCat (Opens.grothendieckTopology ↥U) (quotientRingSheaf.{u, u, u} I') ≅
      openSubspaceRingSheaf U
        (R' := toRingCat ((Opens.grothendieckTopology X.carrier).over U)
          (quotientRingSheaf.{u, u, u} I)) :=
  (sheafCompose (Opens.grothendieckTopology ↥U)
      (forget₂ CommRingCat.{u} RingCat.{u})).mapIso (openSubspaceQuotientRingIso U I I' hI')

/-- The isomorphism of the two quotients respects the morphisms from `O_U`. -/
@[reassoc (attr := simp)]
theorem quotientRingHom_comp_openSubspaceRingQuotientIso_hom
    (I' : DCAG.Sites.IdealSubsheaf.{u, u, u} (openSubspace U).sheaf)
    (hI' : ∀ V : (Opens ↥U)ᵒᵖ, sectionIdeal I' V =
      sectionIdeal I (op ((openSubspaceSiteFunctor U).obj V.unop))) :
    quotientRingHom I' ≫ (openSubspaceRingQuotientIso U I I' hI').hom =
      openSubspaceRingHom U (quotientRingHom I) :=
  congrArg
    (fun g ↦ (sheafCompose (Opens.grothendieckTopology ↥U)
      (forget₂ CommRingCat.{u} RingCat.{u})).map g)
    (toQuotientRingSheaf_comp_quotientRingSheafIso_hom
      (pushforwardToQuotientRingSheaf (Opens.grothendieckTopology ↥U)
        (openSubspaceSiteFunctor U) I) I' fun V ↦
        (ker_pushforwardToQuotientRingSheaf_app (Opens.grothendieckTopology ↥U)
          (openSubspaceSiteFunctor U) I V).trans (hI' V).symm)

end DCAG.SheafOfModules
