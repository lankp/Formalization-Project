/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraDescentOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentSitePushforward
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraOpenSubspace
import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforwardEquivalence

/-!
# Descent of sheaves of graded algebras on an open subspace
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction
open SheafOfModules.GradedAlgebra

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  {R' : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u}}
  (α : (structureSheafRing X).over U ⟶ R')

/-- The functor from sheaves of rings on the localized site over `U` to those on `U`. -/
abbrev openSubspaceRingPushforward :
    Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u} ⥤
      Sheaf (Opens.grothendieckTopology ↥U) RingCat.{u} :=
  (openSubspaceSiteFunctor U).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology ↥U) ((Opens.grothendieckTopology X.carrier).over U)

/-- A sheaf of rings on the localized site, as one on `U`. -/
abbrev openSubspaceRingSheaf : Sheaf (Opens.grothendieckTopology ↥U) RingCat.{u} :=
  (openSubspaceRingPushforward U).obj R'

/-- A morphism from the structure sheaf of the localized site, as one on `U`. -/
abbrev openSubspaceRingHom :
    structureSheafRing (openSubspace U) ⟶ openSubspaceRingSheaf U (R' := R') :=
  (openSubspaceRingPushforward U).map α

/-- If `α` is locally surjective, then so is `openSubspaceRingHom U α`. -/
instance isLocallySurjective_openSubspaceRingHom
    [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) α.hom] :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology ↥U)
      (openSubspaceRingHom U α).hom :=
  Presheaf.isLocallySurjective_whisker (Opens.grothendieckTopology ↥U)
    ((Opens.grothendieckTopology X.carrier).over U) (openSubspaceSiteFunctor U) α.hom

/-- The functor from modules on the localized site to those on `U` is full. -/
instance full_pushforward_openSubspaceRingSheaf :
    (_root_.SheafOfModules.pushforward.{u} (𝟙 (openSubspaceRingSheaf U (R' := R')))).Full :=
  DCAG.Sites.full_pushforward_of_siteEquiv (Opens.grothendieckTopology ↥U)
    U.overEquivalence.symm R'

/-- The functor from modules on the localized site to those on `U` is faithful. -/
instance faithful_pushforward_openSubspaceRingSheaf :
    (_root_.SheafOfModules.pushforward.{u} (𝟙 (openSubspaceRingSheaf U (R' := R')))).Faithful :=
  DCAG.Sites.faithful_pushforward_of_siteEquiv (Opens.grothendieckTopology ↥U)
    U.overEquivalence.symm R'

/-- The square of ring sheaves for the descent commutes. -/
theorem openSubspace_descent_square :
    openSubspaceStructureMap U ≫ (openSubspaceRingPushforward U).map α =
      openSubspaceRingHom U α ≫ 𝟙 (openSubspaceRingSheaf U (R' := R')) :=
  (Category.id_comp _).trans (Category.comp_id _).symm

variable [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) α.hom]
  (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U))
  (hA : ∀ (n : ℤ) (V : (Over U)ᵒᵖ) (b : ((structureSheafRing X).over U).obj.obj V),
    b ∈ RingHom.ker (α.hom.app V).hom → ∀ m : (A.piece n).val.obj V, b • m = 0)

omit [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) α.hom] in
include hA in
/-- If the kernel of `α` annihilates `A`, then the kernel of `openSubspaceRingHom U α` annihilates
`A` on `U`. -/
theorem smul_openSubspaceGradedAlgebra_eq_zero (n : ℤ) (V : (Opens ↥U)ᵒᵖ)
    (b : (structureSheafRing (openSubspace U)).obj.obj V)
    (hb : b ∈ RingHom.ker ((openSubspaceRingHom U α).hom.app V).hom)
    (m : ((openSubspaceGradedAlgebra U A).piece n).val.obj V) : b • m = 0 :=
  ChangeOfRings.smul_pushforward_eq_zero (F := openSubspaceSiteFunctor U) α
    (openSubspaceRingHom U α) (openSubspaceStructureMap U) (𝟙 _)
    (openSubspace_descent_square U α) (A.piece n) (hA n) V b hb m

/-- The homomorphism from the descent of `A`, read on `U`, to the descent of `A` on `U`. -/
def descendOpenSubspaceHom :
    _root_.SheafOfModules.GradedAlgebra.UnitalHom
      (_root_.SheafOfModules.GradedAlgebra.pushforward
        (𝟙 (openSubspaceRingSheaf U (R' := R')))
        (_root_.SheafOfModules.GradedAlgebra.descend α A hA))
      (_root_.SheafOfModules.GradedAlgebra.descend (openSubspaceRingHom U α)
        (openSubspaceGradedAlgebra U A) (smul_openSubspaceGradedAlgebra_eq_zero U α A hA)) :=
  descendSitePushforwardHom (F := openSubspaceSiteFunctor U) α (openSubspaceRingHom U α)
    (openSubspaceStructureMap U) (𝟙 _) (openSubspace_descent_square U α) A hA
    (smul_openSubspaceGradedAlgebra_eq_zero U α A hA)

/-- `descendOpenSubspaceHom` is an isomorphism in each degree. -/
instance isIso_descendOpenSubspaceHom_app (n : ℤ) :
    IsIso ((descendOpenSubspaceHom U α A hA).app n) :=
  isIso_descendSitePushforwardHom_app (F := openSubspaceSiteFunctor U) α
    (openSubspaceRingHom U α) (openSubspaceStructureMap U) (𝟙 _)
    (openSubspace_descent_square U α) A hA
    (smul_openSubspaceGradedAlgebra_eq_zero U α A hA) n

end DCAG.SheafOfModules
