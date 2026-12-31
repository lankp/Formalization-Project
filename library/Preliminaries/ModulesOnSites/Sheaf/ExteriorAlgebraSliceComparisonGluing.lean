/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraSliceComparisonGluing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDescentOpenSubspace
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraIdentityGenerator
public import Preliminaries.ModulesOnSites.Sheaf.GradedSliceRestriction
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforwardEquivalence

/-!
# Exterior algebras of descended sheaves of graded algebras on open subspaces
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe t a v u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R R' : Sheaf J RingCat.{t}}
  (α : R ⟶ R') [Presheaf.IsLocallySurjective J α.hom] (U : C) (A : GradedAlgebra.{t, t} R)
  (hA : ∀ (n : ℤ) (X : Cᵒᵖ) (b : R.obj.obj X), b ∈ RingHom.ker (α.hom.app X).hom →
    ∀ m : (A.piece n).val.obj X, b • m = 0)

omit [Presheaf.IsLocallySurjective J α.hom] in
include hA in
/-- If the kernel of `α` annihilates `A`, then the kernel of its restriction annihilates that of
`A`. -/
theorem smul_over_eq_zero (n : ℤ) (V : (Over U)ᵒᵖ) (b : (R.over U).obj.obj V)
    (hb : b ∈ RingHom.ker ((overRingHom α U).hom.app V).hom)
    (m : ((A.over U).piece n).val.obj V) : b • m = 0 :=
  hA n (op V.unop.left) b hb m

variable (hA' : ∀ (n : ℤ) (V : (Over U)ᵒᵖ) (b : (R.over U).obj.obj V),
  b ∈ RingHom.ker ((overRingHom α U).hom.app V).hom →
  ∀ m : ((A.over U).piece n).val.obj V, b • m = 0)

/-- If the descent of `A|_U` is the exterior algebra of its degree-one piece, then so is the
restriction of the descent of `A`. -/
theorem isExteriorAlgebra_id_over_descend
    (h : IsExteriorAlgebra (descend (overRingHom α U) (A.over U) hA')
      (𝟙 ((descend (overRingHom α U) (A.over U) hA').piece 1))) :
    IsExteriorAlgebra ((descend α A hA).over U)
      (𝟙 (((descend α A hA).over U).piece 1)) :=
  h.id_of_degreewiseIso (descendOverHom α U A hA hA')

end SheafOfModules.GradedAlgebra

namespace DCAG.SheafOfModules

open TopologicalSpace _root_.AlgebraicGeometry RingedSpaceModuleAdjunction
open _root_.SheafOfModules.GradedAlgebra

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)
  {R' : Sheaf ((Opens.grothendieckTopology X.carrier).over U) RingCat.{u}}
  (α : (structureSheafRing X).over U ⟶ R')
  [Presheaf.IsLocallySurjective ((Opens.grothendieckTopology X.carrier).over U) α.hom]
  (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U))
  (hA : ∀ (n : ℤ) (V : (Over U)ᵒᵖ) (b : ((structureSheafRing X).over U).obj.obj V),
    b ∈ RingHom.ker (α.hom.app V).hom → ∀ m : (A.piece n).val.obj V, b • m = 0)

include hA in
/-- If the descent of `A` on the open subspace `U` is the exterior algebra of its degree-one piece,
then so is the descent of `A` read on `U`. -/
theorem isExteriorAlgebra_id_sitePushforward_descend
    (h : IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.descend
        (openSubspaceRingHom U α) (openSubspaceGradedAlgebra U A)
        (smul_openSubspaceGradedAlgebra_eq_zero U α A hA))
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.descend (openSubspaceRingHom U α)
        (openSubspaceGradedAlgebra U A)
        (smul_openSubspaceGradedAlgebra_eq_zero U α A hA)).piece 1))) :
    IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.pushforward
        (𝟙 (openSubspaceRingSheaf U (R' := R')))
        (_root_.SheafOfModules.GradedAlgebra.descend α A hA))
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.pushforward
        (𝟙 (openSubspaceRingSheaf U (R' := R')))
        (_root_.SheafOfModules.GradedAlgebra.descend α A hA)).piece 1)) :=
  h.id_of_degreewiseIso (descendOpenSubspaceHom U α A hA)

include hA in
/-- If the descent of `A` on the open subspace `U` is the exterior algebra of its degree-one piece,
then so is the descent of `A` on the localized site. -/
theorem isExteriorAlgebra_id_descend_of_openSubspace
    (h : IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.descend
        (openSubspaceRingHom U α) (openSubspaceGradedAlgebra U A)
        (smul_openSubspaceGradedAlgebra_eq_zero U α A hA))
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.descend (openSubspaceRingHom U α)
        (openSubspaceGradedAlgebra U A)
        (smul_openSubspaceGradedAlgebra_eq_zero U α A hA)).piece 1))) :
    IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.descend α A hA)
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.descend α A hA).piece 1)) :=
  IsExteriorAlgebra.id_of_sitePushforward _
    (isExteriorAlgebra_id_sitePushforward_descend U α A hA h)

end DCAG.SheafOfModules

namespace DCAG.SheafOfModules

open TopologicalSpace _root_.AlgebraicGeometry RingedSpaceModuleAdjunction
open _root_.SheafOfModules.GradedAlgebra

variable {X : RingedSpace.{u, u}}
  {R' : Sheaf (Opens.grothendieckTopology X.carrier) RingCat.{u}} (α : structureSheafRing X ⟶ R')
  [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier) α.hom]
  (U : Opens X.carrier) (A : _root_.SheafOfModules.GradedAlgebra.{u, u} (structureSheafRing X))
  (hA : ∀ (n : ℤ) (W : (Opens X.carrier)ᵒᵖ) (b : (structureSheafRing X).obj.obj W),
    b ∈ RingHom.ker (α.hom.app W).hom → ∀ m : (A.piece n).val.obj W, b • m = 0)

include hA in
/-- If the descent of `A` on the open subspace `U` is the exterior algebra of its degree-one piece,
then so is the restriction to `U` of the descent of `A`. -/
theorem isExteriorAlgebra_id_over_descend_of_openSubspace
    (h : IsExteriorAlgebra (_root_.SheafOfModules.GradedAlgebra.descend
        (openSubspaceRingHom U (overRingHom α U))
        (openSubspaceGradedAlgebra U (A.over U))
        (smul_openSubspaceGradedAlgebra_eq_zero U (overRingHom α U) (A.over U)
          (smul_over_eq_zero α U A hA)))
      (𝟙 ((_root_.SheafOfModules.GradedAlgebra.descend
        (openSubspaceRingHom U (overRingHom α U))
        (openSubspaceGradedAlgebra U (A.over U))
        (smul_openSubspaceGradedAlgebra_eq_zero U (overRingHom α U) (A.over U)
          (smul_over_eq_zero α U A hA))).piece 1))) :
    IsExteriorAlgebra ((_root_.SheafOfModules.GradedAlgebra.descend α A hA).over U)
      (𝟙 (((_root_.SheafOfModules.GradedAlgebra.descend α A hA).over U).piece 1)) :=
  isExteriorAlgebra_id_over_descend α U A hA (smul_over_eq_zero α U A hA)
    (isExteriorAlgebra_id_descend_of_openSubspace U (overRingHom α U) (A.over U)
      (smul_over_eq_zero α U A hA) h)

end DCAG.SheafOfModules
