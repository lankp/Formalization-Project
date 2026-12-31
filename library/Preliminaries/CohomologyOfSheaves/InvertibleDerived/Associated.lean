/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedAssociated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.SheavesOfModules.FlatFinitePresentation
public import Preliminaries.CohomologyOfSheaves.InvertibleDerived.IdempotentSplitting
public import Preliminaries.ModulesOnSites.Sheaf.AssociatedSheafScalarNormalisation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.InvertibleRingSplitting
import Preliminaries.Categories.Adjunction.UnitRetract
import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.InvertibleRingKunneth
import Preliminaries.SheavesOfModules.AssociatedSheaf.FreeRetract

/-!
# The sheaf associated to a module over the global sections

Let $(Y, \mathcal O_Y)$ be a ringed space and $R = \Gamma(Y, \mathcal O_Y)$.  The functor $\mathcal
F$ from $R$-modules to $\mathcal O_Y$-modules that is left adjoint to global sections (Stacks 01BH)
commutes with multiplication by elements of $R$.  The unit and the counit of the adjunction are
isomorphisms at finite projective $R$-modules and at direct summands of finite free $\mathcal
O_Y$-modules.

## Main results

* `DCAG.Cohomology.InvertibleDerived.isIso_assocAdj_counit`: the counit at a direct summand of a
  finite free module.
* `DCAG.Cohomology.InvertibleDerived.isIso_assocAdj_unit`: the unit at a finite projective module.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal DCAG.AssociatedSheaf StrictlyPerfect

universe u

namespace DCAG.Cohomology.InvertibleDerived

variable (Y : RingedSpace.{u, u})

/-- The ring $\Gamma(Y, \mathcal O_Y)$. It is reducible, being a value of the structure sheaf. -/
abbrev GlobalRing : Type u := Y.presheaf.obj (op ⊤)

/-- The functor $\mathcal F$ from $R$-modules to $\mathcal O_Y$-modules. It is reducible, as a
special case of `DCAG.AssociatedSheaf.associatedSheafFunctor`. -/
abbrev assocF : ModuleCat.{u} (GlobalRing Y) ⥤ SheafOfModules.{u} (structureSheafRing Y) :=
  associatedSheafFunctor.{u, u} Y (RingHom.id (GlobalRing Y))

/-- The functor of global sections from $\mathcal O_Y$-modules to $R$-modules. It is reducible, as a
special case of `DCAG.AssociatedSheaf.globalSectionsFunctor`. -/
abbrev gammaF : SheafOfModules.{u} (structureSheafRing Y) ⥤ ModuleCat.{u} (GlobalRing Y) :=
  globalSectionsFunctor.{u, u} Y (RingHom.id (GlobalRing Y))

/-- $\mathcal F$ is left adjoint to global sections. It is reducible, as a special case of
`DCAG.AssociatedSheaf.associatedSheafAdjunction`. -/
abbrev assocAdj : assocF Y ⊣ gammaF Y :=
  associatedSheafAdjunction.{u, u} Y (RingHom.id (GlobalRing Y))

open DerivedCategory.Invertible in
/-- Global sections map multiplication by $s$ to multiplication by $s$. -/
theorem gammaF_map_smulHom (F : Mod Y.sheaf)
    (s : GlobalRing Y) :
    (gammaF Y).map (smulHom s F) = (scalarNatTrans s).app ((gammaF Y).obj F) := by
  ext y
  rfl

open DerivedCategory.Invertible in
/-- $\mathcal F$ maps multiplication by $r$ to multiplication by $r$. -/
theorem assocF_map_scalarNatTrans (N : ModuleCat.{u} (GlobalRing Y)) (r : GlobalRing Y) :
    (assocF Y).map ((scalarNatTrans r).app N) = smulHom r ((assocF Y).obj N) := by
  apply ((assocAdj Y).homEquiv N _).injective
  refine ((assocAdj Y).homEquiv_unit _ _ _).trans
    (Eq.trans ?_ ((assocAdj Y).homEquiv_unit _ _ _).symm)
  exact (((assocAdj Y).unit.naturality ((scalarNatTrans r).app N)).symm).trans
    ((scalarNatTrans_naturality r ((assocAdj Y).unit.app N)).trans
      (congrArg ((assocAdj Y).unit.app N ≫ ·) (gammaF_map_smulHom Y _ r).symm))

/-- A direct summand of a finite free $\mathcal O_Y$-module is the sheaf associated to its global
sections. -/
theorem isIso_assocAdj_counit (F : OXMod.{u, u} Y) (hF : IsDirectSummandOfFiniteFree F) :
    IsIso ((assocAdj Y).counit.app F) := by
  obtain ⟨n, ⟨ρ⟩⟩ := (isDirectSummandOfFiniteFree_iff_retract F).mp hF
  exact isIso_counit_of_retract_free Y (ULift.{u} (Fin n)) F
    (ρ.trans (Retract.ofIso (StrictlyPerfect.finiteFreeIsoFree Y n)))

/-- A complex of direct summands of finite free $\mathcal O_Y$-modules is the complex associated to
its complex of global sections. -/
def assocGammaIso (E : CochainComplex (OXMod.{u, u} Y) ℤ)
    (hE : ∀ i, IsDirectSummandOfFiniteFree (E.X i)) :
    ((assocF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (((gammaF Y).mapHomologicalComplex (ComplexShape.up ℤ)).obj E) ≅ E :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ haveI := isIso_assocAdj_counit Y (E.X i) (hE i)
      asIso ((assocAdj Y).counit.app (E.X i)))
    (fun i j _ ↦ ((assocAdj Y).counit.naturality (E.d i j)).symm)

/-- $N \to \Gamma(Y, \mathcal F(N))$ is an isomorphism for a finite projective $R$-module $N$. -/
theorem isIso_assocAdj_unit (N : ModuleCat.{u} (GlobalRing Y))
    [Module.Finite (GlobalRing Y) N] [Module.Projective (GlobalRing Y) N] :
    IsIso ((assocAdj Y).unit.app N) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective (GlobalRing Y) N
  let eL : (ULift.{u} (Fin n) →₀ GlobalRing Y) ≃ₗ[GlobalRing Y] (Fin n → GlobalRing Y) :=
    (Finsupp.linearEquivFunOnFinite (GlobalRing Y) (GlobalRing Y) (ULift.{u} (Fin n))).trans
      (LinearEquiv.funCongrLeft (GlobalRing Y) (GlobalRing Y) Equiv.ulift.symm)
  have := isIso_unit_free Y (ULift.{u} (Fin n))
  let ρ : Retract N ((ModuleCat.free (GlobalRing Y)).obj (ULift.{u} (Fin n))) :=
    ⟨ModuleCat.ofHom (eL.symm.toLinearMap ∘ₗ g), ModuleCat.ofHom (f ∘ₗ eL.toLinearMap), by
      refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)
      exact (congrArg f (eL.apply_symm_apply (g m))).trans (LinearMap.congr_fun hfg m)⟩
  exact (assocAdj Y).isIso_unit_app_of_retract ρ

end DCAG.Cohomology.InvertibleDerived

end
