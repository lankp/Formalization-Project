/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/ReflexiveEquivalence/StalkDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import SchemeTheory.CohomologyOfSchemes.CoherentAbelian.HigherDirectImage
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.CommutativeAlgebra.Category.Ring.Epi.Basic
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# Stalks of the restriction to an open subscheme

## Main definitions

* `restrictStalkHom`: the map from the stalk of the restriction of a module along an open immersion
  `j` at `w` to the stalk at `j w`.

## Main results

* `restrictStalkHom_smul`: it is semilinear over the map of local rings.

## References

* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Tag 0AVU](https://stacks.math.columbia.edu/tag/0AVU)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
* [Stacks Project, Tag 01Y2](https://stacks.math.columbia.edu/tag/01Y2)
* [Stacks Project, Tag 0E9I](https://stacks.math.columbia.edu/tag/0E9I)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveEquivalence

variable {X : Scheme.{u}}

/-! ### Stalks of a restricted module -/

/-- The comparison `(F|_W)_w ⟶ F_{j w}` of stalks along an open immersion `j : W ⟶ X`. -/
noncomputable def restrictStalkHom {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) :
    (F.restrict j).presheaf.stalk w ⟶ F.presheaf.stalk (j w) :=
  (Scheme.Modules.restrictStalkNatIso j w).hom.app F

/-- The comparison of stalks along an open immersion on germs. -/
theorem restrictStalkHom_germ {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j] (F : X.Modules)
    {w : W} {T : W.Opens} (hT : w ∈ T) (t : Γ(F.restrict j, T)) :
    restrictStalkHom j F w ((F.restrict j).presheaf.germ T w hT t) =
      F.presheaf.germ (j ''ᵁ T) (j w) ⟨w, hT, rfl⟩ ((F.restrictAppIso j T).hom t) :=
  congrArg (fun z : Γ(F.restrict j, T) ⟶ F.presheaf.stalk (j w) ↦ z t)
    (Scheme.Modules.germ_restrictStalkNatIso_hom_app j w F hT)

/-- The comparison of stalks along an open immersion is semilinear over the stalk map of that
immersion. -/
theorem restrictStalkHom_smul {W : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j]
    (F : X.Modules) (w : W) (a : X.presheaf.stalk (j w))
    (m : (F.restrict j).presheaf.stalk w) :
    restrictStalkHom j F w ((j.stalkMap w).hom a • m) = a • restrictStalkHom j F w m := by
  let G := F.restrict j
  obtain ⟨V, hV, r, rfl⟩ := X.presheaf.exists_germ_eq a
  obtain ⟨T₀, hT₀, t₀, rfl⟩ := G.presheaf.exists_germ_eq m
  let T : W.Opens := T₀ ⊓ j ⁻¹ᵁ V
  have hT : w ∈ T := ⟨hT₀, hV⟩
  have hTV : T ≤ j ⁻¹ᵁ V := inf_le_right
  have hJV : j ''ᵁ T ≤ V := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  let r' : Γ(W, T) := W.presheaf.map (homOfLE hTV).op (j.app V r)
  let t : Γ(G, T) := G.presheaf.map (homOfLE inf_le_left).op t₀
  have hr : (j.stalkMap w).hom (X.presheaf.germ V (j w) hV r) = W.presheaf.germ T w hT r' :=
    (Scheme.Hom.germ_stalkMap_apply j V w hV r).trans
      (W.presheaf.germ_res_apply (homOfLE hTV) w hT (j.app V r)).symm
  have hsection : (F.restrictAppIso j T).hom (r' • t) =
      X.presheaf.map (homOfLE hJV).op r • (F.restrictAppIso j T).hom t := by
    rw [← show (j.appIso T).inv r' = X.presheaf.map (homOfLE hJV).op r from
      congrArg (fun z : Γ(X, V) ⟶ Γ(X, j ''ᵁ T) ↦ z r) (Scheme.Hom.appLE_appIso_inv j hTV)]
    exact Scheme.Modules.smul_restrictAppIso_hom_apply j F T r' t
  rw [hr, ← G.presheaf.germ_res_apply (homOfLE (inf_le_left : T ≤ T₀)) w hT t₀,
    ← X.presheaf.germ_res_apply (homOfLE hJV) (j w) ⟨w, hT, rfl⟩ r, restrictStalkHom_germ j F hT t]
  refine (congrArg (restrictStalkHom j F w)
    (PresheafOfModules.germ_smul G.val w T hT r' t).symm).trans ?_
  exact (restrictStalkHom_germ j F hT (r' • t)).trans ((congrArg _ hsection).trans
    (PresheafOfModules.germ_smul F.val (j w) _ _ _ _))

end DCAG.AlgebraicGeometry.ReflexiveEquivalence

end
