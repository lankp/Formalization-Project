/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/GlobalFunctionsColimitSiteSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GlobalFunctionsColimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineLineFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentToLimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.LimitDerivedHom
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.Perfect.Limits
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas

/-!
# Global functions on a limit of algebraic spaces, under a smallness hypothesis

Stacks 07SI for the structure sheaf, in the strictly functorial form
`AlgebraicGeometry.Space.DescentSituation.IsGlobalFunctionsColimit`, under the hypotheses
`AlgebraicGeometry.Space.IsSiteSmall` and `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`.

## Main results

In the namespace `AlgebraicGeometry.Space`:

* `DescentSituation.exists_transition_eq_of_projection_eq_of_siteContainsBaseChangeLimits`
* `DescentSituation.exists_stage_globalFunctionsMap_eq_of_siteContainsBaseChangeLimits`
* `DescentSituation.isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry.Space

/-! ### Chart restriction against pullback of global functions -/

namespace DescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {I : Type v} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : DescentSituation B S hS hZ I)

/-! ### The separation clause, via morphisms to the affine line -/

section Wiring

variable {B : BigFppfSite.{u}} {I : Type u}
  {S : Scheme.{u}} {hS : B.Contains S} {hZ : B.Contains (⊤_ Scheme.{u})}
  [Preorder I] [IsDirected I (· ≤ ·)] (D : DescentSituation B S hS hZ I)

/-- **The separation clause of Stacks 07SI for the structure sheaf, under the chapter's standing
convention.** Two global regular functions on a stage with the same image on the limit already
agree at a later stage. This is
`AlgebraicGeometry.Space.DescentSituation.exists_transition_eq_of_projection_eq` with the
smallness of the system replaced by the convention of Section 70.2 (tag 07SD),
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. -/
theorem exists_transition_eq_of_projection_eq_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (i : I) (s s' : globalFunctions' B S hS (D.stage i).obj)
    (h : globalFunctionsMap B S hS (D.projection i) s
      = globalFunctionsMap B S hS (D.projection i) s') :
    ∃ (j : I) (hij : i ≤ j),
      globalFunctionsMap B S hS (D.transition hij) s
        = globalFunctionsMap B S hS (D.transition hij) s' := by
  have : Nonempty I := ⟨D.base⟩
  have hlim : D.limitCone.π.app (op i) ≫
        (globalFunctionsHomEquiv B S hS (D.stage i) s).hom
      = D.limitCone.π.app (op i) ≫
        (globalFunctionsHomEquiv B S hS (D.stage i) s').hom := by
    have e : D.projection i ≫ globalFunctionsHomEquiv B S hS (D.stage i) s
        = D.projection i ≫ globalFunctionsHomEquiv B S hS (D.stage i) s' := by
      rw [← globalFunctionsHomEquiv_natural, ← globalFunctionsHomEquiv_natural, h]
    exact congrArg (fun f : D.limitSpace ⟶ affineLineSpace B S hS => f.hom) e
  obtain ⟨k, a, hka⟩ :=
    exists_stage_eq_of_relativelyLimitPreserving_of_siteContainsBaseChangeLimits B S hS hZ
    D.system D.limitCone D.isLimit hconv
    (fun m => D.algebraicSpace m.unop) (fun m => D.quasiCompact m.unop)
    (fun m => D.quasiSeparated m.unop) (fun {_ _} g => D.transition_affine g)
    D.limitAlgebraicSpace (affineLineSpace B S hS).property
    (isAlgebraicSpace_terminal B S hS) (terminal.from _)
    (isLocallyOfFinitePresentation_affineLineSpace B S hS) (op i)
    (globalFunctionsHomEquiv B S hS (D.stage i) s).hom
    (globalFunctionsHomEquiv B S hS (D.stage i) s').hom hlim (terminal.hom_ext _ _)
  refine ⟨k.unop, leOfHom a.unop, ?_⟩
  apply (globalFunctionsHomEquiv B S hS (D.stage k.unop)).injective
  rw [globalFunctionsHomEquiv_natural, globalFunctionsHomEquiv_natural]
  apply CategoryTheory.ObjectProperty.hom_ext
  have hmap : D.system.map a = D.system.map (homOfLE (leOfHom a.unop)).op :=
    congrArg D.system.map (Subsingleton.elim _ _)
  change D.system.map (homOfLE (leOfHom a.unop)).op ≫
        (globalFunctionsHomEquiv B S hS (D.stage i) s).hom
      = D.system.map (homOfLE (leOfHom a.unop)).op ≫
        (globalFunctionsHomEquiv B S hS (D.stage i) s').hom
  rw [← hmap]
  exact hka

/-- **The surjectivity clause of Stacks 07SI for the structure sheaf, under the chapter's
standing convention.** Every global regular function on the limit is the pullback of one from a
stage. This is `AlgebraicGeometry.Space.DescentSituation.exists_stage_globalFunctionsMap_eq` with
the smallness of the system replaced by
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`. -/
theorem exists_stage_globalFunctionsMap_eq_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system)
    (t : globalFunctions' B S hS D.limitSpace.obj) :
    ∃ (j : I) (s : globalFunctions' B S hS (D.stage j).obj),
      globalFunctionsMap B S hS (D.projection j) s = t := by
  have : Nonempty I := ⟨D.base⟩
  obtain ⟨j, g, k, a, a', h₁, -⟩ :=
    exists_stage_map_of_relativelyLimitPreserving_of_siteContainsBaseChangeLimits B S hS hZ
    D.system D.limitCone D.isLimit hconv
    (fun m => D.algebraicSpace m.unop) (fun m => D.quasiCompact m.unop)
    (fun m => D.quasiSeparated m.unop) (fun {_ _} q => D.transition_affine q)
    D.limitAlgebraicSpace (affineLineSpace B S hS).property
    (isAlgebraicSpace_terminal B S hS) (terminal.from _)
    (isLocallyOfFinitePresentation_affineLineSpace B S hS)
    (globalFunctionsHomEquiv B S hS D.limitSpace t).hom (op D.base)
    (terminal.from _) (terminal.hom_ext _ _)
  refine ⟨k.unop, (globalFunctionsHomEquiv B S hS (D.stage k.unop)).symm
    (ObjectProperty.homMk (D.system.map a ≫ g)), ?_⟩
  apply (globalFunctionsHomEquiv B S hS D.limitSpace).injective
  rw [globalFunctionsHomEquiv_natural, Equiv.apply_symm_apply]
  apply CategoryTheory.ObjectProperty.hom_ext
  exact h₁

/-- **Stacks 07SI for the structure sheaf, under the chapter's standing convention**: the ring of
global regular functions of the limit of a descent situation is the filtered colimit of the
rings of global regular functions of the stages.

The source asks nothing of the index; it works under the convention of Section 70.2 (tag 07SD)
that every ring considered has its spectrum in the big fppf site, which for this system is
`AlgebraicGeometry.Space.SiteContainsBaseChangeLimits` — the limits of the affine charts of the
system lie in the site. That convention is what is assumed here, and it is strictly weaker than
the smallness hypothesis of
`AlgebraicGeometry.Space.DescentSituation.isGlobalFunctionsColimit_of_isSiteSmall`
(`AlgebraicGeometry.Space.IsSiteSmall.siteContainsBaseChangeLimits`).

Some such hypothesis is needed. Over a field `k`, let `F` be an extension field of cardinality at
least the cutoff of the site, and index the stages by the finite subsets of `F`, the stage at a
subset being the spectrum of the subfield it generates. The limit of the system in the site is
the empty space, because a nonempty object of the site has a ring of global functions too small
to receive `F`; its ring of global functions is zero, while the colimit of the stage rings is
`F`. Here the ring considered, `F`, has no spectrum in the site, so the convention fails. -/
theorem isGlobalFunctionsColimit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D.system) :
    D.IsGlobalFunctionsColimit :=
  D.isGlobalFunctionsColimit_iff.mpr
    ⟨D.exists_stage_globalFunctionsMap_eq_of_siteContainsBaseChangeLimits hconv,
      D.exists_transition_eq_of_projection_eq_of_siteContainsBaseChangeLimits hconv⟩

end Wiring

end DescentSituation

end AlgebraicGeometry.Space

end
