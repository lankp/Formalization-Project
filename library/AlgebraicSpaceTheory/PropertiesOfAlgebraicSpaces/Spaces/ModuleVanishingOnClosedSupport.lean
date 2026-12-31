/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleVanishingOnClosedSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOfSheaves.Sheaves.ClosedImmersion.AbelianCohomology
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.AbelianExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.Basic
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection

/-!
# Grothendieck vanishing for a sheaf supported on a closed subset

A sheaf whose stalks vanish off a closed subset `S`, Noetherian of dimension at most `d`, has no
cohomology in degrees above `d` (Stacks 02UZ).

## Main results

* `subsingleton_sheafH_of_forall_stalk_isZero_of_isClosedEmbedding` and
  `subsingleton_sheafH_of_forall_stalk_isZero`: the vanishing for abelian sheaves, for a closed
  embedding onto the subset and for the subset itself.
* `isZero_hgroup_top_of_forall_stalk_isZero`: the vanishing for a sheaf of modules over a sheaf of
  rings on a topological space.
* `isZero_rightDerived_moduleGlobalSections_of_forall_stalk_isZero`: the vanishing for modules on a
  scheme.

## References

* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 01AX](https://stacks.math.columbia.edu/tag/01AX)
* [Stacks Project, Tag 02UV](https://stacks.math.columbia.edu/tag/02UV)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 02V7](https://stacks.math.columbia.edu/tag/02V7)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open DCAG.Cohomology.AffineBase

universe u

namespace DCAG.CohomologyVanishing

attribute [local instance] HasDerivedCategory.standard

noncomputable section

/-! ### Abelian sheaves -/

/-- Let `i : Z ⟶ X` be a closed embedding of topological spaces with `Z` Noetherian of dimension at
most `d`, and let `G` be a sheaf of abelian groups on `X` whose stalks vanish outside the image of
`i`. Then `Hᵖ(X, G) = 0` for `p > d` (Stacks 02UZ). -/
theorem subsingleton_sheafH_of_forall_stalk_isZero_of_isClosedEmbedding
    {Z X : Type u} [TopologicalSpace Z] [TopologicalSpace X] [NoetherianSpace Z]
    (i : Z → X) (hi : IsClosedEmbedding i) {d p : ℕ}
    (hdim : topologicalKrullDim Z ≤ (d : WithBot ℕ∞)) (hp : d < p)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hG : ∀ x : X, x ∉ Set.range i → IsZero (TopCat.Presheaf.stalk (X := TopCat.of X) G.obj x)) :
    Subsingleton (Sheaf.H.{u} G p) := by
  obtain ⟨A, ⟨e⟩⟩ :=
    (DCAG.ClosedImmersion.essImage_closedInclusionPushforward_iff_forall_stalk_isZero
      (Z := TopCat.of Z) (X := TopCat.of X) (TopCat.ofHom ⟨i, hi.continuous⟩) hi G).2 hG
  have hA : IsZero ((Sheaf.functorH (Opens.grothendieckTopology Z) p).obj A) :=
    AddCommGrpCat.isZero_iff_subsingleton.2
      (subsingleton_sheafCohomology_of_noetherianSpace_of_dim_le hdim hp A)
  have h0 : IsZero ((Sheaf.functorH (Opens.grothendieckTopology X) p).obj G) :=
    IsZero.of_iso hA
      (((Sheaf.functorH (Opens.grothendieckTopology X) p).mapIso e).symm.trans
        ((DCAG.ClosedImmersion.cohomologyPushforwardIso
          (Z := TopCat.of Z) (X := TopCat.of X) (TopCat.ofHom ⟨i, hi.continuous⟩) hi p).app A).symm)
  rw [← Sheaf.functorH_obj_coe]
  exact AddCommGrpCat.subsingleton_of_isZero h0

/-- Let `S` be a closed subset of a topological space `X`, Noetherian of dimension at most `d`, and
let `G` be a sheaf of abelian groups on `X` whose stalks vanish outside `S`. Then `Hᵖ(X, G) = 0` for
`p > d` (Stacks 02UZ). -/
theorem subsingleton_sheafH_of_forall_stalk_isZero {X : Type u} [TopologicalSpace X]
    (S : Set X) (hS : IsClosed S) [NoetherianSpace S] {d p : ℕ}
    (hdim : topologicalKrullDim S ≤ (d : WithBot ℕ∞)) (hp : d < p)
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})
    (hG : ∀ x : X, x ∉ S → IsZero (TopCat.Presheaf.stalk (X := TopCat.of X) G.obj x)) :
    Subsingleton (Sheaf.H.{u} G p) :=
  subsingleton_sheafH_of_forall_stalk_isZero_of_isClosedEmbedding Subtype.val
    hS.isClosedEmbedding_subtypeVal hdim hp G
    fun x hx ↦ hG x fun hxS ↦ hx ⟨⟨x, hxS⟩, rfl⟩

/-! ### Sheaves of modules -/

/-- Let `R` be a sheaf of rings on a topological space `X`, let `S ⊆ X` be closed, Noetherian and of
dimension at most `d`, and let `F` be a sheaf of `R`-modules whose stalks vanish outside `S`. Then
`Hᵖ(X, F) = 0` for `p > d` (Stacks 02UZ). -/
theorem isZero_hgroup_top_of_forall_stalk_isZero {X : Type u} [TopologicalSpace X]
    (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [EnoughInjectives (SheafOfModules.{u} R)]
    [HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    [HasInjectiveResolutions (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]
    (S : Set X) (hS : IsClosed S) [NoetherianSpace S] {d p : ℕ}
    (hdim : topologicalKrullDim S ≤ (d : WithBot ℕ∞)) (hp : d < p)
    (F : SheafOfModules.{u} R)
    (hF : ∀ x : X, x ∉ S → IsZero (TopCat.Presheaf.stalk (X := TopCat.of X) F.val.presheaf x)) :
    IsZero (Hgroup R ⊤ p F) :=
  (DCAG.Cohomology.ModuleComparison.isZero_hgroupTop_iff_subsingleton_sheafH R p F).2
    (subsingleton_sheafH_of_forall_stalk_isZero S hS hdim hp
      ((SheafOfModules.toSheaf.{u} R).obj F) hF)

/-- Let `S` be a closed subset of a scheme `X`, Noetherian of dimension at most `d`, and let `F` be
a sheaf of modules on `X` whose stalks vanish outside `S`. Then the `p`-th right derived functor of
global sections vanishes at `F` for `p > d` (Stacks 02UZ). -/
theorem isZero_rightDerived_moduleGlobalSections_of_forall_stalk_isZero
    (X : Scheme.{u}) (S : Set (X : Type u)) (hS : IsClosed S) [NoetherianSpace S] {d p : ℕ}
    (hdim : topologicalKrullDim S ≤ (d : WithBot ℕ∞)) (hp : d < p) (F : X.Modules)
    (hF : ∀ x : (X : Type u), x ∉ S →
      IsZero (TopCat.Presheaf.stalk (X := X.toTopCat) F.val.presheaf x)) :
    IsZero (((moduleGlobalSections X).rightDerived p).obj F) :=
  (DCAG.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      X.ringCatSheaf ⊤ p F).2
    (isZero_hgroup_top_of_forall_stalk_isZero X.ringCatSheaf S hS hdim hp F hF)

end

end DCAG.CohomologyVanishing
