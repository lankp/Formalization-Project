/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersionCohomology/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.DerivedCategories.ClosedImmersionCohomology.DerivedCollapse
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.Relative

/-!
# Cohomology of the direct image along a closed immersion

Let `i : Z ⟶ X` be a closed immersion of schemes and `G` a sheaf of modules on `Z`.  Then `Hⁿ(Z, G)
≅ Hⁿ(X, i_* G)` as modules over `Γ(X, ⊤)`, which acts on the left hand side through `i.appTop : Γ(X,
⊤) ⟶ Γ(Z, ⊤)`.

## Main results

* `DCAG.Cohomology.ClosedImmersion.rightAcyclic_moduleGlobalSections_pushforward_injective`: the
  direct image of an injective module along a morphism of schemes is acyclic for the global
  sections.
* `DCAG.Cohomology.ClosedImmersion.closedImmersionCohomologyIso`: the isomorphism, natural in `G`.
* `DCAG.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward`: the isomorphism for one `G`.

## References

* [Stacks Project, Tag 01EX](https://stacks.math.columbia.edu/tag/01EX)
* [Stacks Project, Tag 015M](https://stacks.math.columbia.edu/tag/015M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped AlgebraicGeometry

namespace DCAG.Cohomology.ClosedImmersion

open _root_.AlgebraicGeometry (moduleGlobalSections)
open DCAG.Cohomology.AffineBase

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {Z X : AlgebraicGeometry.Scheme.{u}} (i : Z ⟶ X)

/-- **Stacks 01EX.** The direct image of an injective sheaf of modules along a morphism of schemes
is acyclic for the global sections. -/
theorem rightAcyclic_moduleGlobalSections_pushforward_injective
    (I : Z.Modules) (hI : Injective I) :
    (moduleGlobalSections X).rightAcyclic
      ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj I) :=
  @DCAG.Cohomology.PushforwardAcyclic.pushforward_injective_rightAcyclic _ _
    (asRingedSpaceHom i) I hI ⊤

/-- For a closed immersion `i : Z ⟶ X` and a sheaf of modules `G` on `Z`, the natural isomorphism
`Hⁿ(Z, G) ≅ Hⁿ(X, i_* G)` of modules over `Γ(X, ⊤)`. -/
noncomputable def closedImmersionCohomologyIso
    [AlgebraicGeometry.IsClosedImmersion i] (n : ℕ) :
    (moduleGlobalSections Z).rightDerived n ⋙ ModuleCat.restrictScalars i.appTop.hom ≅
      AlgebraicGeometry.Scheme.Modules.pushforward i ⋙ (moduleGlobalSections X).rightDerived n :=
  let R := ModuleCat.restrictScalars.{u} i.appTop.hom
  have _ : R.Additive := ⟨by intros; rfl⟩
  have _ : PreservesFiniteLimits R := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have _ : PreservesFiniteColimits R := ⟨fun _ _ _ => ⟨fun {_} => inferInstance⟩⟩
  have _ : R.PreservesHomology := Functor.preservesHomologyOfExact R
  DCAG.Cohomology.ModuleComparison.rightDerivedCompIso (moduleGlobalSections Z) R
      (AlgebraicGeometry.Scheme.Modules.pushforward i ⋙ moduleGlobalSections X)
      (sectionsRestrictionIsoTop i) n ≪≫
    DCAG.Cohomology.AcyclicCollapse.rightDerivedCompIsoOfAcyclic
      (AlgebraicGeometry.Scheme.Modules.pushforward i) (moduleGlobalSections X)
      (rightAcyclic_moduleGlobalSections_pushforward_injective i) n

/-- For a closed immersion `i : Z ⟶ X` and a sheaf of modules `G` on `Z`, the isomorphism `Hⁿ(X, i_*
G) ≅ Hⁿ(Z, G)` of modules over `Γ(X, ⊤)`. -/
noncomputable def cohomologyObjIsoPushforward
    [AlgebraicGeometry.IsClosedImmersion i] (G : Z.Modules) (n : ℕ) :
    ((moduleGlobalSections X).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward i).obj G) ≅
      (ModuleCat.restrictScalars i.appTop.hom).obj
        (((moduleGlobalSections Z).rightDerived n).obj G) :=
  ((closedImmersionCohomologyIso i n).app G).symm

end DCAG.Cohomology.ClosedImmersion

end
