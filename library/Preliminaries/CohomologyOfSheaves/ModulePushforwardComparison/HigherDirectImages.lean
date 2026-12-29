/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ModulePushforwardComparison/HigherDirectImages.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# Higher direct images of a sheaf of modules and of its underlying abelian sheaf

Let `f : X ⟶ Y` be a morphism of ringed spaces.  A sheaf of `𝒪_X`-modules has higher direct
images computed in two ways: push forward in sheaves of modules and derive there, forgetting
the module structure only at the end, or forget the coefficient sheaf to a sheaf of abelian
groups first and derive the pushforward of abelian sheaves.  This is Stacks Tag 01F1 part (2);
part (1), the comparison for sections over an open subset, is
`DCAG.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso`.

## Implementation notes

Write `T = SheafOfModules.toSheaf (structureSheafRing X)`,
`S = SheafOfModules.toSheaf (structureSheafRing Y)`, `E = modulePushforward f` and `A` for the
pushforward of abelian sheaves along `opensMap f`. Part (2) of the tag asks for
`E.rightDerived n ⋙ S ≅ T ⋙ A.rightDerived n`.  It factors as

`E.rightDerived n ⋙ S ≅ (E ⋙ S).rightDerived n = (T ⋙ A).rightDerived n ≅ T ⋙ A.rightDerived n`.

The first isomorphism is `rightDerivedCompIso` of part (1) — an exact functor commutes with
right derived functors — applied to the exact forgetful functor `S`; the middle equality is
`modulePushforwardCompToSheafIso`.

The third isomorphism is the statement that `T` commutes with deriving `A`.  It is *not* an
instance of Tag 03FD (`ModuleSheafCohomology.moduleSheafCohomologyIsoUnderlying`): the δ-functor
engine proving 03FD realizes its comparison through `Ext` groups, so
`ModuleSheafCohomology.represented_succ_comparison` requires the functor being derived to be
`AddCommGrpCat`-valued and corepresentable, whereas `A` is valued in a category of sheaves.  It
is obtained instead from Stacks 015M, `Functor.isIso_iff_rightAcyclic_obj_injective`: the
canonical comparison `R(A ∘ T) ⟶ RA ∘ RT` of bounded below derived functors is invertible
exactly when `T` carries injective objects to `A`-acyclic ones, and `RT` is `T` itself because
`T` is exact (`DCAG.Cohomology.HigherDirectImage.isIso_rightDerivedFunctorPlusUnit`).

The acyclicity input is the content proved here.  Tag 03FD *is* used, but only for its
vanishing consequence: it identifies `Hⁿ(U, T I)` with the cohomology of `I` computed in sheaves
of modules, which vanishes in positive degree on an injective object, so `T I` is acyclic for
sections over every open subset.  Stacks 05T8 (`Functor.le_rightAcyclic`) then upgrades this to
acyclicity for `A`, the adapted class being `sectionsAcyclic`, the abelian sheaves acyclic for
all the sections functors: it is closed under quotients by Stacks 015D, and the abelian
pushforward of a short exact sequence of such sheaves stays short exact because it is
sectionwise the sequence of sections over the inverse image, hence epi on underlying presheaves,
and sheafification preserves epimorphisms.  Only the existence form of 03FD is needed, since
only a vanishing is extracted from it.

In degree zero the comparison is defined to be the canonical one coming from left exactness of
the two pushforwards, which is what makes `rightDerived_modulePushforward_forget_iso_zero` hold
by construction.

The cocycle characterization of the comparison is
`DCAG.Cohomology.ModuleComparison.rightDerivedSectionsForgetIso_cocycles`.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Cohomology.ModulePushforwardComparison

/-! ### Exactness of the forgetful functor to abelian sheaves -/

section ToSheafExact

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})

/-- The forgetful functor from sheaves of `R`-modules to sheaves of abelian groups preserves
finite colimits: both categories compute colimits by sheafifying the colimit of the underlying
presheaves, and `toSheaf` commutes with that.  Concretely, sheafification of presheaves of
modules is a left adjoint, hence preserves all colimits, the counit of its adjunction with the
forgetful functor is an isomorphism, and `sheafificationCompToSheaf` identifies sheafification
followed by `toSheaf` with a composite of two colimit-preserving functors. -/
noncomputable instance toSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{u} R) := by
  let sheafification := PresheafOfModules.sheafification (𝟙 R.obj)
  let adjunction := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let counitIso := asIso adjunction.counit
  have composite : PreservesFiniteColimits (sheafification ⋙ SheafOfModules.toSheaf R) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  let _ : PreservesColimitsOfSize.{0, 0} sheafification :=
    adjunction.leftAdjoint_preservesColimits
  refine ⟨fun {index} _ _ => ⟨fun {diagram} => ?_⟩⟩
  let forgetful := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have comparison : (diagram ⋙ forgetful) ⋙ sheafification ≅ diagram :=
    NatIso.ofComponents (fun point => counitIso.app (diagram.obj point)) fun map =>
      counitIso.hom.naturality (diagram.map map)
  have : PreservesColimit (diagram ⋙ forgetful)
      (sheafification ⋙ SheafOfModules.toSheaf R) :=
    (composite.preservesFiniteColimits index).preservesColimit
  have : PreservesColimit ((diagram ⋙ forgetful) ⋙ sheafification)
      (SheafOfModules.toSheaf R) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves sheafification (colimit.isColimit (diagram ⋙ forgetful)))
      (isColimitOfPreserves (sheafification ⋙ SheafOfModules.toSheaf R)
        (colimit.isColimit (diagram ⋙ forgetful)))
  exact preservesColimit_of_iso_diagram _ comparison

end ToSheafExact

/-! ### The two pushforward functors -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- Pushforward of abelian sheaves along the map of sites underlying a morphism of ringed
spaces is additive: it is given by precomposition of the underlying presheaf with
`(opensMap f).op`, so addition of morphisms is unchanged. -/
instance abelianPushforward_additive :
    ((opensMap f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier)).Additive where
  map_add := by intros; rfl

/-! ### Acyclicity of the underlying abelian sheaf of an injective sheaf of modules -/

section Acyclicity

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- The adjunction `f^{-1} ⊣ f_*` between the categories of abelian sheaves on `Y` and on `X`
attached to the continuous map of sites underlying a morphism of ringed spaces. -/
noncomputable def abelianPushforwardAdjunction :
    (opensMap f).sheafPullback AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y.carrier) (Opens.grothendieckTopology X.carrier) ⊣
      (opensMap f).sheafPushforwardContinuous AddCommGrpCat.{u}
        (Opens.grothendieckTopology Y.carrier) (Opens.grothendieckTopology X.carrier) :=
  (opensMap f).sheafAdjunctionContinuous AddCommGrpCat.{u} _ _

/-- The abelian pushforward is left exact: it is a right adjoint. -/
noncomputable instance abelianPushforward_preservesFiniteLimits :
    PreservesFiniteLimits ((opensMap f).sheafPushforwardContinuous AddCommGrpCat.{u}
      (Opens.grothendieckTopology Y.carrier)
      (Opens.grothendieckTopology X.carrier)) := by
  have := (abelianPushforwardAdjunction f).rightAdjoint_preservesLimits
  infer_instance

/-! ### Stacks 01F1, part (2) -/

/-- Pushforward of sheaves of modules along a morphism of ringed spaces is left exact: it is a
right adjoint. -/
noncomputable instance modulePushforward_preservesFiniteLimits :
    PreservesFiniteLimits (modulePushforward f) := by
  have := modulePushforward_isRightAdjoint f
  infer_instance

end Acyclicity

end DCAG.Cohomology.ModulePushforwardComparison

end
