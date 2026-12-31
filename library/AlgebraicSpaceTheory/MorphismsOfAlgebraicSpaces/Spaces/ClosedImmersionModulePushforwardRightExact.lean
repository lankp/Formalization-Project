/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModulePushforwardRightExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackAssoc
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeAlmostCocontinuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction

/-!
# Right exactness of the direct image of modules along a closed immersion

The direct image of modules along a closed immersion of algebraic spaces preserves finite colimits.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 04BD](https://stacks.math.columbia.edu/tag/04BD)
* [Stacks Project, Tag 04DX](https://stacks.math.columbia.edu/tag/04DX)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 03D1](https://stacks.math.columbia.edu/tag/03D1)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] isContinuous_smallBaseChange
attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-! ### Epimorphisms of modules -/

/-- A morphism of modules is an epimorphism if and only if the morphism of the underlying sheaves of
sets is. -/
theorem epi_iff_epi_moduleSheafFunctor_map (W : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS W.1 W.2} (alpha : M ⟶ N) :
    Epi alpha ↔
      Epi ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS W)).map alpha) := by
  rw [← Sheaf.isLocallySurjective_iff_epi,
    DCAG.SheafOfModules.EpiMono.epi_iff_isLocallySurjective alpha,
    Presheaf.isLocallySurjective_iff_whisker_forget]
  rfl

/-! ### Almost cocontinuous base change of charts -/

/-- If the base change of étale charts along `f` is almost cocontinuous, then the direct image of
sheaves of sets along it preserves epimorphisms. -/
theorem preservesEpimorphisms_sheafPushforward_smallBaseChange_of_isAlmostCocontinuous
    (f : Z ⟶ X) (hf : yoneda.relativelyRepresentable f.hom)
    (ha : IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)) :
    ((smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
      (SmallEtale.topology B S hS X.1)
      (SmallEtale.topology B S hS Z.1)).PreservesEpimorphisms where
  preserves {M N} alpha halpha := by
    have h1 : Sheaf.IsLocallySurjective alpha :=
      (Sheaf.isLocallySurjective_iff_epi alpha).2 halpha
    have h2 : Sheaf.IsLocallySurjective
        (((smallBaseChange B S hS f hf).sheafPushforwardContinuous (Type u)
          (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)).map alpha) :=
      Sheaf.isLocallySurjective_sheafPushforwardContinuous_map_of_isAlmostCocontinuous
        (A := Type u) _ _ _ ha h1
    infer_instance

/-- If the base change of étale charts along `f` is almost cocontinuous, then the direct image of
sheaves of sets on the small étale sites preserves epimorphisms. -/
theorem preservesEpimorphisms_smallEtaleDirectImage_of_isAlmostCocontinuous (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom)
    (ha : IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)) :
    (smallEtaleDirectImage B S hS f).PreservesEpimorphisms :=
  have := preservesEpimorphisms_sheafPushforward_smallBaseChange_of_isAlmostCocontinuous
    B S hS f hf ha
  Functor.PreservesEpimorphisms.of_iso (smallEtaleDirectImageIsoSheafPushforward B S hS f hf).symm

/-- If the base change of étale charts along `f` is almost cocontinuous, then the direct image of
modules preserves epimorphisms. -/
theorem preservesEpimorphisms_modulePushforward_of_isAlmostCocontinuous (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom)
    (ha : IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)) :
    (modulePushforward B S hS f).PreservesEpimorphisms where
  preserves {M N} alpha halpha := by
    have hdi := preservesEpimorphisms_smallEtaleDirectImage_of_isAlmostCocontinuous
      B S hS f hf ha
    have : Epi ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map alpha) :=
      (epi_iff_epi_moduleSheafFunctor_map B S hS Z alpha).1 halpha
    refine (epi_iff_epi_moduleSheafFunctor_map B S hS X
      ((modulePushforward B S hS f).map alpha)).2 ?_
    rw [moduleSheafFunctor_map_modulePushforward_map]
    exact hdi.preserves _

/-- If the base change of étale charts along `f` is almost cocontinuous, then the direct image of
modules preserves finite colimits. -/
theorem preservesFiniteColimits_modulePushforward_of_isAlmostCocontinuous (f : Z ⟶ X)
    (hf : yoneda.relativelyRepresentable f.hom)
    (ha : IsAlmostCocontinuous (smallBaseChange B S hS f hf)
      (SmallEtale.topology B S hS X.1) (SmallEtale.topology B S hS Z.1)) :
    PreservesFiniteColimits (modulePushforward B S hS f) := by
  have : (modulePushforward B S hS f).PreservesEpimorphisms :=
    preservesEpimorphisms_modulePushforward_of_isAlmostCocontinuous B S hS f hf ha
  exact DCAG.SheafOfModules.LocalCokernel.finiteColimits_of_finiteLimits_epi
    (modulePushforward B S hS f)

/-! ### Closed immersions -/

/-- The direct image of modules along a closed immersion of algebraic spaces preserves finite
colimits. -/
theorem preservesFiniteColimits_modulePushforward_of_isClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    PreservesFiniteColimits (modulePushforward B S hS i) :=
  preservesFiniteColimits_modulePushforward_of_isAlmostCocontinuous B S hS i hi.rep
    (smallBaseChange_isAlmostCocontinuous_of_isClosedImmersion B S hS i hi)

end AlgebraicGeometry.Space

end
