/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/TwistedEulerFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Quot.TwistedEulerCharacteristic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyUniverseLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeBLinear
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.BaseChangePushforwardTensorIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated

/-!
# The twisted Euler characteristic is constant along morphisms of `Coh_{X/B}`

Let `f : X ⟶ B` be a morphism of algebraic spaces of finite presentation, `L` an invertible
`𝒪_X`-module and `m : (T, 𝓕) ⟶ (T', 𝓕')` a morphism of `Coh_{X/B}` lying over `h : T ⟶ T'`.  For
every point `t ∈ T` and every `n ∈ ℤ`,

`χ(X_t, 𝓕_t ⊗ L_t^{⊗ n}) = χ(X_{h(t)}, 𝓕'_{h(t)} ⊗ L_{h(t)}^{⊗ n})`.

## References

* [Stacks Project, Tag 0DNF](https://stacks.math.columbia.edu/tag/0DNF)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TensorProduct DCAG.Cohomology.SiteModules
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The ring map of a morphism to a scheme, through the identity chart -/

section GlobalSections

/-- The identity chart of the algebraic space of a scheme `V`, the chart presenting it as the
scheme `V`. -/
def schemeSpaceSelfChart (V : BigFppfOver B S hS) :
    SmallEtale B S hS ((schemeSpaceFunctor B S hS).obj V).1 :=
  selfChart B S hS V

/-- The identity chart of the algebraic space of a scheme presents it as a scheme. -/
instance isIso_schemeSpaceSelfChart_hom (V : BigFppfOver B S hS) :
    IsIso (schemeSpaceSelfChart V).obj.hom :=
  inferInstanceAs (IsIso (𝟙 (yoneda.obj V)))

/-- The scheme of the identity chart of the algebraic space of a scheme `V` is `V`, so it is
affine when `V` is. -/
instance isAffine_chartScheme_schemeSpaceSelfChart (V : BigFppfOver B S hS)
    [h : IsAffine ((BigFppfOver.toScheme B S hS).obj V)] :
    IsAffine (chartScheme (schemeSpaceSelfChart V)) :=
  h

end GlobalSections

end AlgebraicGeometry.Space

end
