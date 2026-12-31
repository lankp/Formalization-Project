/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ProjectivePushforwardCriterion.lean and
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ProjectivePushforwardConverseAux.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.ModulesOnSites.Sheaf.SheafHomPrecomposition
public import Preliminaries.ModulesOnSites.Sheaf.ULiftUnit
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.MoreOnFlatness.FlatteningFunctor.LocallyProjectivePurity

/-!
# Purity and local projectivity of the direct image

Let `f : X ⟶ S` be an affine morphism of finite type and `ℱ` a quasi-coherent module of
finite type on `X`.

## Main results

* `AlgebraicGeometry.isPureRelative_of_isLocallyProjective_pushforward`: if `f_* ℱ` is locally
  projective, then `ℱ` is pure relative to `S`.
* `AlgebraicGeometry.isLocallyProjective_pushforward_of_projective_sections`: if `S` is affine and
  the module of global sections of `ℱ` is projective over the functions of `S`, then `f_* ℱ` is
  locally projective.

## References

* [Stacks Project, Tag 05MD](https://stacks.math.columbia.edu/tag/05MD)
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- Let `q : Y ⟶ T` be an affine morphism to an affine scheme.  If the global sections of a
quasi-coherent module `G` on `Y` are projective over the functions of `T`, then the direct image of
`G` is locally projective. -/
theorem isLocallyProjective_pushforward_of_projective_sections {Y T : Scheme.{u}} [IsAffine T]
    (q : Y ⟶ T) [IsAffineHom q] (G : Y.Modules) [G.IsQuasicoherent]
    (hproj : letI : Module Γ(T, ⊤) Γ(G, ⊤) := Module.compHom Γ(G, ⊤) q.appTop.hom
      Module.Projective Γ(T, ⊤) Γ(G, ⊤)) :
    Scheme.Modules.IsLocallyProjective ((Scheme.Modules.pushforward q).obj G) := by
  let : Module Γ(T, ⊤) Γ(G, ⊤) := Module.compHom Γ(G, ⊤) q.appTop.hom
  refine (isLocallyProjective_iff_exists_affineOpen_cover _).2
    ⟨PUnit, fun _ => ⊤, TopologicalSpace.IsOpenCover.mk (by simp),
      fun _ => isAffineOpen_top _, fun _ => ?_⟩
  change Module.Projective Γ(T, ⊤) Γ(G, ⊤)
  exact hproj

/-- Let `f : X ⟶ S` be affine and of finite type.  A quasi-coherent module of finite type on `X`
with locally projective direct image is pure relative to `S`. -/
@[stacks 05MD "the implication from local projectivity of the direct image to relative purity,
in the scheme form", sga "3 VIB 6.9" "6.9 a)"]
theorem isPureRelative_of_isLocallyProjective_pushforward
    {X S : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] [LocallyOfFiniteType f] [QuasiCompact f]
    (F : X.Modules) [F.IsFiniteType] [F.IsQuasicoherent]
    (hF : Scheme.Modules.IsLocallyProjective ((Scheme.Modules.pushforward f).obj F)) :
    IsPureRelative f F :=
  fun s D _ _ => isUniversallyPureRelative_of_pushforward_isLocallyProjective f F hF s D

end AlgebraicGeometry
