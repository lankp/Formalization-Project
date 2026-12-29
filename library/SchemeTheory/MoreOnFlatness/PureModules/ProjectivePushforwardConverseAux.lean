/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/PureModules/ProjectivePushforwardConverseAux.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeLocality.GlobalSectionsAffineCase
public import SchemeTheory.Divisors.RelativeAssassinTwo.AffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.Etale.FpqcDescentApplication.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MoreOnFlatness.PureModules.PurityCriterionLimits
public import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.LocallyProjectiveCover
public import SchemeTheory.PropertiesOfSchemes.LocallyProjectivePullback
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.RelativeAssassin.Defs

/-!
# Auxiliary bridges for the converse of Tag 05MD

The converse half of Tag 05MD — that relative purity of a finitely presented flat module makes
its direct image locally projective — is assembled from a ring-theoretic core and a geometric
chart. Joining the two needs a handful of translations between spellings that are equal but not
syntactically so, and those translations are collected here so that the main argument reads as
mathematics.

Three concern the ring core. `IsAssociatedPrimeStacks` annihilates the *span* of an element
while `Module.relativeAssassin` annihilates the element, and the contraction of a prime is
written `Ideal.under` on one side and `PrimeSpectrum.comap` on the other; the two are reconciled
by `Module.mem_relativeAssassin_of_isAssociatedPrimeStacks` and
`isAssociatedPrimeStacks_congr_ideal`.

The rest concern the geometry. Sections of a direct image over an open `V` are by definition the
sections of the module over `q ⁻¹ᵁ V`, with scalars restricted along `q.app V`; the relative
assassin of sections is instead phrased with `q.appLE`, and the two ring maps agree. Finally a
section of an étale morphism is an open immersion, which is what makes the étale lift into a
fibre product — `AlgebraicGeometry.etale_pullback_lift_of_etale`, imported from
`SchemeTheory.MoreOnFlatness.PureModules.PurityCriterionLimits` — available to
the chart argument.

## Main results

* `AlgebraicGeometry.isLocallyProjective_pushforward_of_projective_sections`: the affine case.

## References

* [Stacks Project, Tag 05MD](https://stacks.math.columbia.edu/tag/05MD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct AlgebraicGeometry

universe u v w

/-! ### The associated-prime bridges -/

namespace AlgebraicGeometry

/-! ### Sections of a direct image -/

/-- On an affine base, projectivity of the global sections of a quasi-coherent module over an
affine morphism makes its direct image locally projective. -/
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

/-! ### Sections of étale morphisms -/

/-- The pullback of a quasi-coherent module along a morphism of schemes is quasi-coherent. -/
theorem isQuasicoherent_pullback_obj {A B : Scheme.{u}} (u : A ⟶ B) (G : B.Modules)
    [G.IsQuasicoherent] : ((Scheme.Modules.pullback u).obj G).IsQuasicoherent :=
  @SheafOfModules.modulePullback_isQuasicoherent A.toRingedSpace B.toRingedSpace
    u.toLRSHom.toShHom G (show G.IsQuasicoherent from inferInstance)

end AlgebraicGeometry

end
