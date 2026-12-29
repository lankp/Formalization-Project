/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/FlatFiniteTypeNeighborhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.FiniteType
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.Descent.FpqcQuasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.AmplePowers.ModuleStalk
public import SchemeTheory.Descent.Finiteness.PushforwardFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.LocalCohomology.CoherentPushforwardCriteria.ClosedImmersionCoherence
public import Mathlib.Algebra.Algebra.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import SchemeTheory.MoreOnMorphisms.FiniteSingletonFibre
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.PullbackFlatness
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.Quasicoherent
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.MorphismsOfSchemes.Flat.IsoTransport
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic

/-!
# Flatness near a point of a finite type module over a morphism of finite type

Let `f : X ⟶ S` be locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite
type, and let `x` be a point at which `F` is flat over `S`. Then there is an elementary étale
neighbourhood `(S', s')` of `(S, f x)` and an open `V ⊆ X ×_S Spec 𝒪_{S', s'}` containing the
unique point over `x` on which the pullback of `F` is flat over `𝒪_{S', s'}`.

## Main definitions

* `AlgebraicGeometry.affinePushforwardBaseChangeIso` is the affine base-change isomorphism
  `g^* f_* F ≅ f'_* (g')^* F`.

## Implementation notes

For an elementary étale neighbourhood the uniqueness of the point of `X ×_S Spec 𝒪_{S', s'}` over
`x` is `AlgebraicGeometry.EtaleNeighborhood.preimage_fst_eq_singleton_of_apply_eq`.

Affine space over an affine open `U ⊆ S` is `Spec Γ(S, U)[x_1, …, x_n]`, and its structure
morphism to `S` is `Spec` of the inclusion of coefficients followed by
`AlgebraicGeometry.IsAffineOpen.fromSpec`, landing in `S` rather than in `U`.

## References

* [Stacks Project, Tag 05KT](https://stacks.math.columbia.edu/tag/05KT)
* [Stacks Project, Tag 05I5](https://stacks.math.columbia.edu/tag/05I5)
* [Stacks Project, Tag 05M9](https://stacks.math.columbia.edu/tag/05M9)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 05B8](https://stacks.math.columbia.edu/tag/05B8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- **The affine base-change isomorphism.** For a cartesian square whose right-hand morphism `f` is
affine and a quasi-coherent module `F` on its source, the canonical comparison
`g^* f_* F ⟶ f'_* (g')^* F` is an isomorphism. -/
def affinePushforwardBaseChangeIso {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (hw : IsPullback g' f' f g) [IsAffineHom f] (F : X.Modules)
    [F.IsQuasicoherent] :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj F) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F) :=
  haveI := DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom
    hw F
  asIso ((DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans hw.w).app F)

end AlgebraicGeometry

end
