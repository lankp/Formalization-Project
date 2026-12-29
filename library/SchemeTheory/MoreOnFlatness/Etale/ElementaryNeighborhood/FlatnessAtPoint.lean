/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/ElementaryNeighborhood/FlatnessAtPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.RingTheory.FiniteType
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
public import SchemeTheory.MoreOnFlatness.Etale.ElementaryNeighborhoodFlatness
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood

/-!
# Flatness at a point spreads after an elementary étale base change

Let `f : X ⟶ S` be locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite
type, and let `x : X` be a point at which `F` is flat over `S`. Stacks Tag 05KT produces an
elementary étale neighbourhood `(S', s')` of `(S, f x)` and an open subscheme
`V ⊆ X ×_S Spec 𝒪_{S', s'}` containing the unique point over `x` on which the pullback of `F` is
flat over `Spec 𝒪_{S', s'}`.

This is Stacks Tag 05I5 with the finite presentation hypothesis on `f` weakened to finite type,
at the cost of dropping the finite presentation conclusion on the pullback of `F`.

## Implementation notes

The statement follows from `AlgebraicGeometry.existsElementaryEtaleNeighborhoodFlatOver`, which
states Tag 05KT with the unique point over `x` recorded as the singleton fibre of
`pullback.fst`.

The local scheme at the distinguished point of the étale neighbourhood is represented by
`Spec (S'.presheaf.stalk s')` with structure map `S'.fromSpecStalk s'`, and the open subscheme by
an open subset of the categorical pullback. The point over `x` and its uniqueness are part of the
produced data.

The affine base change assertion of Stacks Tag 02KG enters as
`AlgebraicGeometry.affinePushforwardBaseChangeIso`, which reads
`DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_baseChangeNatTrans_of_isAffineHom` as an
isomorphism.

## References

* [Stacks Project, Tag 05KT](https://stacks.math.columbia.edu/tag/05KT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ElementaryEtaleFlatness

open AlgebraicGeometry

universe u

/-- The affine base-change isomorphism `g^* f_* F ≅ f'_* (g')^* F` of Stacks Tag 02KG, under the
name used by the consumers of this file: this is
`AlgebraicGeometry.affinePushforwardBaseChangeIso`. -/
def affineBaseChangeIso {X' X S' S : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ S'}
    {f : X ⟶ S} {g : S' ⟶ S} (hw : IsPullback g' f' f g) [IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] :
    (Scheme.Modules.pullback g).obj ((Scheme.Modules.pushforward f).obj F) ≅
      (Scheme.Modules.pushforward f').obj ((Scheme.Modules.pullback g').obj F) :=
  affinePushforwardBaseChangeIso hw F

end AlgebraicGeometry.ElementaryEtaleFlatness

end
