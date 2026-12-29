/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/QuasicoherentEquivalenceOverPushforwardRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Equivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasicoherentConservativeOverPushforwardRing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardBounds
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# `Φ` is an equivalence `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)`

Let `f : X ⟶ S` be an affine morphism of schemes, let
`g : (X, 𝒪_X) ⟶ (S, f_* 𝒪_X)` be the morphism of ringed spaces of
`StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/RingedSpaceOverPushforwardRing.lean` and let
`Φ = Rg_* : D(𝒪_X) ⥤ D(f_* 𝒪_X)` be the functor of [Stacks, Tag 0AVW].  This file carries out
the second half of the source's proof of that tag: the unit and the counit of the adjunction
`Lg^* ⊣ Φ` are invertible on the subcategories of objects with quasi-coherent cohomology, so `Φ`
restricts to an **equivalence** `D_QCoh(𝒪_X) ⥤ D_QCoh(f_* 𝒪_X)` with quasi-inverse `Lg^*`.

The first half — that `g` is flat, that `g^*` is exact, the adjunction `Lg^* ⊣ Φ` and that `Lg^*`
preserves `D_QCoh` — is
`StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/FlatOverPushforwardRing.lean`.

## The argument

*The unit on complexes of quasi-coherent modules.*  The derived unit at an object represented by
a complex `N` of `f_* 𝒪_X`-modules factors, by
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackPushforwardAdjunction_unit_fac`,
through the degreewise unit of `g^* ⊣ g_*` at `N` and the comparison `g_*(g^*N) ⟶ Rg_*(g^*N)`.
When `N` is degreewise quasi-coherent all three correcting maps are invertible: the degreewise
unit by [Stacks, Tag 01SB], the comparison of the derived pullback because `g^*` is exact, and the
comparison of the derived pushforward by [Stacks, Tag 0G9N] for an affine morphism over `f_* 𝒪_X`
(`isIso_derivedPushforwardOverRingUnit_app_of_isAffineHom`), `g^*N` being degreewise quasi-coherent
by [Stacks, Tag 01BG].

*The counit on a single quasi-coherent sheaf.*  A quasi-coherent `𝒪_X`-module `M` is `g^*` of the
quasi-coherent `f_* 𝒪_X`-module `g_*M`, by the invertible counit of [Stacks, Tag 01SB]; and the
unit being invertible at `(g_*M)[0]` makes the counit invertible at `Lg^*((g_*M)[0]) ≅ M[0]`.

*The counit on bounded below objects.*  `CategoryTheory.NatTrans.isIso_app_of_isGE`: both `𝟭` and
`Lg^* ⋙ Φ` are exact, commute with the shift and preserve `D^{≥ n}` — the latter because `Lg^*` is
degreewise and `Φ` is a right adjoint of a functor preserving `D^{≤ n}`.

*The counit on all of `D_QCoh(𝒪_X)`.*  Fix a degree `j` and truncate at `-n ≤ j`.  The truncation
map is invertible on `H^j`; the counit at the truncation is invertible by the previous step; and
`Φ` of the truncation map is invertible on `H^j`, because `Rf_*` of it is — part (2) of
[Stacks, Tag 08D4] for an affine morphism — and restriction of scalars along `𝒪_S ⟶ f_* 𝒪_X`
reflects isomorphisms.  Applying `H^j ∘ Lg^* = g^* ∘ H^j` and reading the naturality square of the
counit gives the claim in degree `j`.

*The unit on all of `D_QCoh(f_* 𝒪_X)`, and the equivalence.*  By the triangle identity `Lg^*` of
the unit at `M` is invertible, which degreewise says that `g^*H^j` of it is; and `g^*` reflects
isomorphisms between quasi-coherent modules, because the unit of [Stacks, Tag 01SB] is invertible
there.  `Φ` is then fully faithful on `D_QCoh(𝒪_X)` ([Stacks, Tag 0D7R]) and essentially
surjective by the invertible unit, hence an equivalence.

## Main definitions

All in the namespace `DCAG.AlgebraicGeometry.DerivedAffinePushforward`.

## Implementation notes

*The model of the derived categories is pinned from `isGE_derivedPushforwardOverRing_obj` on.*
Two inputs are available only at `CategoryTheory.HasDerivedCategory.standard`: part (2) of
[Stacks, Tag 08D4] for an affine morphism
(`AlgebraicGeometry.isIso_homologyFunctor_map_derivedPushforward_truncGEπ`), and the exactness of
the derived pullback along a morphism of ringed spaces together with its commutation with the
shift (`DCAG.Cohomology.KFlatDerivedPullback.derivedPullback_commShift` and
`derivedPullback_isTriangulated`).  The statements that use them are therefore read there as well,
by `attribute [local instance 10000] HasDerivedCategory.standard` — at priority `10000` because
the import closure contains the locally small instance `SheafOfModules.hasDerivedCategory`, which
instance search would otherwise prefer.  Everything before that section is stated at an arbitrary
chosen model.

*Why `derivedQuasicoherentPushforwardAtModel` is not
`AlgebraicGeometry.derivedQuasicoherentPushforward`.*  The latter is the same lift of `Rf_*` with
the model fixed at the locally small one, and `HasDerivedCategory` carries the localized category
as data, so it cannot appear beside the equivalence clause, which is pinned to the standard model.
The definition below is that functor with the model as a binder; the two agree at the locally
small model.

*Instance search does not cross the two spellings of `𝒪_X`.*
`AlgebraicGeometry.Scheme.ringCatSheaf` is a `TopCat.Sheaf` and
`DCAG.Cohomology.SpectralLimit.SheafedSpaceLimit.structureSheafRing` of the same space is a
`CategoryTheory.Sheaf` for the induced topology; the two are equal by `rfl`, but a goal mentioning
the first is not type-correct at `implicit` transparency against the second, so synthesis of an
instance registered for `derivedPullback g` fails against `derivedPullbackOverRing f` with a type
mismatch rather than with a missing instance.  The three instances that must cross — exactness, the
commutation with the shift, and the preservation of zero morphisms — are therefore supplied by
`inferInstanceAs` written at the ringed-space spelling.

## References

* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 01BG](https://stacks.math.columbia.edu/tag/01BG)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
* [Stacks Project, Tag 08D4](https://stacks.math.columbia.edu/tag/08D4)
* [Stacks Project, Tag 0D7R](https://stacks.math.columbia.edu/tag/0D7R)
* [Stacks Project, Tag 0G9N](https://stacks.math.columbia.edu/tag/0G9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe w u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### The zero module and single complexes over `f_* 𝒪_X` -/

/-- A zero module over `f_* 𝒪_X` is quasi-coherent: the free module on the empty index set is a
zero object and is quasi-coherent. -/
theorem containsZero_isQuasicoherent_pushforwardRing :
    (SheafOfModules.isQuasicoherent (pushforwardRing f.base X.ringCatSheaf)).ContainsZero := by
  refine ⟨SheafOfModules.free (R := pushforwardRing f.base X.ringCatSheaf) (PEmpty : Type u),
    ?_, inferInstance⟩
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ (fun n ↦ n.elim)

end DCAG.AlgebraicGeometry.DerivedAffinePushforward

end
