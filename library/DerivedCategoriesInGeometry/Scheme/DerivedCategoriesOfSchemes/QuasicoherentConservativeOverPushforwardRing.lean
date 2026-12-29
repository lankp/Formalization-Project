/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/QuasicoherentConservativeOverPushforwardRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.AffineQcohUnit.Unit
public import Mathlib.RingTheory.Flat.Localization
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.ConstructionsOfSchemes.QcohOverAlgebra.RestrictScalars
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.SheavesOfModules.Invertible
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPushforwardOverPushforwardRing
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.Geometry.RingedSpace.SheafedSpace
public import Preliminaries.SheavesOnSpaces.RingedSpace.FlatModulePullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ReflectsIsomorphismsAffineHom

/-!
# `Φ` and `Lg^*` are both conservative on the quasi-coherent derived categories

Let `f : X ⟶ S` be an affine morphism of schemes, `Φ : D(𝒪_X) ⥤ D(f_* 𝒪_X)` the functor of
[Stacks, Tag 0AVW] and `Lg^* : D(f_* 𝒪_X) ⥤ D(𝒪_X)` its left adjoint of
`StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/FlatOverPushforwardRing.lean`.  This file
proves that each of the two detects vanishing, and that `Φ` reflects isomorphisms, on objects
with quasi-coherent cohomology.

For `Φ` this is [Stacks, Tag 08I8] read over `f_* 𝒪_X`: restriction of scalars loses no
information, so the question is the same question for `Rf_*`
(`isZero_homologyFunctor_derivedPushforwardOverRing_iff`,
`isIso_derivedPushforwardOverRing_map_iff`), where it is answered by
`AlgebraicGeometry.AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom` and
`AlgebraicGeometry.AnyModel.isIso_of_isIso_derivedPushforward_map_of_isAffineHom`.

For `Lg^*` it is the abelian statement that `g^*` is conservative on quasi-coherent modules,
carried across `homologyDerivedPullbackOverRingIso`: `H^i(Lg^* M) ≅ g^*(H^i M)`, and a
quasi-coherent `f_* 𝒪_X`-module killed by `g^*` is killed by `g_* g^*`, which it is isomorphic
to by the unit of [Stacks, Tag 01SB].

## Main results

All in the namespace `DCAG.AlgebraicGeometry.DerivedAffinePushforward`.

* `isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom` and
  `isZero_derivedPushforwardOverRing_obj_iff_of_isAffineHom` — `Φ` detects vanishing on
  `D_QCoh(𝒪_X)`.

## Implementation notes

*What these do and do not buy for the equivalence clause of [Stacks, Tag 0AVW].*  They are the
two conservativity inputs the final assembly consumes, and they are not by themselves enough.
The adjunction identities make `Φ(ε_K)` a split epimorphism and `Lg^*(η_M)` a split
monomorphism, so each of "the unit is invertible" and "the counit is invertible" follows from
the other through conservativity — a circle.  Breaking it needs the cohomological input: a
natural isomorphism `H^i ∘ Φ ≅ g_* ∘ H^i` on `D_QCoh(𝒪_X)`, which is the vanishing of higher
direct images along an affine morphism ([Stacks, Tag 01XC]) together with the bounds of
[Stacks, Tag 08D5].  Conservativity cannot replace it: a split epimorphism in a distinguished
triangle exhibits `Φ` as a retract, not as fully faithful, and a retract is exactly what a
formal argument from the adjunction identities can give.

*The additivity of `g^*` is passed across a spelling seam.*  `g^*` is
`RingedSpaceModuleAdjunction.modulePullback (toPushforwardStructureSpace f)` and
`DCAG.AlgebraicGeometry.AffineQcohEquivalence.pullbackModules f` interchangeably — the two are
equal by `modulePullback_toPushforwardStructureSpace`, which holds by `rfl` — but instance search
does not cross the equality, so the additivity registered for the first spelling is handed to the
second by `inferInstanceAs`.

## References

* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 08I8](https://stacks.math.columbia.edu/tag/08I8)
* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohEquivalence

universe w u

namespace DCAG.AlgebraicGeometry.DerivedAffinePushforward

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-! ### `Φ` detects vanishing and reflects isomorphisms on `D_QCoh(𝒪_X)` -/

section Pushforward

variable [IsAffineHom f]
  [HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]

/-- **`H^i(Φ E)` vanishes exactly when `H^i(E)` does**, for `E` with quasi-coherent cohomology:
restriction of scalars turns the question into the same question for `Rf_*`, where it is the
vanishing criterion for an affine morphism. -/
theorem isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom
    (E : DerivedCategory (SheafOfModules.{u} X.ringCatSheaf))
    (hcoh : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u} X.ringCatSheaf) i).obj E).IsQuasicoherent) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) i).obj
        ((derivedPushforwardOverRing.{w} f).obj E)) ↔
      IsZero ((DerivedCategory.homologyFunctor (SheafOfModules.{u} X.ringCatSheaf) i).obj E) :=
  (isZero_homologyFunctor_derivedPushforwardOverRing_iff.{w} f E i).trans
    (AlgebraicGeometry.AnyModel.isZero_homologyFunctor_derivedPushforward_iff_of_isAffineHom.{w}
      f E hcoh i)

end Pushforward

end DCAG.AlgebraicGeometry.DerivedAffinePushforward

end
