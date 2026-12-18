/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.ComparisonMaps
import
    StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PseudoCoherent.DerivedPullbackCompositionAgree
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.CohomologyBaseChangeIso
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedTorIndependentBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleProjectionFormulaIso

/-!
# Base change and the projection formula over algebraic spaces

AxiomMath's composition isomorphism of derived pullbacks (Stacks 0D6D), flat and Tor independent
base change (Stacks 0A1K, 08IR) and the projection formula (Stacks 08IN) for algebraic spaces,
stated with the library's spelling of the maps involved: `moduleCompIso` and
`projectionFormulaMap` (`FourierMukai/BaseChange/ComparisonMaps.lean`), and the base change map
`smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E` written out by its body
`Stacks.CategoryTheory.BaseChange.map …`.  Each statement is AxiomMath's, up to unfolding those
definitions.  These lemmas exist only because the second tier holds copies of AxiomMath's maps
(`FourierMukai/BaseChange/ComparisonMaps.lean`), and go with those copies.

## Main results

* `moduleCompIso_eq_smallEtaleDerivedPullbackCompIsoOfTwoIso`: Stacks 0D6D, the two spellings of
  the composition isomorphism agree.
* `isIso_baseChange_map_of_isFlat`: Stacks 0A1K, flat base change for a flat pushed morphism.
* `isIso_baseChange_map_of_torIndependent`: Stacks 08IR, Tor independent base change.
* `isIso_projectionFormulaMap`: Stacks 08IN, the projection formula.

## References

* Stacks Project, Tags 0D6D, 0A1K, 08IR, 08IN.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0D6D**, the two spellings agree: for `f : X ⟶ Y` and `g : Y ⟶ Z`, the composition
isomorphism `moduleCompIso f g : L f^* ∘ L g^* ≅ L (f ≫ g)^*` is AxiomMath's
`smallEtaleDerivedPullbackCompIsoOfTwoIso`.  AxiomMath:
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`. -/
theorem moduleCompIso_eq_smallEtaleDerivedPullbackCompIsoOfTwoIso
    {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z) :
    moduleCompIso f g = smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g :=
  smallEtaleDerivedModulePullbackCompIso_eq B S hS f g

/-- **Stacks 0A1K** (flat base change, the pushed morphism flat): for a cartesian square
`g' ≫ f = f' ≫ g` of algebraic spaces with `f` flat, quasi-compact and quasi-separated, the base
change map `Lg^* Rf_* E ⟶ Rf'_* L(g')^* E` is an isomorphism for `E ∈ D_qc(X)`.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isFlat`. -/
theorem isIso_baseChange_map_of_isFlat {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hfl : IsFlat B S hS f.hom) (E : D B S hS X) (hE : Dqc X E) :
    IsIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w))
      E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_isFlat sq hfqc hfqs hfl E hE

/-- **Stacks 08IR** (Tor independent base change): for a cartesian square `g' ≫ f = f' ≫ g` with
`f : X ⟶ Y` quasi-compact and quasi-separated and `X`, `Y'` Tor independent over `Y`, the base
change map `Lg^* Rf_* E ⟶ Rf'_* L(g')^* E` is an isomorphism for every `E ∈ D_qc(X)`.
AxiomMath: `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`. -/
theorem isIso_baseChange_map_of_torIndependent {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y}
    {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom) (E : D B S hS X) (hE : Dqc X E) :
    IsIso (Stacks.CategoryTheory.BaseChange.map (pullPushAdj f) (pullPushAdj f')
      (moduleCompIso f' g) (moduleCompIso g' f ≪≫ eqToIso (congrArg (fun f ↦ pull f) sq.w))
      E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq hfqc hfqs hTor E hE

/-- **Stacks 08IN** (the projection formula): for `f : X ⟶ Y` quasi-compact and
quasi-separated, `E ∈ D_qc(X)` and `K ∈ D_qc(Y)`, the projection map
`Rf_* E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^* K)` is an isomorphism.  AxiomMath:
`AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMap`. -/
theorem isIso_projectionFormulaMap {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : D B S hS X) (hE : Dqc X E) (K : D B S hS Y) (hK : Dqc Y K) :
    IsIso (projectionFormulaMap f E K) :=
  isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE K hK

end RelativeFM.Spaces.BaseChange
