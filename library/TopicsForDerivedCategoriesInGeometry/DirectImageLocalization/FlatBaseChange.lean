/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeIsomorphisms
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.StructureUnitAffine

/-!
# Flat base change of derived direct images, and of the unit

Let `f : Y ⟶ X` be a quasi-compact and quasi-separated morphism and `g : X' ⟶ X` a morphism of
algebraic spaces, one of them flat, with projections `p : Y ×_X X' ⟶ X'` and `q : Y ×_X X' ⟶ Y`.
The base change morphism `β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is AxiomMath's
`AlgebraicGeometry.Space.smallEtaleDerivedModuleBaseChangeMap`, the adjoint of `Lq^*` of the counit
of `f`.  It is natural in `E`, an isomorphism for `E ∈ D_qc(Y)`, and compatible with the units of
`f` and `p`.  Hence the condition `𝒪_X ≅ Rf_* 𝒪_Y` is stable under flat base change.

## Main results

* `DCAG.DirectImageLocalization.baseChangeMap_naturality`,
  `DCAG.DirectImageLocalization.isIso_baseChangeMap`: naturality, and flat base change.
* `DCAG.DirectImageLocalization.pull_map_unit_comp_baseChangeMap`,
  `DCAG.DirectImageLocalization.structureUnit_snd_eq`: the units.
* `DCAG.DirectImageLocalization.isProperHom_snd_and_isNoetherianSpace`,
  `DCAG.DirectImageLocalization.IsStructureUnitIso.pullback_snd`: proper morphisms, and the
  condition on the unit.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 2.11.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A7 and 08IR.

## Tags

flat base change, derived direct image, unit, proper morphism
-/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y X' : AlgebraicSpaces B S hS} (f : Y ⟶ X) (g : X' ⟶ X)

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the first assertion: the base change
morphism `β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is natural in `E ∈ D(Y)`.  The morphism is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap`, the adjoint of the composite of the comparison
`Lp^* Lg^* ≅ Lq^* Lf^*` and `Lq^*` of the counit of `f`
(`smallEtaleDerivedModuleBaseChangeMap_adjoint`).  No condition on `f` and `g` is needed.

Source statement: "The morphisms $\beta_E$ are natural in $E \in D(Y)$." -/
@[paper Lan26m "lem:preliminaries-flat-base-change-iso" "(naturality)"]
theorem baseChangeMap_naturality {E E' : D B S hS Y} (a : E ⟶ E') :
    (pull g).map ((push f).map a) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E' =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E ≫
        (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map a) :=
  smallEtaleDerivedModuleBaseChangeMap_naturality B S hS f g _ _ pullback.condition a

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (1), the second assertion: if `f` is
quasi-compact and quasi-separated and `f` or `g` is flat, then the base change morphism
`β_E : Lg^* Rf_* E ⟶ Rp_* Lq^* E` is an isomorphism for `E ∈ D_qc(Y)` ([Stacks, Tag 08IR],
AxiomMath's `isIso_smallEtaleDerivedBaseChangeMap_of_isFlat` and
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`).

Source statement: "Moreover, $\beta_E$ is an isomorphism for every
$E \in D_{\operatorname{qc}}(Y)$." -/
@[paper Lan26m "lem:preliminaries-flat-base-change-iso" "(isomorphism)"]
theorem isIso_baseChangeMap (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (h : IsFlatHom f ∨ IsFlatHom g) {E : D B S hS Y}
    (hE : Dqc Y E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
      pullback.condition E) :=
  h.elim
    (fun hf ↦ isIso_smallEtaleDerivedBaseChangeMap_of_isFlat
      (IsPullback.of_hasPullback f g) hqc hqs hf E hE)
    (fun hg ↦ BaseChange.flatBaseChangePulled B S hS (IsPullback.of_hasPullback f g) hqc hqs hg
      E hE)

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2): for the units `η` of `f` and `η'` of
`p`, and the isomorphism `c_M : Lp^* Lg^* M ≅ Lq^* Lf^* M`, the composite of `Lg^*(η_M)` and
`β_{Lf^* M}` is that of `η'_{Lg^* M}` and `Rp_*(c_M)`.  No condition on `f` and `g` is needed.

Source statement: "Denote by $\eta$ and $\eta^\prime$ the units of the adjunctions for $f$ and $p$.
For every $M \in D(X)$, we have \begin{displaymath}
\beta_{\mathbf{L}f^\ast M} \circ \mathbf{L}g^\ast(\eta_M) =
\mathbf{R}p_\ast(c_M) \circ \eta^\prime_{\mathbf{L}g^\ast M}. \end{displaymath}" -/
@[paper Lan26m "lem:preliminaries-flat-base-change-unit" "(units)"]
theorem pull_map_unit_comp_baseChangeMap (M : D B S hS X) :
    (pull g).map ((pullPushAdj f).unit.app M) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition ((pull f).obj M) =
      (pullPushAdj (pullback.snd f g)).unit.app ((pull g).obj M) ≫
        (push (pullback.snd f g)).map
          (((smallEtaleDerivedModulePullbackCompIso B S hS (pullback.snd f g) g).hom ≫
            (smallEtaleDerivedModulePullbackSquareIso B S hS f g (pullback.snd f g)
              (pullback.fst f g) pullback.condition).inv).app M) :=
  unit_baseChangeMap (pullPushAdj f) (pullPushAdj (pullback.snd f g)) _ _ M

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (2), the last assertion: the unit
`𝒪_{X'} ⟶ Rp_* 𝒪_{Y ×_X X'}` is the composite of `Lg^*` of the unit `𝒪_X ⟶ Rf_* 𝒪_Y` with
`β_{𝒪_Y}`, where `Lg^* 𝒪_X` and `Lq^* 𝒪_Y` are identified with the structure sheaves.

Source statement: "In particular, the unit
$\mathcal{O}_{X^\prime} \to \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$ of $p$ is the
composite of $\mathbf{L}g^\ast(\eta_{\mathcal{O}_X})$ with $\beta_{\mathcal{O}_Y}$." -/
@[paper Lan26m "lem:preliminaries-flat-base-change-unit" "(structure sheaves)"]
theorem structureUnit_snd_eq :
    structureUnit (pullback.snd f g) =
      (pullStructureIso g).inv ≫ (pull g).map (structureUnit f) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition (structureObj Y) ≫
        (push (pullback.snd f g)).map (pullStructureIso (pullback.fst f g)).hom :=
  ((Iso.inv_comp_eq _).2 (structureUnit_baseChange (f := f) (g := g) pullback.condition)).symm

variable {f g}

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the first assertion: the projection
`p : Y ×_X X' ⟶ X'` is a proper morphism of Noetherian algebraic spaces if `f` is proper and `X'` is
Noetherian.  That `X` and `Y` are Noetherian and that `g` is flat is not needed.

Source statement: "Suppose that $f$ is a proper morphism of Noetherian algebraic spaces, $X^\prime$
is a Noetherian algebraic space, and $g$ is flat. Then $p$ is a proper morphism of Noetherian
algebraic spaces." -/
@[paper Lan26m "lem:preliminaries-flat-base-change-proper" "(proper)"]
theorem isProperHom_snd_and_isNoetherianSpace (hf : IsProperHom f) (hX' : IsNoetherianSpace X') :
    IsProperHom (pullback.snd f g) ∧ IsNoetherianSpace (pullback f g) :=
  ⟨BaseChange.isProperHom_snd hf,
    BaseChange.isNoetherianSpace_of_isProperHom _ hX' (BaseChange.isProperHom_snd hf)⟩

/-- **Lemma 2.11** (`lem:preliminaries-flat-base-change`), (3), the second assertion: if `f` is
proper with `𝒪_X ≅ Rf_* 𝒪_Y` and `g` is flat, then `p : Y ×_X X' ⟶ X'` satisfies
`𝒪_{X'} ≅ Rp_* 𝒪_{Y ×_X X'}`.

Source statement: "Moreover, if $f$ satisfies $\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$,
then $p$ satisfies
$\mathcal{O}_{X^\prime} \cong \mathbf{R}p_\ast\mathcal{O}_{Y \times_X X^\prime}$." -/
@[paper Lan26m "lem:preliminaries-flat-base-change-proper" "(unit)"]
theorem IsStructureUnitIso.pullback_snd (h : IsStructureUnitIso f) (hf : IsProperHom f)
    (hg : IsFlatHom g) : IsStructureUnitIso (pullback.snd f g) := by
  have : IsIso (structureUnit f) := h
  have := isIso_baseChangeMap f g (isQuasiCompact_of_isProper hf)
    (isQuasiSeparated_of_isProper hf) (.inr hg) (E := structureObj Y) (Dqc_structureObj Y)
  rw [IsStructureUnitIso, structureUnit_snd_eq]
  infer_instance

end DCAG.DirectImageLocalization
