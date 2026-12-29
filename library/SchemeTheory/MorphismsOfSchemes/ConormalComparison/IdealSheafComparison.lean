/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/IdealSheafComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Factorization
public import SchemeTheory.MorphismsOfSchemes.IdealSheafRestrict.Basic

/-!
# The conormal sheaf is the pullback of the ideal sheaf of any closed factorization

The conormal sheaf of an immersion `i : Z ⟶ X` is defined from the *canonical* closed
factorization `i.liftCoborder : Z ⟶ i.coborderRange`: it is the module pullback along that
morphism of its ideal sheaf. This file proves that *every* closed-immersion factorization of
`i` through an open subscheme computes the same sheaf, canonically:

`conormalSheaf i ≅ (i')^* I(i')` whenever `i' ≫ U.ι = i` with `i'` a closed immersion.

## Main definitions

* `DCAG.Conormal.conormalSheaf`: the conormal sheaf of an immersion, the module pullback
  along `i.liftCoborder` of the ideal sheaf of `i.liftCoborder`.
* `DCAG.Conormal.pullbackIdealSheafCompIso`: for an arbitrary morphism `k` followed by an
  open immersion `j`, the pullback along `k ≫ j` of the ideal sheaf of `k ≫ j` is the
  pullback along `k` of the ideal sheaf of `k`.
* `DCAG.Conormal.pullbackIdealSheafIsoOfCompEq`: the same, with the composite presented as
  a separately named morphism together with the equation identifying it.
* `DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf`: **the comparison**, part (1) of
  [Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3).
* `DCAG.Conormal.conormalQuotientMap`: the canonical map from the ideal sheaf of a closed
  factorization to the pushforward of the conormal sheaf. [Stacks, Tag 01R3] supplies its
  body; the comparison isomorphism was the only ingredient it lacked.

## Route

Two inputs, both already in the library, and one composition.

* `DCAG.Conormal.le_coborderRange_of_comp_eq` and
  `DCAG.Conormal.comp_homOfLE_eq_liftCoborder`: the open `U` through which `i` factors is
  contained in `i.coborderRange`, and the factorizing morphism followed by the induced open
  immersion `AlgebraicGeometry.Scheme.homOfLE` is `i.liftCoborder` on the nose. So the
  canonical factorization *is* the given one followed by an open immersion.
* `DCAG.PullbackPseudofunctor.modulePullbackCompIso`: the module pullback along a
  composite is the composite of the module pullbacks.
* `DCAG.IdealSheafRestrict.pullbackIdealSheafIso`: the pullback along an open immersion `j`
  of the ideal sheaf of `k ≫ j` is the ideal sheaf of `k`.

Writing `L = i.liftCoborder`, `j` for the open immersion and `k = i'`, the chain is

`L^* I(L) = (k ≫ j)^* I(k ≫ j) ≅ k^* (j^* I(k ≫ j)) ≅ k^* I(k)`,

the first step by pseudofunctoriality and the second by functoriality of `k^*` applied to the
restriction isomorphism.

## Vocabulary

Tag 01R2's `conormalSheaf` is `DCAG.Conormal.conormalSheaf`
(the same body as that abbreviation, with our name for the ideal sheaf).

Tag 01C2's `idealSheaf` is `DCAG.ClosedImmersion.idealSheaf`.

Tag 01R3's `conormalSheafIsoPullbackIdealSheaf` is
`DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf`.

No hypothesis beyond the tag's is used. `IsImmersion i` is what makes `i.liftCoborder`
available, `IsClosedImmersion i'` is what makes `U ≤ i.coborderRange` true, and `hfac` is the
factorization equation. Nothing is assumed affine, Noetherian, finite or quasi-compact; the
morphism `k` in the two auxiliary definitions is arbitrary, so even the closed-immersion
hypothesis is not used by them.

## Universe situation

A single universe `u`, as in the tagged statement: `Scheme.{u}` and `SheafOfModules.{u}`. This is
forced by `RingedSpaceModuleAdjunction`, whose module pullback exists only for `RingedSpace.{u, u}`.

## What is not done

* **The normalization clause is not proved.**
  [Stacks, Tag 01R3]'s `conormalSheafIsoPullbackIdealSheaf_liftCoborder` asks that
  `conormalSheafIsoPullbackIdealSheaf i i.coborderRange i.liftCoborder i.liftCoborder_ι` be
  `Iso.refl`. With the construction here that unwinds to two statements neither of which is
  available: that `DCAG.IdealSheafRestrict.pullbackIdealSheafIso` along
  `AlgebraicGeometry.Scheme.homOfLE le_rfl` is the canonical transport, and a unitality
  statement for `DCAG.PullbackPseudofunctor.modulePullbackCompIso` — its collapse at a
  factor which is provably but not definitionally an identity. The second is recorded as
  missing in the module docstring of
  `Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic`; its ingredient
  `DCAG.PullbackPseudofunctor.modulePullbackIdIso` is available, but the transported form is
  not. Note that `AlgebraicGeometry.Scheme.homOfLE le_rfl` is not the identity morphism
  definitionally, which is why this cannot be hoped for and has to be built.
* **No independence statement.** There is no proof here that the comparison isomorphisms
  attached to two different factorizations agree on their common opens. [Stacks, Tag 01R3]
  states that as its `conormalQuotientMap_restrict_factorization` clause, and derives it from
  the affine generator formula, which is not available here.
* **The quotient map is not shown to be an epimorphism.** `epi_conormalQuotientMap_iff`
  reduces that to epimorphy of the adjunction unit `I ⟶ i'_*(i'^* I)` at the ideal sheaf of a
  closed immersion, and nothing here proves it. That is a statement about local
  surjectivity of `I ⟶ I ⊗ 𝒪_Z`, which needs the local generation of the ideal sheaf
  recorded in `DCAG.ClosedImmersion.IsClosedImmersion` and the sheafification in the
  definition of the module pullback; no part of it is in this file.
* **Nothing else downstream.** The kernel of the quotient map on affine opens, and the
  identification of the affine sections with `Ideal.Cotangent`, are untouched. Those need the
  affine content of [Stacks, Tag 01IN], not the comparison proved here.
* [Stacks, Tag 01R3] carries twelve labelled assertions across two parts and this file covers
  one of them; only that one clause is tagged here.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal

/-- **[Stacks, Tag 01R2].** The conormal sheaf of an immersion: the module pullback, along the
canonical closed immersion `i.liftCoborder` into the coborder neighbourhood of the image, of the
ideal sheaf of that closed immersion.

Keeping it an abbreviation is deliberate: [Stacks, Tag 01R3]'s normalization clause compares an
isomorphism of this object with `Iso.refl`, which requires the two sides to have the same
type without a transport.

Quasi-coherence, the other half of the assertion of [Stacks, Tag 01R2], is
`DCAG.Conormal.conormalSheaf_isQuasicoherent`. -/
@[stacks 01R2 "construction"]
noncomputable abbrev conormalSheaf {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i] :
    SheafOfModules.{u} (structureSheafRing Z.toLocallyRingedSpace.toRingedSpace) :=
  (modulePullback i.liftCoborder.toLRSHom.toShHom).obj
    (DCAG.ClosedImmersion.idealSheaf i.liftCoborder.toLRSHom.toShHom)

/-- For an arbitrary morphism `k : Z ⟶ U` followed by an open immersion `j : U ⟶ V`, the
module pullback along `k ≫ j` of the ideal sheaf of `k ≫ j` is the module pullback along `k`
of the ideal sheaf of `k`.

Pseudofunctoriality of the module pullback splits the left-hand side as `k^* (j^* ...)`, and
`DCAG.IdealSheafRestrict.pullbackIdealSheafIso` identifies the inner pullback. -/
noncomputable def pullbackIdealSheafCompIso {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V)
    [IsOpenImmersion j] :
    (modulePullback (k ≫ j).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≅
      (modulePullback k.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  ((DCAG.PullbackPseudofunctor.modulePullbackCompIso j.toLRSHom.toShHom
        k.toLRSHom.toShHom).app
      (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom)).trans
    ((modulePullback k.toLRSHom.toShHom).mapIso
      (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k))

/-- `pullbackIdealSheafCompIso` with the composite `k ≫ j` presented as a separately named
morphism `L` together with the equation `k ≫ j = L`. This is the form a factorization
statement supplies: the canonical closed immersion into the coborder neighbourhood is given
to us as `i.liftCoborder`, and the equation is a theorem about it. -/
noncomputable def pullbackIdealSheafIsoOfCompEq {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V)
    [IsOpenImmersion j] (L : Z ⟶ V) (hL : k ≫ j = L) :
    (modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom) ≅
      (modulePullback k.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) := by
  subst hL
  exact pullbackIdealSheafCompIso k j

/-- **[Stacks, Tag 01R3], part (1).** The conormal sheaf of an immersion `i : Z ⟶ X` is the
module pullback of the ideal sheaf of *any* factorization of `i` as a closed immersion into
an open subscheme followed by the inclusion of that open subscheme.

The given open `U` is contained in `i.coborderRange` by
`DCAG.Conormal.le_coborderRange_of_comp_eq`, and the factorizing morphism followed by the
induced open immersion is `i.liftCoborder` by
`DCAG.Conormal.comp_homOfLE_eq_liftCoborder`. So this is
`pullbackIdealSheafIsoOfCompEq` for that open immersion. -/
@[stacks 01R3 "part (1): pullback of the ideal sheaf"]
noncomputable def conormalSheafIsoPullbackIdealSheaf {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsImmersion i] (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) :
    conormalSheaf i ≅
      (modulePullback i'.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom) :=
  pullbackIdealSheafIsoOfCompEq i'
    (X.homOfLE (le_coborderRange_of_comp_eq i U i' hfac)) i.liftCoborder
    (comp_homOfLE_eq_liftCoborder i U i' hfac)

/-- The canonical map from the ideal sheaf of a closed-immersion factorization of `i` to the
pushforward along that factorization of the conormal sheaf of `i`: the unit of the
pullback-pushforward adjunction, read through `conormalSheafIsoPullbackIdealSheaf`.

This is the body given by [Stacks, Tag 01R3] itself; the comparison isomorphism is the only
ingredient it was waiting for. -/
noncomputable def conormalQuotientMap {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i']
    (hfac : i' ≫ U.ι = i) :
    DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom ⟶
      (modulePushforward i'.toLRSHom.toShHom).obj (conormalSheaf i) :=
  (modulePullbackPushforwardAdjunction i'.toLRSHom.toShHom).unit.app
      (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom) ≫
    (modulePushforward i'.toLRSHom.toShHom).map
      (conormalSheafIsoPullbackIdealSheaf i U i' hfac).inv

/-! ### Associativity of the ideal sheaf comparison -/

section IdealSheafCocycle

open DCAG.ClosedImmersion DCAG.IdealSheafRestrict DCAG.PullbackPseudofunctor

variable {Z U V W : Scheme.{u}}
/-! ## The general transpose lemma -/

variable {Z U V W : Scheme.{u}}

/-- **The adjoint description of the pullback of the structure sheaf.**  The transpose of the
comparison isomorphism for the pullback of the unit module along an open immersion is the
structure map. -/
public theorem unit_comp_map_pullbackUnitModuleIso (j : U ⟶ V) [IsOpenImmersion j] :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app (unitModule V) ≫
      (Scheme.Modules.pushforward j).map (pullbackUnitModuleIso j).hom = structureMap j := by
  have h1 := Adjunction.unit_leftAdjointUniq_hom_app (Scheme.Modules.restrictAdjunction j)
    (Scheme.Modules.pullbackPushforwardAdjunction j) (unitModule V)
  have h3 : (Scheme.Modules.restrictFunctorIsoPullback j).hom.app (unitModule V) ≫
      (pullbackUnitModuleIso j).hom = (restrictUnitModuleIso j).hom := by
    simp [pullbackUnitModuleIso]
  have h2 : (Scheme.Modules.restrictAdjunction j).unit.app (unitModule V) ≫
      (Scheme.Modules.pushforward j).map (restrictUnitModuleIso j).hom = structureMap j := by
    ext O x
    have hap : V.presheaf.map (homOfLE (j.image_preimage_le O)).op ≫
        (j.appIso (j ⁻¹ᵁ O)).hom = j.app O := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.appLE_eq_app]
    exact congr($hap x)
  rw [← h1, Category.assoc, ← Functor.map_comp]
  exact (congrArg (fun z => (Scheme.Modules.restrictAdjunction j).unit.app (unitModule V) ≫
    (Scheme.Modules.pushforward j).map z) h3).trans h2

end IdealSheafCocycle

end DCAG.Conormal

end
