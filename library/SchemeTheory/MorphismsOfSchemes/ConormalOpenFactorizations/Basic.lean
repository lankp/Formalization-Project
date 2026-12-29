/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalOpenFactorizations/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalUnitTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections

/-!
# The conormal quotient map of one factorization determines that of any other

[Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3) attaches to every factorization of
an immersion `i : Z ⟶ X` as a closed immersion `k : Z ⟶ U` into an open subscheme, followed by
the inclusion `U.ι`, a quotient map `DCAG.Conormal.conormalQuotientMap` from the ideal sheaf of
`k` to the direct image along `k` of the conormal sheaf. The tag's part (1) label
"compatibility of open factorizations" and the factorization quantifier inside its part (2)
subtype both ask that these maps agree. Nothing in the tree related two factorizations; this file
does.

The pivot is the coborder neighbourhood. `DCAG.Conormal.le_coborderRange_of_comp_eq` puts every
factorizing open below `i.coborderRange`, and `DCAG.Conormal.comp_homOfLE_eq_liftCoborder`
makes the factorizing morphism followed by that inclusion equal to `i.liftCoborder`. At the
coborder factorization the comparison isomorphism is `Iso.refl` — the tag's normalization clause,
`DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf_liftCoborder` — so the quotient map there is
the bare adjunction unit, and the whole comparison reduces to a statement about units.

## Main results

* `DCAG.Conormal.OpenFactorizations.unit_comp_map_compIso_comp_map`: the unit of
  `(f' ≫ f)^* ⊣ (f' ≫ f)_*` against the pseudofunctoriality isomorphism followed by the inverse
  image of an arbitrary morphism out of `f^* M`. This generalizes
  `DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_comp_map`, which covers only
  a morphism that is itself an inverse image, and the generalization is what lets the
  ideal-sheaf restriction isomorphism — not an inverse image of anything — travel through.
* `DCAG.Conormal.OpenFactorizations.idealRestrictHom`: the comparison `I(k ≫ j) ⟶ j_* I(k)`
  for an open immersion `j`, with
  `DCAG.Conormal.OpenFactorizations.idealRestrictHom_comp_ι` describing it through the
  inclusions of the two ideal sheaves into the two structure sheaves. Since those inclusions are
  monomorphisms and `DCAG.Conormal.Locality.idealSheaf_section_injective` makes them injective
  on sections, that description pins the comparison down on sections.
* `DCAG.Conormal.OpenFactorizations.unit_eq_idealRestrictHom_comp`: **the sheaf-level
  identity.** The unit at the ideal sheaf of `k ≫ j` is `idealRestrictHom` followed by the direct
  image along `j` of the quotient map of the factorization `k`.
* `DCAG.Conormal.OpenFactorizations.generator_eq_of_compEq`: **the same identity on sections**,
  with the composite `k ≫ j` presented as a separately named morphism together with an equation,
  which is the form a factorization statement supplies.

## Why the sheaf-level identity cannot be stated with a named composite

`unit_eq_idealRestrictHom_comp` is stated for the literal composite `k ≫ j`, and
`generator_eq_of_compEq` — which takes `L` with `hL : k ≫ j = L` — is stated **on sections**
rather than as an equality of morphisms of sheaves. That is forced, not a preference. The
right-hand side of the sheaf-level identity has target `j_* (k_* N)` and the left-hand side has
target `L_* N`; these agree by `DCAG.PullbackPseudofunctor.modulePushforward_comp` only once
`L` is `k ≫ j`, so with `L` a variable the two sides have propositionally — not definitionally —
equal types and the statement does not elaborate. On sections the mismatch becomes an equality of
*opens*, `L ⁻¹ᵁ O` against `k ⁻¹ᵁ (j ⁻¹ᵁ O)`, and once both sides are restricted to a common open
`T` of `Z` the types coincide outright. So `generator_eq_of_compEq` takes two containments, one
for each spelling, and `subst` collapses them in the proof.

## Transparency and heartbeat notes

Two measurements, both costing a rewrite each:

* The collapse `(k ≫ j)_* = j_* ∘ k_*` holds by `rfl`, but a `rw` whose motive leaves the
  pushed-forward morphism as a metavariable, and an `exact` that has to check the collapse while
  also unifying a functor, each exhaust the default heartbeat budget. The working form is a
  `rfl` lemma stated at the *one specific morphism* it is used on
  (`pushforward_comp_map_compIso_inv`) together with the reassociation done by
  `comp_map_reassoc`, which is stated for a variable functor so that there is nothing to unfold.
  No heartbeat limit is raised anywhere in this file; the restructuring is the whole remedy.
* `(SheafOfModules.unit _)`-valued statements must stay in a single spelling. Mixing
  `AlgebraicGeometry.Scheme.Modules.pushforward` with
  `RingedSpaceModuleAdjunction.modulePushforward` makes `rw` fail with `V.Modules` against
  `SheafOfModules (structureSheafRing V.toSheafedSpace)`; the two are definitionally equal but
  not at the elaborator's `implicit` transparency. `unit_comp_map_pullbackUnitIso` is the
  one-line term-mode bridge, and term mode is where the two spellings may meet.

## Universe situation

A single universe `u`, as in the tagged statements, except for `comp_map_reassoc`, which is a
statement about
arbitrary categories.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.PullbackPseudofunctor

universe v₁ u₁ v₂ u₂ u

namespace DCAG.Conormal.OpenFactorizations

/-! ### A reassociation helper -/

/-- Reassociation across a functor: moving one factor from inside `F.map` to the other side.

Stated for a variable functor on purpose. At the concrete functors of this file — direct images
of sheaves of modules along composites of morphisms of ringed spaces — unifying the two spellings
of a composite pushforward inside `exact` exhausts the default heartbeat budget; with `F` a
variable there is nothing to unfold. -/
theorem comp_map_reassoc {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {W : D} {A B B' E : C} (a : W ⟶ F.obj A) (x : A ⟶ B) (y : B ⟶ B')
    (z : B' ⟶ E) :
    (a ≫ F.map (x ≫ y)) ≫ F.map z = (a ≫ F.map x) ≫ F.map (y ≫ z) := by
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc]

/-! ### The unit through the pseudofunctoriality isomorphism -/

/-- **The unit of `(f' ≫ f)^* ⊣ (f' ≫ f)_*` against the pseudofunctoriality isomorphism**,
followed by the inverse image along `f'` of an arbitrary `φ : f^* M ⟶ P`.

`DCAG.PullbackPseudofunctor.unit_comp_map_modulePullbackCompIso_comp_map` is the case where
`φ` is itself an inverse image; the ideal-sheaf restriction isomorphism of an open immersion is
not, which is why the general form is needed here. Both sides are read as the unit of
`DCAG.PullbackPseudofunctor.compAdjunction`, whose *type* performs the collapse of the
composite pushforward, after which the claim is naturality of the inner unit. -/
theorem unit_comp_map_compIso_comp_map {X X' X'' : RingedSpace.{u, u}}
    (f : X' ⟶ X) (f' : X'' ⟶ X')
    (M : SheafOfModules.{u} (structureSheafRing X)) (P : SheafOfModules.{u} (structureSheafRing X'))
    (φ : (modulePullback f).obj M ⟶ P) :
    (modulePullbackPushforwardAdjunction (f' ≫ f)).unit.app M ≫
        (modulePushforward (f' ≫ f)).map
          ((modulePullbackCompIso f f').hom.app M ≫ (modulePullback f').map φ) =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          (φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P) := by
  have nat : φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P =
      (modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M) ≫
        (modulePushforward f').map ((modulePullback f').map φ) :=
    (modulePullbackPushforwardAdjunction f').unit.naturality φ
  have h1 : (modulePullbackPushforwardAdjunction (f' ≫ f)).unit.app M ≫
      (modulePushforward (f' ≫ f)).map
        ((modulePullbackCompIso f f').hom.app M ≫ (modulePullback f').map φ) =
      (compAdjunction f f').unit.app M ≫
        (modulePushforward (f' ≫ f)).map ((modulePullback f').map φ) := by
    rw [Functor.map_comp, ← Category.assoc, unit_comp_map_modulePullbackCompIso_hom_app,
      ← compAdjunction_unit_app]
  have h2 : (modulePullbackPushforwardAdjunction f).unit.app M ≫
      (modulePushforward f).map
        (φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P) =
      (compAdjunction f f').unit.app M ≫
        (modulePushforward (f' ≫ f)).map ((modulePullback f').map φ) := by
    rw [nat, Functor.map_comp, ← Category.assoc, ← compAdjunction_unit_app]
    rfl
  exact h1.trans h2.symm

/-! ### Restriction of the ideal sheaf along an open immersion, as a morphism -/

variable {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V) [IsOpenImmersion j]

/-- The comparison `I(k ≫ j) ⟶ j_* I(k)`: the unit of `j^* ⊣ j_*` followed by the direct image
along `j` of `DCAG.IdealSheafRestrict.pullbackIdealSheafIso`. -/
noncomputable def idealRestrictHom :
    DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom ⟶
      (modulePushforward j.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
      (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
    (modulePushforward j.toLRSHom.toShHom).map
      (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom

/-- `DCAG.Conormal.unit_comp_map_pullbackUnitModuleIso` in the vocabulary of the tagged
statements. The two
spellings of the category of modules on a scheme are definitionally equal but not at the
elaborator's `implicit` transparency, so the bridge is a term-mode declaration of its own. -/
theorem unit_comp_map_pullbackUnitIso :
    (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing V.toSheafedSpace)) ≫
      (modulePushforward j.toLRSHom.toShHom).map
        (DCAG.IdealSheafRestrict.pullbackUnitIso j).hom =
      SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) :=
  DCAG.Conormal.unit_comp_map_pullbackUnitModuleIso j

/-- **`idealRestrictHom` through the inclusions of the ideal sheaves into the structure
sheaves**, the right-hand vertical map being the structure-sheaf map of `j`.

The inclusions are `CategoryTheory.Limits.kernel.ι`, hence monomorphisms, hence injective on
sections over every open by `DCAG.Conormal.Locality.idealSheaf_section_injective`. So this
determines `idealRestrictHom` on sections: it sends a section of `I(k ≫ j)` over `O` to the
unique section of `I(k)` over `j ⁻¹ᵁ O` with the restricted image in the structure sheaf. -/
theorem idealRestrictHom_comp_ι :
    idealRestrictHom k j ≫
        (modulePushforward j.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom))) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (k ≫ j).toLRSHom.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) := by
  have nat : kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom (k ≫ j).toLRSHom.toShHom)) ≫
      (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing V.toSheafedSpace)) =
      (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
          (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
        (modulePushforward j.toLRSHom.toShHom).map
          ((modulePullback j.toLRSHom.toShHom).map
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom (k ≫ j).toLRSHom.toShHom)))) :=
    (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.naturality _
  rw [idealRestrictHom, Category.assoc, ← Functor.map_comp,
    DCAG.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι, Functor.map_comp,
    ← Category.assoc, ← nat, Category.assoc, unit_comp_map_pullbackUnitIso]
  rfl

/-! ### The sheaf-level factorization identity -/

/-- The two factors of `DCAG.Conormal.pullbackIdealSheafCompIso`, named so that the composite
appearing in `unit_comp_map_compIso_comp_map` can be rewritten into it. -/
theorem pullbackIdealSheafCompIso_hom :
    (DCAG.Conormal.pullbackIdealSheafCompIso k j).hom =
      (modulePullbackCompIso j.toLRSHom.toShHom k.toLRSHom.toShHom).hom.app
          (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
        (modulePullback k.toLRSHom.toShHom).map
          (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom :=
  rfl

/-- The collapse `(k ≫ j)_* = j_* ∘ k_*`, stated at the one morphism it is applied to. Left as a
metavariable the same `rfl` exhausts the default heartbeat budget; see the module docstring. -/
theorem pushforward_comp_map_compIso_inv :
    (modulePushforward (k.toLRSHom.toShHom ≫ j.toLRSHom.toShHom)).map
        (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv =
      (modulePushforward j.toLRSHom.toShHom).map
        ((modulePushforward k.toLRSHom.toShHom).map
          (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv) :=
  rfl

/-- **The sheaf-level factorization identity.** For a closed-immersion-free `k : Z ⟶ U` and an
open immersion `j : U ⟶ V`, the unit of `(k ≫ j)^* ⊣ (k ≫ j)_*` at the ideal sheaf of `k ≫ j`
is `idealRestrictHom` followed by the direct image along `j` of the quotient map of the
factorization `k` — that is, of the unit at `I(k)` read through
`DCAG.Conormal.pullbackIdealSheafCompIso`.

No hypothesis on `k` is used: not that it is a closed immersion, not that `k ≫ j` is an
immersion. Only `j` is assumed an open immersion, and only because the ideal-sheaf restriction
isomorphism needs it. -/
theorem unit_eq_idealRestrictHom_comp :
    (modulePullbackPushforwardAdjunction (k ≫ j).toLRSHom.toShHom).unit.app
        (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) =
      idealRestrictHom k j ≫
        (modulePushforward j.toLRSHom.toShHom).map
          ((modulePullbackPushforwardAdjunction k.toLRSHom.toShHom).unit.app
              (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) ≫
            (modulePushforward k.toLRSHom.toShHom).map
              (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv) := by
  have hU := unit_comp_map_compIso_comp_map j.toLRSHom.toShHom k.toLRSHom.toShHom
    (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom)
    (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom)
    (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom
  rw [← pullbackIdealSheafCompIso_hom] at hU
  have h := (Iso.eq_comp_inv ((modulePushforward
      (k.toLRSHom.toShHom ≫ j.toLRSHom.toShHom)).mapIso
      (DCAG.Conormal.pullbackIdealSheafCompIso k j))).mpr hU
  rw [Functor.mapIso_inv] at h
  refine h.trans ?_
  rw [pushforward_comp_map_compIso_inv, idealRestrictHom]
  exact comp_map_reassoc (modulePushforward j.toLRSHom.toShHom) _ _ _ _

/-! ### The factorization presented by an equation -/

/-- `idealRestrictHom` with the composite `k ≫ j` presented as a separately named morphism `L`
together with the equation `k ≫ j = L`. This is the form a factorization statement supplies:
the canonical closed immersion into the coborder neighbourhood is given as `i.liftCoborder` and
the equation is a theorem about it. -/
noncomputable def idealRestrictHomOfCompEq (L : Z ⟶ V) (hL : k ≫ j = L) :
    DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom ⟶
      (modulePushforward j.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) := by
  subst hL
  exact idealRestrictHom k j

/-- `idealRestrictHom_comp_ι` for `idealRestrictHomOfCompEq`. -/
theorem idealRestrictHomOfCompEq_comp_ι (L : Z ⟶ V) (hL : k ≫ j = L) :
    idealRestrictHomOfCompEq k j L hL ≫
        (modulePushforward j.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom))) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom L.toLRSHom.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) := by
  subst hL
  exact idealRestrictHom_comp_ι k j

/-! ### The section-level factorization identity -/

/-- **The factorization identity on sections, with the composite presented by an equation.**
Let `k ≫ j = L`, let `O` be an open of `V`, and let `y` over `O` and `x` over `j ⁻¹ᵁ O` be
sections of the two ideal sheaves corresponding under `idealRestrictHomOfCompEq`. Then the image
of `y` under the unit at `I(L)` and the image of `x` under the quotient map of the factorization
`k` agree after restriction to any open `T` of `Z` below both preimages.

The two containments `hT` and `hT'` are the same inequality in two spellings — `L ⁻¹ᵁ O` and
`k ⁻¹ᵁ (j ⁻¹ᵁ O)` — and both are needed because with `L` a variable only one of them types each
side; see the module docstring. -/
theorem generator_eq_of_compEq (L : Z ⟶ V) (hL : k ≫ j = L)
    (O : V.Opens) (T : Z.Opens) (hT : T ≤ L ⁻¹ᵁ O) (hT' : T ≤ k ⁻¹ᵁ (j ⁻¹ᵁ O))
    (y : (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom).val.obj (.op O))
    (x : (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom).val.obj (.op (j ⁻¹ᵁ O)))
    (hxy : (idealRestrictHomOfCompEq k j L hL).val.app (.op O) y = x) :
    ((modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.map (homOfLE hT).op
        (((modulePullbackPushforwardAdjunction L.toLRSHom.toShHom).unit.app
          (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.app (.op O) y) =
      ((modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.map (homOfLE hT').op
        (((modulePullbackPushforwardAdjunction k.toLRSHom.toShHom).unit.app
              (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) ≫
            (modulePushforward k.toLRSHom.toShHom).map
              (DCAG.Conormal.pullbackIdealSheafIsoOfCompEq k j L hL).inv).val.app
          (.op (j ⁻¹ᵁ O)) x) := by
  subst hL
  subst hxy
  rw [unit_eq_idealRestrictHom_comp k j]
  rfl

end DCAG.Conormal.OpenFactorizations

end
