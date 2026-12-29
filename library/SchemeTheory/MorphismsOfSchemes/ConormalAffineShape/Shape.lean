/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalAffineShape/Shape.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalAffineShape.PullbackIso
public import SchemeTheory.MorphismsOfSchemes.ConormalSourceTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Coborder

/-!
# Matching the shapes: the conormal sheaf over an affine open of the ambient scheme

`DCAG.Conormal.Locality.conormalSheafRestrictIso` computes the conormal sheaf of an immersion
`i : Z ⟶ X` restricted to `i' ⁻¹ᵁ V'`, where `(U, i')` is a closed-immersion factorization of `i`
and `V'` is an open of `U.toScheme`. The part (2) assertions of
[Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3) are about an open `V` of **`X`**, and
the affine model `DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent` is about
`Spec (Γ(X, V) ⧸ I) ⟶ Spec Γ(X, V)`. Three shapes, no stated relation between them: that is the
gap this file closes at the level of sheaves.

The pivot is `AlgebraicGeometry.morphismRestrict`. If `i' ≫ U.ι = i` and `V ≤ U` then

`i' ∣_ (U.ι ⁻¹ᵁ V) ≫ (Scheme.Opens.isoOfLE hVU).hom = i ∣_ V`,

so the factorization's restriction and the ambient restriction differ by an *isomorphism of the
target* — which is exactly the slot
`DCAG.Conormal.AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget` transports along. With
that, the locality comparison can be restated at an open of `X` and in terms of `i ∣_ V`, which is
the morphism the source-slot junction
`DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoAffineModelOfMorphismRestrict` is
stated for. Composing the two with the pseudofunctoriality isomorphism twice identifies the
restricted conormal sheaf with the affine model's pulled-back ideal sheaf, from the
hypotheses of Tag 01R3 part (2) verbatim.

## Main results

* `DCAG.Conormal.AffineShape.morphismRestrict_opens_ι`: the restriction of `U.ι` to a smaller
  open `V` is `AlgebraicGeometry.Scheme.Opens.isoOfLE`.
* `DCAG.Conormal.AffineShape.morphismRestrict_comp_isoOfLE`: consequently
  `i' ∣_ (U.ι ⁻¹ᵁ V) ≫ (isoOfLE hVU).hom = (i' ≫ U.ι) ∣_ V`.
* `DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe`: **the shape match.** For a
  closed-immersion factorization `(U, i')` of `i` and an open `V ≤ U` of `X`, the restriction of
  `DCAG.Conormal.conormalSheaf i` to `i ⁻¹ᵁ V` is the module pullback along `i ∣_ V` of the
  ideal sheaf of `i ∣_ V`. The factorization has disappeared from the statement.
* `DCAG.Conormal.AffineShape.morphismRestrict_isoSpec_eq`: the presentation square of part (2)
  with
  the fibre product replaced by `i ⁻¹ᵁ V`.

## Route

For the shape match: `AlgebraicGeometry.morphismRestrict_comp` splits `(i' ≫ U.ι) ∣_ V` as
`i' ∣_ (U.ι ⁻¹ᵁ V) ≫ U.ι ∣_ V`, and `U.ι ∣_ V` is `Scheme.Opens.isoOfLE hVU` because both become
`(U.ι ⁻¹ᵁ V).ι ≫ U.ι` after composing with the monomorphism `V.ι`
(`AlgebraicGeometry.morphismRestrict_ι` and `AlgebraicGeometry.Scheme.Opens.isoOfLE_hom_ι`). The
factorization hypothesis is then discharged by `subst`, which is what makes
`i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V) = i ⁻¹ᵁ V` hold by `rfl`.

For the junction, the containment `V ≤ i.coborderRange` needed to apply the shape match at the
*defining* factorization is `DCAG.Conormal.AffineCotangent.le_coborderRange_of_isoSpecQuotient`,
which derives it from the presentation hypothesis of part (2). Then
`idealSheafIsoAffineModelOfMorphismRestrict` replaces the ideal sheaf of `i ∣_ V`, and
`DCAG.PullbackPseudofunctor.modulePullbackCompIso` is applied twice — once to collapse
`(i ∣_ V)^* (isoSpec)^*` into `((i ∣_ V) ≫ isoSpec)^*`, once to expand `(ε ≫ k)^*` — with
`morphismRestrict_isoSpec_eq` between them.

## Vocabulary

Tag 01R2's `conormalSheaf` is `DCAG.Conormal.conormalSheaf`.

Tag 01C2's `idealSheaf` is `DCAG.ClosedImmersion.idealSheaf`.

**No clause of [Stacks, Tag 01R3] is stated here
and no `stacks` attribute is attached.** Every statement is an input to its part (2).

The hypotheses of the junction are copied verbatim from the part (2) clauses of Tag 01R3: `hV`, `I`,
`e` and `he` are the data of the statement with no reshaping. Nothing is Noetherian, finite or
quasi-compact, and the only closed-immersion hypothesis used is the one carried by
`i.liftCoborder`.

## Universe situation

A single universe `u`, as in the statements of Tag 01R3: `Scheme.{u}` and `SheafOfModules.{u}`,
forced by
`RingedSpaceModuleAdjunction`.

## Transparency gotchas

The two spellings `AlgebraicGeometry.Scheme.Modules.pullback f` and
`RingedSpaceModuleAdjunction.modulePullback f.toLRSHom.toShHom` are mixed deliberately, because
the two inputs are stated in different ones: `DCAG.Conormal.Locality.conormalSheafRestrictIso`
in the former, `Transport.idealSheafPullbackIsoOfIsoTarget` in the latter. `Iso.trans` unifies
them here without a `change`; it is the one place in this
chain where the two spellings compose directly.

`pullbackObjCongr` transports along an equality of *morphisms* by `subst` rather than by `rw`,
because the morphism sits inside the type of the functor being applied and `rw` elaborates
congruence motives at implicit transparency.

`V.ι ''ᵁ ⊤ = V` and `V.ι ⁻¹ᵁ V = ⊤` are **not** `rfl`, while `f ⁻¹ᵁ ⊤ = ⊤` and
`i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V) = (i' ≫ U.ι) ⁻¹ᵁ V` are. That asymmetry is why the global-sections statement
below is phrased at `⊤` of `i ⁻¹ᵁ V` rather than at `V` of `X`; see the next section.

## What is not done

* **No clause of [Stacks, Tag 01R3] is discharged and no tag is attached.**
* **The sections statement of part (2) of Tag 01R3 is not reached here**, though it needs
  nothing that does not exist. Part (2) asks for an isomorphism
  `((modulePushforward i).obj (conormalSheaf i)).val.obj (.op V) ≅`
  `ModuleCat.of Γ(X, V) I.Cotangent`, whose two ends are modules over `Γ(X, V)`. Every
  statement here is an isomorphism over `Γ((i ⁻¹ᵁ V).toScheme, ⊤)` instead, and the two
  rings are identified only by `AlgebraicGeometry.Scheme.Opens.topIso`, not definitionally. The
  two restriction-of-scalars comparisons that close that gap are **in the library**, in
  `SchemeTheory.MorphismsOfSchemes.CotangentAppIso.Basic`:
  * for `M : X.Modules` and an open `V`, the isomorphism
    `M.val.obj (.op V) ≅ (ModuleCat.restrictScalars V.topIso.inv.hom).obj`
    `(((Scheme.Modules.restrictFunctor V.ι).obj M).val.obj (.op ⊤))`,
    the module-level analogue of `AlgebraicGeometry.Scheme.Opens.topIso`, is
    `DCAG.Conormal.CotangentAppIso.sectionsRestrictTopIso`, with its underlying map given by
    `sectionsRestrictTopIso_hom_apply`. (Its linearity is *not* routed through
    `V.ι.appLE V ⊤ _ = V.topIso.inv`, which is `DCAG.Smooth.opens_ι_appLE_top` — note the
    spelling: `ι`, and no `LiftTorsor` namespace component — and is not needed: the linearity is
    the semilinearity built into `PresheafOfModules.map`.)
  * and the same for a pushforward along `AlgebraicGeometry.IsAffineOpen.isoSpec`, comparing
    `V.topIso.inv` with `(Scheme.ΓSpecIso Γ(X, V)).inv`, is
    `DCAG.Conormal.CotangentAppIso.isoSpecPushforwardTopSectionsIso`, whose content is
    `AlgebraicGeometry.IsAffineOpen.isoSpec_inv_appTop`.

  With those, `DCAG.Conormal.CotangentAppIso.conormalAffineSectionsIsoCotangent` inhabits the
  type of part (2); what the statement of part (2) adds beyond it is the generator formula,
  the next item.
* **No generator formula.** Nothing here says where a named *section of a module* goes, so the
  generator lemma `pushforwardConormalIsoCotangent_apply` and the `WithQuotient` subtype are
  untouched.
  What `appLE_eq_ΓSpecIso_inv` supplies is only the ring-map half: the hypothesis of part (2)'s
  generator formula, re-expressed so that the element of `Γ(X, V)` naming the generator reaches
  `W` through the same `(Scheme.ΓSpecIso Γ(X, V)).inv` the affine model uses. The formula itself
  is an equation between sections of `DCAG.Conormal.conormalSheaf i`, and
  `conormalSheafRestrictIsoAffineModel` is still not described on sections.

  The transfer of the open `W`
  from `U.toScheme` to `(U.ι ⁻¹ᵁ V).toScheme` does **not** need
  `AlgebraicGeometry.Scheme.Hom.appIso`, whose `inv` field is sealed at this pin. Stating the map
  at the level of global sections of `(U.ι ⁻¹ᵁ V).toScheme` and coming back with
  `AlgebraicGeometry.Scheme.Opens.topIso` and one restriction map avoids `appIso` entirely —
  `AlgebraicGeometry.Scheme.Hom.resLE_app_top` is the lemma that does it, and the proof is four
  rewrites with no compiler option.
* **No reduction of the factorization quantifier.** `conormalSheafRestrictIsoOfLe` is stated for
  one factorization at a time; it does *not* say that two factorizations give the same comparison.
* **Nothing about `Ideal.Cotangent`, the square of the ideal, or epimorphy of the quotient map.**

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.Conormal.AffineShape

/-- **The restriction of an open inclusion to a smaller open is the canonical isomorphism.** Both
sides become `(U.ι ⁻¹ᵁ V).ι ≫ U.ι` after composition with the monomorphism `V.ι`, by
`AlgebraicGeometry.morphismRestrict_ι` and
`AlgebraicGeometry.Scheme.Opens.isoOfLE_hom_ι` respectively. -/
theorem morphismRestrict_opens_ι {X : Scheme.{u}} {U V : X.Opens} (hVU : V ≤ U) :
    U.ι ∣_ V = (Scheme.Opens.isoOfLE hVU).hom := by
  rw [← cancel_mono V.ι, morphismRestrict_ι, Scheme.Opens.isoOfLE_hom_ι]

/-- **The restriction of a factored morphism to an open contained in the factoring open.** If
`i' ≫ U.ι = i` and `V ≤ U` then `i ∣_ V` is `i' ∣_ (U.ι ⁻¹ᵁ V)` followed by the canonical
isomorphism `(U.ι ⁻¹ᵁ V).toScheme ≅ V.toScheme`. -/
theorem morphismRestrict_comp_isoOfLE {Z X : Scheme.{u}} (U : X.Opens) (i' : Z ⟶ U.toScheme)
    (V : X.Opens) (hVU : V ≤ U) :
    i' ∣_ (U.ι ⁻¹ᵁ V) ≫ (Scheme.Opens.isoOfLE hVU).hom = (i' ≫ U.ι) ∣_ V := by
  rw [morphismRestrict_comp, morphismRestrict_opens_ι]

/-- **Locality of the conormal sheaf at an open of the ambient scheme.** For a closed-immersion
factorization `i' : Z ⟶ U` of an immersion `i : Z ⟶ X` and an open `V ≤ U` of `X`, the restriction
of `DCAG.Conormal.conormalSheaf i` to `i ⁻¹ᵁ V` is the module pullback along `i ∣_ V` of the
ideal sheaf of `i ∣_ V`.

This is the shape the affine computation needs, and the shape
`DCAG.Conormal.Locality.conormalSheafRestrictIso` does not have: there the open ranges over
opens of the factorization's target and the restricted morphism is `i' ∣_ V'`, so the statement
mentions the chosen factorization twice. Here neither `U` nor `i'` occurs in the conclusion.

`morphismRestrict_comp_isoOfLE` says `i' ∣_ (U.ι ⁻¹ᵁ V)` and `i ∣_ V` differ by an isomorphism of
the target, and `Transport.idealSheafPullbackIsoOfIsoTarget` transports the pulled-back ideal
sheaf along such an isomorphism. The factorization hypothesis is discharged by `subst`, after
which `i' ⁻¹ᵁ (U.ι ⁻¹ᵁ V)` and `i ⁻¹ᵁ V` are the same open by `rfl`. -/
noncomputable def conormalSheafRestrictIsoOfLe {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (V : X.Opens) (hVU : V ≤ U) :
    (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).obj (DCAG.Conormal.conormalSheaf i) ≅
      (modulePullback (i ∣_ V).toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom) := by
  subst hfac
  exact Locality.conormalSheafRestrictIso (i' ≫ U.ι) U i' rfl (U.ι ⁻¹ᵁ V) ≪≫
    (AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget (i' ∣_ (U.ι ⁻¹ᵁ V))
      (Scheme.Opens.isoOfLE hVU) ((i' ≫ U.ι) ∣_ V)
      (morphismRestrict_comp_isoOfLE U i' V hVU)).symm

/-- Transporting the module pullback along an equality of morphisms. Stated with `subst` rather
than `rw` because the morphism occurs in the type of the functor being applied. -/
noncomputable def pullbackObjCongr {A D : Scheme.{u}} {g g' : A ⟶ D} (h : g = g') (M : D.Modules) :
    (Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g').obj M := by
  subst h; exact Iso.refl _

/-- **The presentation square of Tag 01R3 part (2), with the fibre product replaced by the open
subscheme.**
The hypothesis `he` of [Stacks, Tag 01R3]'s part (2) is a square over the fibre product
`Z ×_X V`; `AlgebraicGeometry.pullbackRestrictIsoRestrict` identifies that with `i ⁻¹ᵁ V`, and
cancelling it off turns `he` into the same square for `i ∣_ V`. This is the hypothesis shape that
`DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare` consumes, and the
isomorphism appearing in it, `ε = (pullbackRestrictIsoRestrict i V).symm ≪≫ e`, is the one the
junction below pulls back along. -/
theorem morphismRestrict_isoSpec_eq {Z X : Scheme.{u}} (i : Z ⟶ X) (V : X.Opens)
    (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : Limits.pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : Limits.pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    (i ∣_ V) ≫ hV.isoSpec.hom =
      ((pullbackRestrictIsoRestrict i V).symm ≪≫ e).hom ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) := by
  rw [← cancel_epi (pullbackRestrictIsoRestrict i V).hom, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc, pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]
  exact he

end DCAG.Conormal.AffineShape

end
