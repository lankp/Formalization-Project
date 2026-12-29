/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalSourceTransport/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Transport

/-!
# The source slot: transporting the ideal sheaf along an isomorphism of the source

`SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Transport` splits the obstruction
recorded in `SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality` — that there is no
comparison of `DCAG.ClosedImmersion.idealSheaf` for two morphisms related by isomorphisms of
source and target — into a target slot, which it finds already done, and a source slot, for
which it supplies only the *sectionwise* bijection
`DCAG.Conormal.AffineCotangent.Transport.idealSheafSectionsEquivOfIsoSource` and names the two
declarations still missing. This file supplies those two, so the source slot is now done as well,
at the level of sheaves of modules and of their module pullbacks.

For `α : A' ≅ A` an isomorphism of schemes and `g : A ⟶ B` an arbitrary morphism, the ideal
sheaves of `α.hom ≫ g` and of `g` are canonically isomorphic as sheaves of `𝒪_B`-modules, and the
isomorphism is compatible with the two inclusions into `𝒪_B`, hence with everything the statements
of [Stacks, Tag 01R3] compute with.

## Main results

* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoOfIsoSource`: **the first of the
  two.** An isomorphism of sheaves of modules
  `DCAG.ClosedImmersion.idealSheaf (α.hom ≫ g) ≅ DCAG.ClosedImmersion.idealSheaf g`.
* `idealSheafIsoOfIsoSource_hom_comp_ι` and `idealSheafIsoOfIsoSource_inv_comp_ι`: it commutes
  with the two inclusions into the structure sheaf. Those inclusions are monomorphisms, so this
  *determines* the isomorphism — no other morphism makes the square commute.
* `idealSheafIsoOfIsoSourceOfCompEq` and `modulePullbackIdealSheafIsoOfIsoSourceOfCompEq`: the
  same two with the composite presented as a separately named morphism together with an equation,
  which is the form a factorization statement supplies.
* `DCAG.Conormal.AffineCotangent.SourceTransport.idealSheafIsoPullbackOfSquare`: the composite
  transport in the shape it is actually handed over in — a commuting square `f ≫ β.hom = ε.hom ≫ k`
  with `ε` and `β` isomorphisms yields `idealSheaf f ≅ β.hom^* (idealSheaf k)`.
* `idealSheafIsoAffineModelOfPullbackSnd` and `idealSheafIsoAffineModelOfMorphismRestrict`: that
  square at the *hypotheses of [Stacks, Tag 01R3] itself*. The part (2) clauses of
  [Stacks, Tag 01R3] hand over an affine open `V`, an ideal `I` of `Γ(X, V)`, an isomorphism
  `e : Z ×_X V ≅ Spec (Γ(X, V) ⧸ I)` and a compatibility `he` with the projections to
  `Spec Γ(X, V)`; these two take that data unchanged and return the identification of the ideal
  sheaf of the fibre — of `pullback.snd i V.ι` and of `i ∣_ V` respectively — with the module
  pullback of the ideal sheaf of the affine model
  `Spec (Γ(X, V) ⧸ I) ⟶ Spec Γ(X, V)` whose sections
  `DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent` computes. Neither assumes `i` is an
  immersion.

## Route

The two obvious routes both go through an identification
`(Scheme.Modules.pushforward α.hom).obj (unitModule A') ≅ unitModule A` commuting with the two
structure maps, after which `CategoryTheory.Limits.kernel.mapIso` finishes. That identification is
*not* built here, and is not needed: the two ideal sheaves are kernels of two morphisms **out of
the same object** `DCAG.IdealSheafRestrict.unitModule B`, so the universal property of a kernel
produces the comparison directly from the vanishing of two composites, with no comparison of the
targets at all.

Concretely:

* `ι_comp_structureMap_eq_zero` says `kernel.ι (structureMap (α.hom ≫ g)) ≫ structureMap g = 0`.
  A morphism of sheaves of modules is zero exactly when it is zero on sections over every open
  (`AlgebraicGeometry.Scheme.Modules.hom_ext`, with
  `AlgebraicGeometry.Scheme.Modules.Hom.zero_app` and `Hom.comp_app` both holding by `rfl`), and
  on sections this is `DCAG.Conormal.AffineCotangent.Sections.app_idealSheaf_section_eq_zero`
  followed by the forward direction of
  `DCAG.Conormal.AffineCotangent.Transport.mem_ker_app_comp_iso_iff`.
* `ι_comp_structureMapComp_eq_zero` is the same with the two morphisms exchanged, using the
  backward direction of the same iff.
* `CategoryTheory.Limits.kernel.lift` on each then gives the two morphisms, and
  `CategoryTheory.Limits.kernel.lift_ι` together with `kernel.ι` being a monomorphism gives the
  two round trips.

The pulled-back form is then `DCAG.PullbackPseudofunctor.modulePullbackCompIso`, which splits
`(α.hom ≫ g)^*` as `α.hom^* ∘ g^*`, followed by the sheaf isomorphism under the two pullbacks.
Pseudofunctoriality of the pullback is proved by uniqueness of a left adjoint, so the
sheafification inside `RingedSpaceModuleAdjunction.modulePullback` is handled there and not here.

## Vocabulary

Tag 01C2's `idealSheaf` is `DCAG.ClosedImmersion.idealSheaf`.

No labelled clause of any tag is stated here and no
`stacks` attribute is attached. This is an input to the part (2) assertions of
[Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3).

No hypothesis beyond an isomorphism and a morphism of schemes is used: nothing is affine,
Noetherian, quasi-compact, or an immersion of any kind. In particular `g` is not assumed to be a
closed immersion, so this applies to the comparison of an arbitrary morphism with its affine
model.

## Universe situation

A single universe `u` (`Scheme.{u}`), as in the statements of Tag 01R3, forced downstream by
`RingedSpaceModuleAdjunction`.

## Transparency gotchas

Two spellings of one category are in play, as throughout this development:
`AlgebraicGeometry.Scheme.Modules B` and
`SheafOfModules (structureSheafRing B.toSheafedSpace)`. They agree definitionally but not at the
elaborator's implicit transparency, and here the split is sharp:

* The *vanishing* statements and the kernel comparison are written in the
  `AlgebraicGeometry.Scheme.Modules` spelling, with
  `DCAG.IdealSheafRestrict.structureMap`. This is forced: the zero morphism needs
  `CategoryTheory.Limits.HasZeroMorphisms`, and instance search for it fails in the
  `SheafOfModules (structureSheafRing B.toSheafedSpace)` spelling.
* The *results* are restated in the spelling of the Tag 01R3 statements, with
  `DCAG.ClosedImmersion.idealSheaf` and
  `CategoryTheory.SheafOfModules.unitToPushforwardObjUnit`. The restatements are by application,
  using `DCAG.IdealSheafRestrict.kernel_structureMap`, which holds by `rfl`.
* `idealSheafIsoOfIsoSource_hom_comp_ι` is proved by `CategoryTheory.Limits.kernel.lift_ι` with
  **all three arguments named**. Left as `kernel.lift_ι _ _ _` the implicit
  `HasZeroMorphisms` argument becomes a metavariable in that spelling and instance search
  fails there, exactly as in the previous item.

`Γ(M, U)` lives in `AddCommGrpCat` and `M.val.obj (.op U)` in `ModuleCat`; the carriers agree but
the objects do not. `idealSheafIsoOfIsoSource_hom_val_app` is stated in the `.val.obj (.op O)`
form, the one `DCAG.Conormal.AffineCotangent.Transport.idealSheafSectionsEquivOfIsoSource` and
`DCAG.Conormal.Locality.idealSheaf_section_injective` are stated in, and the descent from the
morphism equality `idealSheafIsoOfIsoSource_hom_comp_ι` to the element is by `congr(...)` rather
than `rw`.

## What is not done

* **No clause of [Stacks, Tag 01R3] is discharged and no tag is attached.** Part (2) of the tag
  still needs the chain assembled; see the next item.
* **The chain to part (2) of the tag is not closed.** `idealSheafIsoAffineModelOfMorphismRestrict`
  reaches the affine model's ideal sheaf, but three comparisons still separate it from
  `affineConormalIsoCotangentWithQuotient`, none of them a transport along an isomorphism:
  the sections over `V` of a pushforward along `i` have to be identified with the sections over
  `i ⁻¹ᵁ V`; `DCAG.Conormal.Locality.conormalSheafRestrictIso` is stated for an open `V'` of a
  closed-immersion factorization `(U, i')` and has to be matched with the open `V` of `X` used
  here; and `DCAG.Conormal.AffineModel.exists_idealSheafΓIsoCotangent` computes global sections
  over `Spec Γ(X, V)`, so its answer has to be carried across
  `AlgebraicGeometry.IsAffineOpen.isoSpec` at the level of sections of a pushforward. The section
  formula each of those steps must preserve is available here as
  `idealSheafIsoOfIsoSource_hom_val_app`, but is not propagated.
* **No reduction of the factorization quantifier.** Untouched here, as in
  `SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality`: the quantifier over
  closed-immersion factorizations `(U, i')` in `affineConormalIsoCotangentWithQuotient` is a
  comparison of
  `DCAG.Conormal.conormalQuotientMap` for two factorizations, which is not an instance of the
  transport proved here.
* **Nothing about `Ideal.Cotangent`**, the square of the ideal, or epimorphy of the quotient map.
* **No compatibility of the pulled-back form with the inclusions.** The analogue of
  `DCAG.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι` for
  `modulePullbackIdealSheafIsoOfIsoSource` is not stated; the inclusion is not preserved by a
  pullback, so that statement is about the unit of the adjunction and is a different lemma.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
* [Stacks Project, Tag 01C2](https://stacks.math.columbia.edu/tag/01C2)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafRestrict

universe u

namespace DCAG.Conormal.AffineCotangent.SourceTransport

variable {A A' B B' : Scheme.{u}} (α : A' ≅ A) (g : A ⟶ B)

/-! ### The two vanishing composites -/

/-- **The ideal sheaf of `α.hom ≫ g` is killed by the structure-sheaf map of `g`.**

A morphism of sheaves of modules is zero exactly when it is zero on sections over every open, and
there this is `DCAG.Conormal.AffineCotangent.Sections.app_idealSheaf_section_eq_zero` followed
by the forward direction of
`DCAG.Conormal.AffineCotangent.Transport.mem_ker_app_comp_iso_iff`: precomposing with an
isomorphism does not change the kernel on sections.

Stated with `DCAG.IdealSheafRestrict.structureMap` rather than in the
`DCAG.ClosedImmersion.idealSheaf` spelling of the
ideal sheaf, because the zero morphism needs a `CategoryTheory.Limits.HasZeroMorphisms` instance
that is found only in this spelling; see the module docstring. -/
theorem ι_comp_structureMap_eq_zero :
    kernel.ι (structureMap (α.hom ≫ g)) ≫ structureMap g = 0 := by
  ext W x
  exact (Transport.mem_ker_app_comp_iso_iff α g W _).1
    (Sections.app_idealSheaf_section_eq_zero (α.hom ≫ g) W x)

/-- **The ideal sheaf of `g` is killed by the structure-sheaf map of `α.hom ≫ g`.** The same
argument as `ι_comp_structureMap_eq_zero` with the two morphisms exchanged, using the backward
direction of `DCAG.Conormal.AffineCotangent.Transport.mem_ker_app_comp_iso_iff`. -/
theorem ι_comp_structureMapComp_eq_zero :
    kernel.ι (structureMap g) ≫ structureMap (α.hom ≫ g) = 0 := by
  ext W x
  exact (Transport.mem_ker_app_comp_iso_iff α g W _).2
    (Sections.app_idealSheaf_section_eq_zero g W x)

/-! ### The isomorphism of ideal sheaves -/

/-- **The source-slot transport, as a comparison of kernels.** The kernels of the
structure-sheaf maps of `α.hom ≫ g` and of `g` are canonically isomorphic.

Both are kernels of morphisms *out of the same object* `DCAG.IdealSheafRestrict.unitModule B`,
so `CategoryTheory.Limits.kernel.lift` applied to the two vanishing composites gives the two
morphisms with no comparison of the two targets, and hence no identification
`α.hom_* 𝒪_{A'} ≅ 𝒪_A`, anywhere. The round trips are `CategoryTheory.Limits.kernel.lift_ι`
cancelled against the monomorphism `CategoryTheory.Limits.kernel.ι`. -/
noncomputable def kernelStructureMapIsoOfIsoSource :
    kernel (structureMap (α.hom ≫ g)) ≅ kernel (structureMap g) where
  hom := kernel.lift (structureMap g) (kernel.ι (structureMap (α.hom ≫ g)))
    (ι_comp_structureMap_eq_zero α g)
  inv := kernel.lift (structureMap (α.hom ≫ g)) (kernel.ι (structureMap g))
    (ι_comp_structureMapComp_eq_zero α g)
  hom_inv_id := by
    rw [← cancel_mono (kernel.ι (structureMap (α.hom ≫ g))), Category.assoc, kernel.lift_ι,
      kernel.lift_ι, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι (structureMap g)), Category.assoc, kernel.lift_ι,
      kernel.lift_ι, Category.id_comp]

/-- **Transport of the ideal sheaf along an isomorphism of the source.** For an isomorphism
`α : A' ≅ A` and an arbitrary morphism `g : A ⟶ B`, the ideal sheaf of `α.hom ≫ g` is
canonically isomorphic, as a sheaf of `𝒪_B`-modules, to the ideal sheaf of `g`.

This is the first of the two declarations that
`SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Transport` names as missing; it is
`kernelStructureMapIsoOfIsoSource` restated in the vocabulary of Tag 01R3, the two statements
agreeing
by `DCAG.IdealSheafRestrict.kernel_structureMap`, which holds by `rfl`. -/
noncomputable def idealSheafIsoOfIsoSource :
    DCAG.ClosedImmersion.idealSheaf (α.hom ≫ g).toLRSHom.toShHom ≅
      DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom :=
  kernelStructureMapIsoOfIsoSource α g

/-- `idealSheafIsoOfIsoSource_hom_comp_ι` for the inverse. -/
theorem idealSheafIsoOfIsoSource_inv_comp_ι :
    (idealSheafIsoOfIsoSource α g).inv ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (α.hom ≫ g).toLRSHom.toShHom)) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom g.toLRSHom.toShHom)) :=
  kernel.lift_ι (structureMap (α.hom ≫ g)) (kernel.ι (structureMap g))
    (ι_comp_structureMapComp_eq_zero α g)

/-- `idealSheafIsoOfIsoSource` with the composite `α.hom ≫ g` presented as a separately named
morphism `h` together with the equation `α.hom ≫ g = h`. This is the form a factorization
statement supplies: the morphism one has is given by name, and the factorization through the
isomorphism is a theorem about it. -/
noncomputable def idealSheafIsoOfIsoSourceOfCompEq (h : A' ⟶ B) (hh : α.hom ≫ g = h) :
    DCAG.ClosedImmersion.idealSheaf h.toLRSHom.toShHom ≅
      DCAG.ClosedImmersion.idealSheaf g.toLRSHom.toShHom := by
  subst hh
  exact idealSheafIsoOfIsoSource α g

/-! ### The composite transport -/

/-- **The composite transport in square form, which is the form Tag 01R3 hands over.** Given a
commuting square

```
S ----- f -----> T
|                |
ε                β
v                v
S' ---- k -----> T'
```

with `ε` and `β` isomorphisms, the ideal sheaf of `f` is the module pullback along `β.hom` of the
ideal sheaf of `k`.

This is the usable shape: a hypothesis of the form `f ≫ β.hom = ε.hom ≫ k` is exactly what an
affine presentation of a fibre supplies, and it is literally the hypothesis `he` of the part (2)
clauses of [Stacks, Tag 01R3]. The proof reads the square once in each slot: the source slot by
`idealSheafIsoOfIsoSourceOfCompEq`, the target slot by
`DCAG.Conormal.AffineCotangent.Transport.idealSheafIsoOfIsoTarget`. -/
noncomputable def idealSheafIsoPullbackOfSquare {S S' T T' : Scheme.{u}} (f : S ⟶ T)
    (ε : S ≅ S') (k : S' ⟶ T') (β : T ≅ T') (hsq : f ≫ β.hom = ε.hom ≫ k) :
    DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom ≅
      (modulePullback β.hom.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  (Transport.idealSheafIsoOfIsoTarget f β).symm ≪≫
    (modulePullback β.hom.toLRSHom.toShHom).mapIso
      (idealSheafIsoOfIsoSourceOfCompEq ε k (f ≫ β.hom) hsq.symm)

/-! ### The junction with the affine model -/

/-- **`idealSheafIsoAffineModelOfPullbackSnd` for the restricted morphism `i ∣_ V`**, which is the
form the locality comparisons are stated in:
`DCAG.Conormal.Locality.conormalRestrictIso` computes the restricted conormal sheaf as the
inverse image along `i ∣_ V` of the ideal sheaf of `i ∣_ V`, and this identifies that ideal sheaf
with the pullback of the affine model's.

`AlgebraicGeometry.pullbackRestrictIsoRestrict` identifies the fibre product with the open
subscheme `i ⁻¹ᵁ V`, so the tag's `e` composes with it to an isomorphism of the source of
`i ∣_ V`; the square is then the tag's `he` with that isomorphism cancelled, by
`AlgebraicGeometry.pullbackRestrictIsoRestrict_hom_morphismRestrict`. -/
noncomputable def idealSheafIsoAffineModelOfMorphismRestrict {Z X : Scheme.{u}} (i : Z ⟶ X)
    (V : X.Opens) (hV : IsAffineOpen V) (I : Ideal Γ(X, V))
    (e : pullback i V.ι ≅ Spec (.of (Γ(X, V) ⧸ I)))
    (he : pullback.snd i V.ι ≫ hV.isoSpec.hom =
      e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :
    DCAG.ClosedImmersion.idealSheaf (i ∣_ V).toLRSHom.toShHom ≅
      (modulePullback hV.isoSpec.hom.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).toLRSHom.toShHom) :=
  idealSheafIsoPullbackOfSquare (i ∣_ V) ((pullbackRestrictIsoRestrict i V).symm ≪≫ e) _
    hV.isoSpec (by
      rw [← cancel_epi (pullbackRestrictIsoRestrict i V).hom, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, Iso.hom_inv_id_assoc,
        pullbackRestrictIsoRestrict_hom_morphismRestrict_assoc]
      exact he)

end DCAG.Conormal.AffineCotangent.SourceTransport

end
