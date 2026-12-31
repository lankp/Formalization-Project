/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/QuotientSheaf/GroupoidRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheafRestriction
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionRelation

/-!
# Quotient sheaves of restricted groupoid schemes

Let `G` be a groupoid scheme over `S` with scheme of objects `U` and scheme of arrows `R`,
and let `g : U' ⟶ U` be a morphism of `S`-schemes. Restricting `G` along `g` gives a groupoid
scheme with objects `U'` and a canonical morphism to `G`, hence a map `U'/R' ⟶ U/R` of
quotient sheaves. That map is always injective, and it is bijective as soon as the map
`U' ×_{g, U, t} R ⟶ U` reading off the source of an arrow whose target lifts along `g`
induces a surjection of sheaves.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.restrictionQuotientMap` is the induced map `U'/R' ⟶ U/R`.
* `AlgebraicGeometry.GroupoidScheme.restrictionReachMap` is the map
  `U' ×_{g, U, t} R ⟶ U` sending an arrow whose target lifts along `g` to its source.
* `AlgebraicGeometry.groupoidRestrictionQuotientIso` identifies the quotient sheaf of a restricted
  groupoid scheme with that of the restricted pre-relation.

## Main results

* `AlgebraicGeometry.restrictionQuotientMap_factor` reads the induced map as the one of the
  restricted pre-relation.
* `AlgebraicGeometry.GroupoidScheme.mono_restrictionQuotientMap` is injectivity.
* `AlgebraicGeometry.GroupoidScheme.isIso_restrictionQuotientMap_of_reach` is bijectivity under
  local surjectivity of the reach map, and
  `AlgebraicGeometry.GroupoidScheme.isIso_restrictionQuotientMap_of_reach_cover` is the same for a
  covering of the site.

## References

* [Stacks Project, Tag 02VH](https://stacks.math.columbia.edu/tag/02VH)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u v w

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {C : Type v} [Category.{w} C]

/-- If a morphism of `S`-schemes between objects of the site generates a covering sieve, then
it induces a locally surjective map of sheafified functors of points. -/
private theorem isLocallySurjective_sheafifyMap_yonedaMap_of_singleton_cover
    (J : GrothendieckTopology C) [HasSheafify J (Type u)] (F : C ⥤ Over S) (hF : F.Full)
    {A B : Over S} (f : A ⟶ B) (X Y : C) (eA : F.obj X ≅ A) (eB : F.obj Y ≅ B)
    (a : X ⟶ Y) (ha : F.map a ≫ eB.hom = eA.hom ≫ f)
    (hcover : Sieve.generate (Presieve.singleton a) ∈ J Y) :
    Sheaf.IsLocallySurjective
      ((presheafToSheaf J (Type u)).map (F.op.whiskerLeft (yoneda.map f))) := by
  let : F.Full := hF
  have : Presheaf.IsLocallySurjective J (F.op.whiskerLeft (yoneda.map f)) := by
    refine ⟨fun {Z} s ↦ J.superset_covering ?_
      (J.pullback_stable (F.preimage (s ≫ eB.inv : F.obj Z ⟶ F.obj Y)) hcover)⟩
    rintro W c ⟨X', d, k, ⟨rfl⟩, hdk⟩
    refine ⟨F.map d ≫ eA.hom, ?_⟩
    change (F.map d ≫ eA.hom) ≫ f = F.map c ≫ s
    rw [Category.assoc, ← ha, ← F.map_comp_assoc, hdk, F.map_comp_assoc, F.map_preimage,
      Category.assoc, eB.inv_hom_id, Category.comp_id]
  have := DCAG.Sheafification.isLocallySurjective_toSheafify_type J (F.op ⋙ yoneda.obj B)
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (toSheafify_naturality J (F.op.whiskerLeft (yoneda.map f))).symm

namespace GroupoidScheme

/-- The map of quotient sheaves induced by the canonical morphism from a restricted groupoid
scheme to the original one. -/
noncomputable abbrev restrictionQuotientMap (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g) :
    quotientSheaf J F (groupoidPreRelation H.groupoid) ⟶
      quotientSheaf J F (groupoidPreRelation G) :=
  quotientSheafMap J F (groupoidPreRelation H.groupoid) (groupoidPreRelation G)
    H.hom.mapArrows H.hom.mapObjects
    (by simpa [groupoidPreRelation, PreRelation.source] using H.hom.map_source)
    (by simpa [groupoidPreRelation, PreRelation.target] using H.hom.map_target)

/-- The source of an arrow of `G` whose target lifts along `g`, as a morphism
`U' ×_{g, U, t} R ⟶ U`. -/
noncomputable abbrev restrictionReachMap (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) : pullback g G.target ⟶ G.objects :=
  pullback.snd g G.target ≫ G.source

/-- The comparison of the restricted groupoid with the restricted pre-relation is compatible with
the targets. -/
private theorem restrictionIso_target (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (H : Restriction G g) :
    (eqToHom H.arrows_eq ≫ (restrictionIso G g).hom) ≫
        PreRelation.target (AlgebraicGeometry.PreRelation.restrict (groupoidPreRelation G) g) =
      PreRelation.target (groupoidPreRelation H.groupoid) ≫ eqToHom H.objects_eq := by
  rw [PreRelation.target, PreRelation.target, ← Category.assoc, Category.assoc (eqToHom _),
    restrictionIso_relation, Category.assoc, prod.lift_fst, prod.lift_fst, H.target_eq]
  simp

/-- The comparison of the restricted groupoid with the restricted pre-relation is compatible with
the sources. -/
private theorem restrictionIso_source (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (H : Restriction G g) :
    (eqToHom H.arrows_eq ≫ (restrictionIso G g).hom) ≫
        PreRelation.source (AlgebraicGeometry.PreRelation.restrict (groupoidPreRelation G) g) =
      PreRelation.source (groupoidPreRelation H.groupoid) ≫ eqToHom H.objects_eq := by
  rw [PreRelation.source, PreRelation.source, ← Category.assoc, Category.assoc (eqToHom _),
    restrictionIso_relation, Category.assoc, prod.lift_snd, prod.lift_snd, H.source_eq]
  simp

end GroupoidScheme

/-- A map between the relations of two isomorphic pre-relations which is compatible with `a` is,
read backwards, compatible with the inverse. -/
private theorem inv_comp_eq_of_comp_eq {D : Type*} [Category D] {R R' U U' : D} (r : R ≅ R')
    (f : U ≅ U') {a : R ⟶ U} {b : R' ⟶ U'} (h : r.hom ≫ b = a ≫ f.hom) :
    r.inv ≫ a = b ≫ f.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, f.hom_inv_id, Category.comp_id]

/-- The quotient sheaf of a restricted groupoid scheme agrees with the quotient sheaf of the
restricted pre-relation. -/
noncomputable def groupoidRestrictionQuotientIso (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : GroupoidScheme.Restriction G g) :
    quotientSheaf J F (groupoidPreRelation H.groupoid) ≅
      quotientSheaf J F (PreRelation.restrict (groupoidPreRelation G) g) :=
  let r := eqToIso H.arrows_eq ≪≫ restrictionIso G g
  let f := eqToIso H.objects_eq
  quotientSheafMapIso J F _ _ r.hom f.hom r.inv f.inv
    (by exact GroupoidScheme.restrictionIso_source G g H)
    (by exact GroupoidScheme.restrictionIso_target G g H)
    (by exact inv_comp_eq_of_comp_eq r f (GroupoidScheme.restrictionIso_source G g H))
    (by exact inv_comp_eq_of_comp_eq r f (GroupoidScheme.restrictionIso_target G g H))
    f.hom_inv_id f.inv_hom_id

/-- The restriction map of quotient sheaves of a groupoid scheme is the comparison with the
restricted relation followed by the restriction map of the relation's quotient sheaves. -/
theorem restrictionQuotientMap_factor (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : GroupoidScheme.Restriction G g) :
    GroupoidScheme.restrictionQuotientMap J F G g H =
      (groupoidRestrictionQuotientIso J F G g H).hom ≫
        restrictQuotientSheafMap J F (groupoidPreRelation G) g :=
  (quotientSheafMap_eq_of_obj_eq J F _ _ H.hom.mapArrows _ H.hom.mapObjects _ _ _ _ _
    H.mapObjects_eq).trans (quotientSheafMap_comp J F _ _ _ _ _ _ _ _ _ _ _).symm

namespace GroupoidScheme

/-- If the reach map is locally surjective after sheafification, then the map of quotient
sheaves induced by the restriction is an epimorphism. -/
private theorem epi_restrictionQuotientMap_of_reach (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g)
    (hreach : Sheaf.IsLocallySurjective ((presheafToSheaf J (Type u)).map
      (F.op.whiskerLeft (yoneda.map (restrictionReachMap G g))))) :
    Epi (restrictionQuotientMap J F G g H) := by
  let p : pullback g G.target ⟶ H.groupoid.objects :=
    pullback.fst g G.target ≫ eqToHom H.objects_eq.symm
  have hp : p ≫ H.hom.mapObjects = pullback.snd g G.target ≫ G.target := by
    rw [H.mapObjects_eq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      pullback.condition]
  have hs : H.hom.mapArrows ≫ (groupoidPreRelation G).source =
      (groupoidPreRelation H.groupoid).source ≫ H.hom.mapObjects := by
    rw [groupoidPreRelation_source, groupoidPreRelation_source, H.hom.map_source]
  have ht : H.hom.mapArrows ≫ (groupoidPreRelation G).target =
      (groupoidPreRelation H.groupoid).target ≫ H.hom.mapObjects := by
    rw [groupoidPreRelation_target, groupoidPreRelation_target, H.hom.map_target]
  have hfac : F.op.whiskerLeft (yoneda.map (restrictionReachMap G g)) ≫
      toQuotientPresheaf F (groupoidPreRelation G) =
        (F.op.whiskerLeft (yoneda.map p) ≫ toQuotientPresheaf F _) ≫
          quotientPresheafMap F (groupoidPreRelation H.groupoid) (groupoidPreRelation G)
            H.hom.mapArrows H.hom.mapObjects hs ht := by
    rw [Category.assoc, toQuotientPresheaf_comp_quotientPresheafMap, ← Category.assoc,
      ← Functor.whiskerLeft_comp, ← yoneda.map_comp, hp]
    ext X x
    have h := congrArg (fun k ↦ k.app X (x ≫ pullback.snd g G.target))
      (coequalizer.condition (sourceMap F (groupoidPreRelation G))
        (targetMap F (groupoidPreRelation G)))
    simpa [groupoidPreRelation, PreRelation.source, PreRelation.target] using h
  have := (Sheaf.isLocallySurjective_iff_epi _).1 hreach
  exact epi_of_epi_fac (((presheafToSheaf J (Type u)).map_comp _ _).symm.trans
    ((congrArg (presheafToSheaf J (Type u)).map hfac.symm).trans
      ((presheafToSheaf J (Type u)).map_comp _ _)))

/-- **Stacks 02VH.** The map from the quotient sheaf of a restricted groupoid scheme to the
quotient sheaf of the original one is injective. -/
@[stacks 02VH "injectivity of the quotient map"]
theorem mono_restrictionQuotientMap (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g) :
    Mono (restrictionQuotientMap J F G g H) := by
  rw [restrictionQuotientMap_factor]
  have := restrictQuotientSheafMap_mono J F (groupoidPreRelation G) g
    (groupoidPreRelation_isPreEquivalenceRelation G)
  infer_instance

/-- **Stacks 02VH.** If every object is locally the source of an arrow whose target lifts along
`g`, then the map of quotient sheaves induced by the restriction is bijective. -/
@[stacks 02VH "bijectivity when the reach map is surjective"]
theorem isIso_restrictionQuotientMap_of_reach (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g)
    (hreach : Sheaf.IsLocallySurjective ((presheafToSheaf J (Type u)).map
      (F.op.whiskerLeft (yoneda.map (restrictionReachMap G g))))) :
    IsIso (restrictionQuotientMap J F G g H) := by
  have : Epi (restrictionQuotientMap J F G g H) :=
    epi_restrictionQuotientMap_of_reach J F G g H hreach
  have : Mono (restrictionQuotientMap J F G g H) := mono_restrictionQuotientMap J F G g H
  exact isIso_of_mono_of_epi (restrictionQuotientMap J F G g H)

/-- **Stacks 02VH.** If the reach map is, up to isomorphisms identifying its source and its
target with objects of the site, a singleton covering, then the map of quotient sheaves induced
by the restriction is bijective. -/
@[stacks 02VH "bijectivity when the reach map is a covering"]
theorem isIso_restrictionQuotientMap_of_reach_cover (J : GrothendieckTopology C)
    [HasSheafify J (Type u)] (F : C ⥤ Over S) (hF : F.Full) (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) (H : Restriction G g)
    (X Y : C) (eX : F.obj X ≅ pullback g G.target) (eY : F.obj Y ≅ G.objects)
    (a : X ⟶ Y) (ha : F.map a ≫ eY.hom = eX.hom ≫ restrictionReachMap G g)
    (hcover : Sieve.generate (Presieve.singleton a) ∈ J Y) :
    IsIso (restrictionQuotientMap J F G g H) :=
  isIso_restrictionQuotientMap_of_reach J F G g H
    (isLocallySurjective_sheafifyMap_yonedaMap_of_singleton_cover J F hF
      (restrictionReachMap G g) X Y eX eY a ha hcover)

end GroupoidScheme

end AlgebraicGeometry

end
