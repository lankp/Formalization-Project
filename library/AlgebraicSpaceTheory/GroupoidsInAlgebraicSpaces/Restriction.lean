/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.PreEquivalenceRelation

/-!
# Restricting a pre-relation, and the quotient sheaf of the restriction

The restriction of a pre-relation `j : R ⟶ U ×_Z U` along `g : U' ⟶ U` is its base change along
`U' ×_Z U' ⟶ U ×_Z U`.  Relations, pre-equivalence relations and equivalence relations restrict to
such.  For a pre-equivalence relation the map `U'/R' ⟶ U/R` of quotient sheaves is injective, and an
isomorphism if `g` is locally surjective for the fppf topology.

## Main definitions

* `AlgebraicGeometry.Space.PreRelation.restriction`, `AlgebraicGeometry.Space.PreRelation.restrict`:
  the restriction of a pre-relation.
* `AlgebraicGeometry.Space.restrictQuotientSheafMap`: the map `U'/R' ⟶ U/R`.

## Main results

* `AlgebraicGeometry.Space.PreRelation.isPreEquivalenceRelation_restrict` and
  `AlgebraicGeometry.Space.PreRelation.isEquivalenceRelation_restrict`
* `AlgebraicGeometry.Space.mono_restrictQuotientSheafMap`
* `AlgebraicGeometry.Space.isIso_restrictQuotientSheafMap`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043D, 043E, 046P
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable {site : BigFppfSite.{u}} {S : Scheme.{u}} {hS : site.Contains S}
  {Z : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u}

/-! ### Restriction of a pre-relation -/

namespace PreRelation

variable {R U U' : Over Z} (j : PreRelation R U)

/-- The presheaf over `Z` of the restriction of a pre-relation `j` along `g`: the pullback of `j`
along `g ×_Z g`. -/
noncomputable abbrev restriction (g : U' ⟶ U) : Over Z :=
  pullback (prod.map g g) j

/-- **Stacks 043D.** The restriction of a pre-relation along a morphism `g : U' ⟶ U` over `Z`. -/
@[stacks 043D "the restricted pre-relation",
  stacks 043E "the restriction `R|_{U'}` of a pre-relation along `g : U' ⟶ U`"]
noncomputable abbrev restrict (g : U' ⟶ U) : PreRelation (restriction j g) U' :=
  pullback.fst (prod.map g g) j

add_to_stacks 043D "preservation of relations" CategoryTheory.Limits.pullback.fst_of_mono

/-- The target map of the restriction, followed by `g`. -/
private theorem restrict_target_comp (g : U' ⟶ U) :
    (restrict j g).target ≫ g = pullback.snd (prod.map g g) j ≫ j.target := by
  simp [← pullback.condition_assoc]

/-- The source map of the restriction, followed by `g`. -/
private theorem restrict_source_comp (g : U' ⟶ U) :
    (restrict j g).source ≫ g = pullback.snd (prod.map g g) j ≫ j.source := by
  simp [← pullback.condition_assoc]

/-- Test points of `U'` are related by the restriction if and only if their images in `U` are
related. -/
theorem rel_restrict_iff (g : U' ⟶ U) {T : BigFppfOver site S hS} {b : yoneda.obj T ⟶ Z}
    {x y : TestPoint T b U'} :
    (restrict j g).Rel b x y ↔ j.Rel b (mapTestPoint g x) (mapTestPoint g y) := by
  rw [rel_iff, rel_iff]
  constructor
  · rintro ⟨r, h₁, h₂⟩
    refine ⟨r ≫ pullback.snd (prod.map g g) j, ?_, ?_⟩
    · rw [Category.assoc, ← restrict_target_comp, ← Category.assoc, h₁]
      exact Over.OverMorphism.ext rfl
    · rw [Category.assoc, ← restrict_source_comp, ← Category.assoc, h₂]
      exact Over.OverMorphism.ext rfl
  · rintro ⟨r, h₁, h₂⟩
    have h : prod.lift (Over.homMk x.1 x.2) (Over.homMk y.1 y.2) ≫ prod.map g g = r ≫ j := by
      apply prod.hom_ext
      · rw [Category.assoc r, h₁]
        exact Over.OverMorphism.ext (by simp [mapTestPoint])
      · rw [Category.assoc r, h₂]
        exact Over.OverMorphism.ext (by simp [mapTestPoint])
    exact ⟨pullback.lift _ r h, by simp, by simp⟩

/-- Sections of `U'` are related by the restriction if their images in `U` are related. -/
theorem sectionRel_restrict (g : U' ⟶ U) {T : BigFppfOver site S hS} {x y : U'.left.obj (op T)}
    (h : j.SectionRel T (g.left.app (op T) x) (g.left.app (op T) y)) :
    (restrict j g).SectionRel T x y := by
  have hg (z : U'.left.obj (op T)) : yonedaEquiv.symm (g.left.app (op T) z) ≫ U.hom =
      yonedaEquiv.symm z ≫ U'.hom := by
    rw [← yonedaEquiv_symm_naturality_right, Category.assoc, Over.w]
  have hb : yonedaEquiv.symm y ≫ U'.hom = yonedaEquiv.symm x ≫ U'.hom := by
    rw [← hg, ← hg, j.base_eq_of_sectionRel h]
  have h' : (restrict j g).Rel _ ⟨yonedaEquiv.symm y, hb⟩ ⟨yonedaEquiv.symm x, rfl⟩ :=
    (rel_restrict_iff j g).2 (j.sectionRel_iff_rel.1
      (by simpa [mapTestPoint, yonedaEquiv_comp] using h))
  simpa using (restrict j g).sectionRel_iff_rel.2 h'

/-- **Stacks 043D.** Restriction preserves pre-equivalence relations. -/
@[stacks 043D "preservation of pre-equivalence relations"]
theorem isPreEquivalenceRelation_restrict (g : U' ⟶ U) (hj : IsPreEquivalenceRelation j) :
    IsPreEquivalenceRelation (restrict j g) := fun T b ↦
  ⟨fun _ ↦ (rel_restrict_iff j g).2 ((hj T b).refl _),
    fun h ↦ (rel_restrict_iff j g).2 ((hj T b).symm ((rel_restrict_iff j g).1 h)),
    fun h h' ↦ (rel_restrict_iff j g).2
      ((hj T b).trans ((rel_restrict_iff j g).1 h) ((rel_restrict_iff j g).1 h'))⟩

/-- **Stacks 043D.** Restriction preserves equivalence relations. -/
@[stacks 043D "preservation of equivalence relations"]
instance isEquivalenceRelation_restrict (g : U' ⟶ U)
    [hj : IsEquivalenceRelation j.target j.source] :
    IsEquivalenceRelation (restrict j g).target (restrict j g).source := by
  rw [isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation] at hj ⊢
  have : Mono j := hj.1
  exact ⟨inferInstance, isPreEquivalenceRelation_restrict j g hj.2⟩

end PreRelation

/-! ### The quotient sheaf of a restricted pre-relation -/

variable {R U U' : Over Z}

/-- The map from the quotient sheaf of the restriction of a pre-relation along `g` to that of the
pre-relation, induced by `g`. -/
noncomputable def restrictQuotientSheafMap (j : PreRelation R U) (g : U' ⟶ U) :
    quotientSheaf (PreRelation.restrict j g) ⟶ quotientSheaf j :=
  quotientSheafDesc (PreRelation.restrict j g) (quotientSheaf j)
    (g.left ≫ toQuotientSheaf j) (by
      have ht : (PreRelation.restrict j g).target.left ≫ g.left =
          (pullback.snd (prod.map g g) j).left ≫ j.target.left :=
        congrArg (·.left) (PreRelation.restrict_target_comp j g)
      have hs : (PreRelation.restrict j g).source.left ≫ g.left =
          (pullback.snd (prod.map g g) j).left ≫ j.source.left :=
        congrArg (·.left) (PreRelation.restrict_source_comp j g)
      rw [← Category.assoc, ← Category.assoc, ht, hs, Category.assoc, Category.assoc,
        target_comp_toQuotientSheaf])

/-- The map of quotient sheaves restricts to `g` on `U'`. -/
private theorem toQuotientSheaf_restrictQuotientSheafMap (j : PreRelation R U) (g : U' ⟶ U) :
    toQuotientSheaf (PreRelation.restrict j g) ≫ (restrictQuotientSheafMap j g).hom =
      g.left ≫ toQuotientSheaf j :=
  toQuotientSheaf_quotientSheafDesc _ _ _ _

/-- Sections of `U'` with the same image in `U/R` have the same image in `U'/R'`. -/
private theorem toQuotientSheaf_restrict_eq (j : PreRelation R U) (g : U' ⟶ U)
    (hj : IsPreEquivalenceRelation j) (T : BigFppfOver site S hS) {a b : U'.left.obj (op T)}
    (h : (toQuotientSheaf j).app (op T) (g.left.app (op T) a) =
      (toQuotientSheaf j).app (op T) (g.left.app (op T) b)) :
    (toQuotientSheaf (PreRelation.restrict j g)).app (op T) a =
      (toQuotientSheaf (PreRelation.restrict j g)).app (op T) b := by
  obtain ⟨E, hE, hrel⟩ := (toQuotientSheaf_app_eq_iff j hj T _ _).1 h
  refine (toQuotientSheaf_app_eq_iff _
    (PreRelation.isPreEquivalenceRelation_restrict j g hj) T a b).2 ⟨E, hE, fun i ↦ ?_⟩
  obtain ⟨r, hs, ht⟩ := hrel i
  obtain ⟨r', hs', ht'⟩ := PreRelation.sectionRel_restrict j g (x := U'.left.map (E.f i).op a)
    (y := U'.left.map (E.f i).op b)
    ⟨r, by rw [← hs, NatTrans.naturality_apply], by rw [← ht, NatTrans.naturality_apply]⟩
  exact ⟨r', hs'.symm, ht'.symm⟩

/-- **Stacks 046P.** The map from the quotient sheaf of the restriction of a pre-equivalence
relation to that of the relation is injective. -/
@[stacks 046P "injectivity"]
theorem mono_restrictQuotientSheafMap (j : PreRelation R U) (g : U' ⟶ U)
    (hj : IsPreEquivalenceRelation j) : Mono (restrictQuotientSheafMap j g) := by
  let J := BigFppfOver.topology site S hS
  let q := restrictQuotientSheafMap j g
  have := isLocallySurjective_toQuotientSheaf (PreRelation.restrict j g)
  suffices h : Mono q.hom from Sheaf.Hom.mono_of_presheaf_mono J (Type u) q
  refine (NatTrans.mono_iff_mono_app _).2 fun T ↦ (CategoryTheory.mono_iff_injective _).2 ?_
  intro x y hxy
  refine (quotientSheaf _).property.isSeparated T.unop _ (J.intersection_covering
    (Presheaf.imageSieve_mem J (toQuotientSheaf (PreRelation.restrict j g)) x)
    (Presheaf.imageSieve_mem J (toQuotientSheaf (PreRelation.restrict j g)) y)) x y ?_
  rintro Y f ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have hq (c : U'.left.obj (op Y)) : (toQuotientSheaf j).app (op Y) (g.left.app (op Y) c) =
      q.hom.app (op Y) ((toQuotientSheaf (PreRelation.restrict j g)).app (op Y) c) :=
    (congrArg (fun k ↦ k.app (op Y) c) (toQuotientSheaf_restrictQuotientSheafMap j g)).symm
  refine ha.symm.trans ((toQuotientSheaf_restrict_eq j g hj Y ?_).trans hb)
  rw [hq, hq, ha, hb]
  exact (NatTrans.naturality_apply q.hom f.op x).trans
    ((congrArg _ hxy).trans (NatTrans.naturality_apply q.hom f.op y).symm)

/-- **Stacks 046P.** If `g` is locally surjective for the fppf topology, then the map from the
quotient sheaf of the restriction of a pre-equivalence relation to that of the relation is an
isomorphism. -/
@[stacks 046P "isomorphism under surjectivity"]
theorem isIso_restrictQuotientSheafMap (j : PreRelation R U) (g : U' ⟶ U)
    (hj : IsPreEquivalenceRelation j)
    (hg : Presheaf.IsLocallySurjective (BigFppfOver.topology site S hS) g.left) :
    IsIso (restrictQuotientSheafMap j g) := by
  let J := BigFppfOver.topology site S hS
  have := isLocallySurjective_toQuotientSheaf j
  have : Presheaf.IsLocallySurjective J (restrictQuotientSheafMap j g).hom :=
    Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
      (toQuotientSheaf_restrictQuotientSheafMap j g)
  have : Epi (restrictQuotientSheafMap j g) := (Sheaf.isLocallySurjective_iff_epi _).1 this
  have := mono_restrictQuotientSheafMap j g hj
  exact isIso_of_mono_of_epi _

end AlgebraicGeometry.Space

end
