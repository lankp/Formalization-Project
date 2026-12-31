/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/More/FinitePart/
UniversalOpenGroupoidStructure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.Groupoid
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidTranslate
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.FinitePart.GroupoidTwist
public import Preliminaries.Tags.StacksAttribute

/-!
# The source and the target of the finite part of a groupoid in algebraic spaces

Let `(U, R, s, t, c, e, i)` be a groupoid in algebraic spaces over `B` whose source and target
are separated and locally of finite type, and let `(U', Z_univ)` be the two structure spaces of
its finite part, recorded in `AlgebraicGeometry.Space.FinitePartUniversalOpen`. They are the
objects and arrows of a groupoid in algebraic spaces `(U', Z_univ, s', t', c', e', i')` over `B`,
with a canonical morphism of groupoids to `(U, R, s, t, c, e, i)` ([Stacks, Tag 04RU], (3)).

On the functor of points a section of `Z_univ` over a test space `T` is a triple `(u, Z, z)`
where `u : T ⟶ U`, where `Z ⊂ R ×_{s, U, u} T` is an open and closed subspace finite over `T`
through which the unit section factors, and where `z : T ⟶ R` is a section of `R` with
`s ∘ z = u` which factors through `Z`. In those terms the source is `(u, Z, z) ↦ (u, Z)`, the map
to `R` of the morphism of groupoids is `(u, Z, z) ↦ z`, the target is
`(u, Z, z) ↦ (t ∘ z, c(Z, i ∘ z))` and the composition is
`((u₁, Z₁, z₁), (u₂, Z₂, z₂)) ↦ (u₂, Z₂, c(z₁, z₂))`.

This file builds the first three of those four morphisms: the source `s'`, which is finite, the
map `Z_univ ⟶ R` on arrows, and the target `t'`, together with the two squares they form with
the source and the target of the given groupoid over the étale projection `g : U' ⟶ U`, and the
structure morphisms of `U'` and of `Z_univ` over `B`. The composition is
`AlgebraicGeometry.Space.FinitePartUniversalOpen.comp`.

## Main definitions

* `AlgebraicGeometry.Space.FinitePartUniversalOpen.arrows`: the arrow space `Z_univ` of the
  finite part, read as an algebraic space over `S`.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.source`: the source morphism `s'`.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.arrowMap`: the morphism `Z_univ ⟶ R` on
  arrows of the canonical morphism of groupoids.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.sourcePair` and
  `AlgebraicGeometry.Space.FinitePartUniversalOpen.targetPair`: the pair `(u, Z)` over `Z_univ`
  obtained from the universal pair by base change along `s'`, and its twist
  `(t ∘ z, c(Z, i ∘ z))` by the tautological arrow, which is the value the target has to take.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.target`: the target morphism `t'`.

## Main results

* `AlgebraicGeometry.Space.FinitePartUniversalOpen.source_finite`: the source morphism `s'` is
  finite.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.arrowMap_comp_source` and
  `AlgebraicGeometry.Space.FinitePartUniversalOpen.arrowMap_comp_target`: the two squares which
  say that `(g, arrowMap)` is compatible with the source and with the target.
* `AlgebraicGeometry.Space.FinitePartUniversalOpen.targetPair_containsUnit`: the twisted pair
  contains the unit, which is what makes the target land in `U'` and not merely in the finite
  part of the source.
* `AlgebraicGeometry.Space.containsSection_restrict`: a pair over an algebraic space whose unit
  section factors through its open subspace restricts, at every section over a test scheme, to a
  pair with the same property.

## Implementation notes

`Z_univ` is an algebraic space because it is an open subspace of the fibre product
`R ×_{s, U, g} U'`. The field `universalOpen_base` identifies the base of the universal pair with
`g`; the base of the universal pair, rather than `g`, is written throughout, so that no fibre
product is transported along an equality of morphisms.

The target is built in three steps. The pair `(u, Z)` over `Z_univ` is the base change of the
universal pair along `s'`. The twisted pair is its image under the isomorphism `c(-, i ∘ z)` of
`library/AlgebraicSpaceTheory/MoreOnGroupoidsInSpaces/More/FinitePart/GroupoidTwist.lean`; it
contains the unit because `c(e(t ∘ z), z) = z`. The target is the morphism that classifies the
twisted pair by `AlgebraicGeometry.Space.finiteOpenSubspaceEquiv`, read in `U'` through
`objectsEquiv`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

section Presheaf

variable {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

/-! ### The finite part presheaf, read on an algebraic space

Three facts about the universal property `AlgebraicGeometry.Space.finiteOpenSubspaceEquiv` of
the finite part presheaf which are needed to classify a pair by a morphism of algebraic spaces:
the base of the classified pair is the morphism to the base of the finite part presheaf, the
canonical morphism of ambient fibre products does not move the component in the source of the
given morphism, and a pair whose unit section factors through its open subspace restricts to
pairs over test schemes with the same property.
-/

/-- The base of the pair classified by a morphism to the finite part presheaf is that morphism
followed by the projection of the finite part presheaf to the base. -/
public theorem finiteOpenSubspaceEquiv_toBase
    {X Y T : AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y)
    (v : T.obj ⟶ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).toFunctor) :
    ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom =
      v ≫ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).baseMap := by
  ext V x
  have hs := (finiteOpenSubspaceEquiv C S hS f T).2 v V.unop (yonedaEquiv.symm x)
  have hb := congrArg yonedaEquiv hs.1
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at hb
  have hp := congrArg yonedaEquiv
    ((AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).baseMap_spec V.unop
      (v.app V x))
  exact hb.symm.trans (by simpa using hp.symm)

/-- A pair over an algebraic space whose unit section factors through its open subspace
restricts, at every section over a test scheme, to a pair with the same property. This is the
descent step which lets a morphism classifying such a pair be lifted into the
section-containing part of the finite part presheaf. -/
public theorem containsSection_restrict
    {X Y T : AlgebraicGeometry.AlgebraicSpaces C S hS} (f : X ⟶ Y) (σ : Y ⟶ X)
    (hσ : σ.hom ≫ f.hom = 𝟙 Y.obj)
    (v : T.obj ⟶ (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).toFunctor)
    (hv : AlgebraicGeometry.Space.ContainsSection C S hS f σ hσ
      ((finiteOpenSubspaceEquiv C S hS f T).1 v))
    (V : AlgebraicGeometry.BigFppfOver C S hS) (x : T.obj.obj (Opposite.op V)) :
    AlgebraicGeometry.Space.ContainsSection C S hS f σ hσ
      ((AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS f).sections V
        (v.app (Opposite.op V) x)) := by
  obtain ⟨σp, hσp⟩ := hv
  let g : AlgebraicGeometry.schemeSpace V ⟶ T :=
    ObjectProperty.homMk (yonedaEquiv.symm x)
  have hg : yonedaEquiv g.hom = x := Equiv.apply_symm_apply _ _
  have hspec := (finiteOpenSubspaceEquiv C S hS f T).2 v V g.hom
  rw [hg] at hspec
  obtain ⟨hbase, j, hpb, hjsnd⟩ := hspec
  have hσpfst : σp ≫ ((finiteOpenSubspaceEquiv C S hS f T).1 v).subspace.ι ≫
      pullback.fst ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom f.hom = 𝟙 T.obj := by
    rw [← Category.assoc, hσp, pullback.lift_fst]
  have hσpsnd : σp ≫ ((finiteOpenSubspaceEquiv C S hS f T).1 v).subspace.ι ≫
      pullback.snd ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom f.hom =
      ((finiteOpenSubspaceEquiv C S hS f T).1 v).toBase.hom ≫ σ.hom := by
    rw [← Category.assoc, hσp, pullback.lift_snd]
  refine ⟨hpb.lift (𝟙 (AlgebraicGeometry.schemeSpace V).obj)
    (g.hom ≫ σp) ?_, ?_⟩
  · rw [Category.id_comp, Category.assoc, hσpfst, Category.comp_id]
  · apply pullback.hom_ext
    · rw [Category.assoc, hpb.lift_fst, pullback.lift_fst]
    · rw [Category.assoc, ← hjsnd, ← Category.assoc, hpb.lift_snd, Category.assoc, hσpsnd,
        pullback.lift_snd, ← Category.assoc]
      exact congrArg (fun k => k ≫ σ.hom) hbase.symm

end Presheaf

namespace FinitePartUniversalOpen

variable {C : AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B : AlgebraicGeometry.AlgebraicSpaces C S hS}
  {G : AlgebraicGeometry.GroupoidInAlgebraicSpaces C S hS B}

/-- The arrow space `Z_univ` of the finite part of a groupoid in algebraic spaces, read as an
algebraic space over `S`: the universal finite open subspace of `R ×_{s, U, g} U'`, which is an
algebraic space because it is an open subspace. -/
public def arrows (F : FinitePartUniversalOpen G) :
    AlgebraicGeometry.AlgebraicSpaces C S hS :=
  ⟨F.universalOpen.subspace.toFunctor, F.universalOpen.isOpen.1⟩

/-- The source morphism `s' : Z_univ ⟶ U'` of the finite part: on points it sends a triple
`(u, Z, z)` to the pair `(u, Z)`, so it is the first projection of the ambient fibre product
`R ×_{s, U, g} U'` restricted to `Z_univ`. -/
public def source (F : FinitePartUniversalOpen G) : F.arrows ⟶ F.objects :=
  ObjectProperty.homMk
    (F.universalOpen.subspace.ι ≫ pullback.fst F.universalOpen.toBase.hom G.source.hom)

/-- The morphism `Z_univ ⟶ R` on arrows of the canonical morphism of groupoids: on points it
sends a triple `(u, Z, z)` to `z`, so it is the second projection of the ambient fibre product
`R ×_{s, U, g} U'` restricted to `Z_univ`. -/
public def arrowMap (F : FinitePartUniversalOpen G) : F.arrows ⟶ G.arrows :=
  ObjectProperty.homMk
    (F.universalOpen.subspace.ι ≫ pullback.snd F.universalOpen.toBase.hom G.source.hom)

/-- The source morphism of the finite part is finite: it is the projection to `U'` of the
universal finite open subspace. -/
public theorem source_finite (F : FinitePartUniversalOpen G) :
    AlgebraicGeometry.Space.IsFinite C S hS F.source.hom :=
  F.universalOpen.finite_projection

/-- **Stacks 04RU, part of clause (3).** The source morphism `s'` of the finite part and the
map `Z_univ ⟶ R` on arrows commute with the source `s` of the given groupoid and the étale
projection `g : U' ⟶ U`: on points both composites send `(u, Z, z)` to `u = s ∘ z`. This is the
square over the source of the canonical morphism of groupoids of Stacks 04RU. -/
public theorem arrowMap_comp_source (F : FinitePartUniversalOpen G) :
    F.arrowMap ≫ G.source = F.source ≫ F.objectProjection := by
  apply ObjectProperty.hom_ext
  have hbase : F.objectProjection.hom = F.universalOpen.toBase.hom :=
    congrArg (fun k : F.objects ⟶ G.objects => k.hom) F.universalOpen_base.symm
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hbase]
  change F.universalOpen.subspace.ι ≫
      pullback.snd F.universalOpen.toBase.hom G.source.hom ≫ G.source.hom =
    (F.universalOpen.subspace.ι ≫
      pullback.fst F.universalOpen.toBase.hom G.source.hom) ≫ F.universalOpen.toBase.hom
  rw [Category.assoc, pullback.condition]

/-- The source morphism composed with the base of the universal pair is the base of the given
groupoid's source along the tautological arrow. -/
public theorem arrowMap_comp_source' (F : FinitePartUniversalOpen G) :
    F.arrowMap ≫ G.source = F.source ≫ F.universalOpen.toBase :=
  F.arrowMap_comp_source.trans
    (congrArg (fun k : F.objects ⟶ G.objects => F.source ≫ k) F.universalOpen_base.symm)

/-- The pair over `Z_univ` obtained from the universal pair by base change along the source
morphism `s'`: on points it sends a triple `(u, Z, z)` to the pair `(u, Z)`, read over `Z_univ`
itself. This is the pair which the twisting isomorphism carries to the value of the target. -/
public def sourcePair (F : FinitePartUniversalOpen G) :
    AlgebraicGeometry.Space.FiniteOpenSubspace C S hS G.source F.arrows where
  toBase := F.source ≫ F.universalOpen.toBase
  subspace := F.universalOpen.subspace.preimage
    (AlgebraicGeometry.Space.baseChangeAmbientMap C S hS G.source F.universalOpen.toBase
      F.source)
  isOpen := AlgebraicGeometry.Space.isOpenSubspace_preimage C S hS _ _
    (AlgebraicGeometry.isAlgebraicSpace_pullback C S hS F.universalOpen.toBase.hom
      G.source.hom F.objects.property G.arrows.property G.objects.property)
    (AlgebraicGeometry.isAlgebraicSpace_pullback C S hS
      (F.source ≫ F.universalOpen.toBase).hom G.source.hom F.arrows.property
      G.arrows.property G.objects.property)
    F.universalOpen.isOpen
  finite_projection := AlgebraicGeometry.Space.isFinite_of_isPullback C S hS
    ((CategoryTheory.Subfunctor.isPullback_preimage _ _).paste_vert
      (AlgebraicGeometry.Space.isPullback_baseChangeAmbientMap C S hS G.source
        F.universalOpen.toBase F.source))
    F.universalOpen.finite_projection

/-- **The pair `(t ∘ z, c(Z, i ∘ z))`** over `Z_univ`, which is the value that the target
morphism `t'` of the finite part has to classify: the base change of the universal pair along
the source, twisted by the tautological arrow `z : Z_univ ⟶ R`. -/
public def targetPair (F : FinitePartUniversalOpen G) :
    AlgebraicGeometry.Space.FiniteOpenSubspace C S hS G.source F.arrows :=
  AlgebraicGeometry.Space.FiniteOpenSubspace.ofAmbientIso C S hS F.sourcePair
    (F.arrowMap ≫ G.target)
    (twistIso G F.arrowMap (F.source ≫ F.universalOpen.toBase) (F.arrowMap ≫ G.target)
      F.arrowMap_comp_source' rfl)
    (twistIso_hom_fst G F.arrowMap (F.source ≫ F.universalOpen.toBase)
      (F.arrowMap ≫ G.target) F.arrowMap_comp_source' rfl)

/-- The base of the target pair is `t ∘ z`, the target of the given groupoid along the
tautological arrow. -/
public theorem targetPair_toBase (F : FinitePartUniversalOpen G) :
    F.targetPair.toBase = F.arrowMap ≫ G.target := rfl

/-- The tautological section of the ambient fibre product of the base-changed pair: on points
it sends a triple `(u, Z, z)` to the section `((u, Z, z), z)`. -/
public def tautologicalSection (F : FinitePartUniversalOpen G) :
    F.arrows.obj ⟶ pullback (F.source ≫ F.universalOpen.toBase).hom G.source.hom :=
  pullback.lift (𝟙 F.arrows.obj) F.arrowMap.hom (by
    rw [Category.id_comp]
    exact (congrArg (fun k : F.arrows ⟶ G.objects => k.hom) F.arrowMap_comp_source').symm)

/-- The tautological section is a section over `Z_univ`. -/
public theorem tautologicalSection_fst (F : FinitePartUniversalOpen G) :
    F.tautologicalSection ≫
        pullback.fst (F.source ≫ F.universalOpen.toBase).hom G.source.hom =
      𝟙 F.arrows.obj :=
  pullback.lift_fst _ _ _

/-- The arrow component of the tautological section is the tautological arrow. -/
public theorem tautologicalSection_snd (F : FinitePartUniversalOpen G) :
    F.tautologicalSection ≫
        pullback.snd (F.source ≫ F.universalOpen.toBase).hom G.source.hom =
      F.arrowMap.hom :=
  pullback.lift_snd _ _ _

/-- The tautological section is the inclusion of `Z_univ` into the ambient fibre product of
the universal pair, read after base change along the source. -/
public theorem tautologicalSection_comp_baseChangeAmbientMap (F : FinitePartUniversalOpen G) :
    F.tautologicalSection ≫ AlgebraicGeometry.Space.baseChangeAmbientMap C S hS G.source
        F.universalOpen.toBase F.source =
      F.universalOpen.subspace.ι := by
  apply pullback.hom_ext
  · rw [Category.assoc, (AlgebraicGeometry.Space.isPullback_baseChangeAmbientMap C S hS
      G.source F.universalOpen.toBase F.source).w, ← Category.assoc,
      F.tautologicalSection_fst, Category.id_comp]
    rfl
  · rw [Category.assoc, baseChangeAmbientMap_comp_snd]
    exact F.tautologicalSection_snd

/-- The tautological section factors through the open subspace of the base-changed pair: this
is the statement that the arrow `z` of a triple `(u, Z, z)` lies in `Z`. -/
public theorem tautologicalSection_mem (F : FinitePartUniversalOpen G)
    (V : (AlgebraicGeometry.BigFppfOver C S hS)ᵒᵖ) (y : F.arrows.obj.obj V) :
    F.tautologicalSection.app V y ∈ F.sourcePair.subspace.obj V := by
  change (AlgebraicGeometry.Space.baseChangeAmbientMap C S hS G.source
    F.universalOpen.toBase F.source).app V (F.tautologicalSection.app V y) ∈
      F.universalOpen.subspace.obj V
  rw [show (AlgebraicGeometry.Space.baseChangeAmbientMap C S hS G.source
      F.universalOpen.toBase F.source).app V (F.tautologicalSection.app V y) =
      F.universalOpen.subspace.ι.app V y from
      congrArg (fun k => k.app V y) F.tautologicalSection_comp_baseChangeAmbientMap]
  exact y.property

/-- The unit section of the ambient fibre product of the target pair: on points it sends a
triple `(u, Z, z)` to the section `((u, Z, z), e(t ∘ z))`, which is the section whose
factorization through the open subspace of the target pair is required of a pair in the finite
part containing the unit. -/
public def targetUnitSection (F : FinitePartUniversalOpen G) :
    F.arrows.obj ⟶ pullback (F.arrowMap ≫ G.target).hom G.source.hom :=
  pullback.lift (𝟙 F.arrows.obj) ((F.arrowMap ≫ G.target).hom ≫ F.unit.hom) (by
    simp only [Category.id_comp, Category.assoc, F.unit_source, Category.comp_id])

/-- The unit section of the target pair is a section over `Z_univ`. -/
private theorem targetUnitSection_fst (F : FinitePartUniversalOpen G) :
    F.targetUnitSection ≫ pullback.fst (F.arrowMap ≫ G.target).hom G.source.hom =
      𝟙 F.arrows.obj :=
  pullback.lift_fst _ _ _

/-- The arrow component of the unit section is the unit at `t ∘ z`. -/
private theorem targetUnitSection_snd (F : FinitePartUniversalOpen G) :
    F.targetUnitSection ≫ pullback.snd (F.arrowMap ≫ G.target).hom G.source.hom =
      (F.arrowMap ≫ G.target).hom ≫ F.unit.hom :=
  pullback.lift_snd _ _ _

private theorem targetUnitSection_comp_untwistMap_aux1 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {B : AlgebraicSpaces C S hS} {G : GroupoidInAlgebraicSpaces C S hS B}
    {F : FinitePartUniversalOpen G} {V : (BigFppfOver C S hS)ᵒᵖ} {y : F.arrows.obj.obj V}
    (hfstUp : (pullback.fst G.source.hom G.target.hom).app V
      ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
      (F.targetUnitSection.app V y)) =
      G.toGroupoidInFunctors.identity V (G.target.hom.app V (F.arrowMap.hom.app V y)))
    (hsndUp : (pullback.snd G.source.hom G.target.hom).app V
      ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
      (F.targetUnitSection.app V y)) = F.arrowMap.hom.app V y)
    (hcondUp : (ConcreteCategory.hom (G.source.hom.app V))
        ((ConcreteCategory.hom ((pullback.fst G.source.hom G.target.hom).app V))
          ((ConcreteCategory.hom ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V))
            ((ConcreteCategory.hom (F.targetUnitSection.app V)) y))) =
      (ConcreteCategory.hom (G.target.hom.app V))
        ((ConcreteCategory.hom ((pullback.snd G.source.hom G.target.hom).app V))
          ((ConcreteCategory.hom ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V))
            ((ConcreteCategory.hom (F.targetUnitSection.app V)) y))))
    (hid : G.source.hom.app V (G.toGroupoidInFunctors.identity V
      (G.target.hom.app V (F.arrowMap.hom.app V y))) =
      G.target.hom.app V (F.arrowMap.hom.app V y)) :
    (ConcreteCategory.hom
            ((F.targetUnitSection ≫
                  untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl ≫ G.comp.hom).app
              V)).toFun
        y =
      (ConcreteCategory.hom (F.arrowMap.hom.app V)).toFun y := by
  change G.comp.hom.app V
      ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
        (F.targetUnitSection.app V y)) = F.arrowMap.hom.app V y
  exact ((comp_hom_app G V _ hcondUp).trans
    (compose_congr G V _ _ _ _ hcondUp hid hfstUp hsndUp)).trans
    (compose_identity_app G V _ hid)

private theorem targetUnitSection_comp_untwistMap_aux2 {C : BigFppfSite} {S : Scheme}
    (hS : C.Contains S) {B : AlgebraicSpaces C S hS} {G : GroupoidInAlgebraicSpaces C S hS B}
    {F : FinitePartUniversalOpen G} :
    (F.targetUnitSection ≫
          untwistMap G F.arrowMap (F.source ≫ F.universalOpen.toBase) (F.arrowMap ≫ G.target)
            (arrowMap_comp_source' F) rfl) ≫
        pullback.snd (F.source ≫ F.universalOpen.toBase).hom G.source.hom =
      F.tautologicalSection ≫ pullback.snd (F.source ≫ F.universalOpen.toBase).hom
        G.source.hom := by
  rw [Category.assoc, untwistMap_snd, F.tautologicalSection_snd]
  ext V y
  have hfstU := congrArg (fun k => k.app V y) F.targetUnitSection_fst
  have hsndU : (pullback.snd (F.arrowMap ≫ G.target).hom G.source.hom).app V
      (F.targetUnitSection.app V y) =
      G.toGroupoidInFunctors.identity V (G.target.hom.app V (F.arrowMap.hom.app V y)) :=
    (congrArg (fun k => k.app V y) F.targetUnitSection_snd).trans (F.unit_identity V _)
  have hfstUp : (pullback.fst G.source.hom G.target.hom).app V
      ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
        (F.targetUnitSection.app V y)) =
      G.toGroupoidInFunctors.identity V (G.target.hom.app V (F.arrowMap.hom.app V y)) :=
    (congrArg (fun k => k.app V (F.targetUnitSection.app V y))
      (untwistPair_fst G F.arrowMap (F.arrowMap ≫ G.target) rfl)).trans hsndU
  have hsndUp : (pullback.snd G.source.hom G.target.hom).app V
      ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
        (F.targetUnitSection.app V y)) = F.arrowMap.hom.app V y :=
    (congrArg (fun k => k.app V (F.targetUnitSection.app V y))
      (untwistPair_snd G F.arrowMap (F.arrowMap ≫ G.target) rfl)).trans
      (congrArg (fun q => F.arrowMap.hom.app V q) hfstU)
  have hcondUp := pullback_condition_app G.source.hom G.target.hom V
    ((untwistPair G F.arrowMap (F.arrowMap ≫ G.target) rfl).app V
      (F.targetUnitSection.app V y))
  have hid : G.source.hom.app V (G.toGroupoidInFunctors.identity V
      (G.target.hom.app V (F.arrowMap.hom.app V y))) =
      G.target.hom.app V (F.arrowMap.hom.app V y) := by
    rwa [← hfstUp, ← hsndUp]
  exact targetUnitSection_comp_untwistMap_aux1 hS hfstUp hsndUp hcondUp hid

/-- Untwisting the unit section of the target pair gives back the tautological section: on
points this is the identity `c(e(t ∘ z), z) = z`. -/
public theorem targetUnitSection_comp_untwistMap (F : FinitePartUniversalOpen G) :
    F.targetUnitSection ≫ untwistMap G F.arrowMap (F.source ≫ F.universalOpen.toBase)
        (F.arrowMap ≫ G.target) F.arrowMap_comp_source' rfl =
      F.tautologicalSection := by
  apply pullback.hom_ext
  · rw [Category.assoc, untwistMap_fst, F.tautologicalSection_fst, F.targetUnitSection_fst]
  · exact targetUnitSection_comp_untwistMap_aux2 hS

/-- **The target pair contains the unit.** The unit section of the ambient fibre product of the
target pair factors through its open subspace, because untwisting carries it to the
tautological section, which lies in the open subspace of the base-changed pair. -/
public theorem targetPair_containsUnit (F : FinitePartUniversalOpen G) :
    AlgebraicGeometry.Space.ContainsSection C S hS G.source F.unit F.unit_source
      F.targetPair := by
  refine ⟨Subfunctor.lift F.targetUnitSection ?_, Subfunctor.lift_ι _ _⟩
  intro V y hy
  obtain ⟨y, rfl⟩ := hy
  change (untwistMap G F.arrowMap (F.source ≫ F.universalOpen.toBase)
      (F.arrowMap ≫ G.target) F.arrowMap_comp_source' rfl).app V
      (F.targetUnitSection.app V y) ∈ F.sourcePair.subspace.obj V
  rw [show (untwistMap G F.arrowMap (F.source ≫ F.universalOpen.toBase)
      (F.arrowMap ≫ G.target) F.arrowMap_comp_source' rfl).app V
      (F.targetUnitSection.app V y) = F.tautologicalSection.app V y from
    congrArg (fun k => k.app V y) F.targetUnitSection_comp_untwistMap]
  exact F.tautologicalSection_mem V y

/-- The morphism to the finite part presheaf classifying the target pair. -/
public def targetClassify (F : FinitePartUniversalOpen G) :
    F.arrows.obj ⟶
      (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS G.source).toFunctor :=
  (finiteOpenSubspaceEquiv C S hS G.source F.arrows).1.symm F.targetPair

/-- The classifying morphism of the target pair has range in the section-containing part of
the finite part presheaf, since the target pair contains the unit. -/
public theorem targetClassify_range (F : FinitePartUniversalOpen G) :
    Subfunctor.range F.targetClassify ≤
      (finitePartWithSection C S hS G.source F.unit F.unit_source).toSubfunctor := by
  intro V y hy
  obtain ⟨y, rfl⟩ := hy
  refine ((finitePartWithSection C S hS G.source F.unit F.unit_source).mem_iff V.unop _).2 ?_
  refine containsSection_restrict G.source F.unit F.unit_source F.targetClassify ?_ V.unop y
  rw [show (finiteOpenSubspaceEquiv C S hS G.source F.arrows).1 F.targetClassify =
    F.targetPair from Equiv.apply_symm_apply _ _]
  exact F.targetPair_containsUnit

/-- **Stacks 04RU, part of clause (3).** The target morphism `t' : Z_univ ⟶ U'` of the finite
part: on points it sends a triple `(u, Z, z)` to the pair `(t ∘ z, c(Z, i ∘ z))`, which is a
point of `U'` because it contains the unit. -/
public def target (F : FinitePartUniversalOpen G) : F.arrows ⟶ F.objects :=
  ObjectProperty.homMk
    (Subfunctor.lift F.targetClassify F.targetClassify_range ≫ F.objectsEquiv.inv)

/-- **Stacks 04RU, part of clause (3).** The target morphism `t'` of the finite part and the
map `Z_univ ⟶ R` on arrows commute with the target `t` of the given groupoid and the étale
projection `g : U' ⟶ U`: on points both composites send `(u, Z, z)` to `t ∘ z`. This is the
square over the target of the canonical morphism of groupoids of Stacks 04RU. -/
public theorem arrowMap_comp_target (F : FinitePartUniversalOpen G) :
    F.arrowMap ≫ G.target = F.target ≫ F.objectProjection := by
  apply ObjectProperty.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    F.objectProjection_spec]
  change F.arrowMap.hom ≫ G.target.hom =
    (Subfunctor.lift F.targetClassify F.targetClassify_range ≫ F.objectsEquiv.inv) ≫
      F.objectsEquiv.hom ≫
      (finitePartWithSection C S hS G.source F.unit F.unit_source).toSubfunctor.ι ≫
      (AlgebraicGeometry.Space.finiteOpenSubspacePresheaf C S hS G.source).baseMap
  rw [Category.assoc, ← Category.assoc F.objectsEquiv.inv, Iso.inv_hom_id, Category.id_comp,
    ← Category.assoc, Subfunctor.lift_ι,
    ← finiteOpenSubspaceEquiv_toBase G.source F.targetClassify,
    show (finiteOpenSubspaceEquiv C S hS G.source F.arrows).1 F.targetClassify =
      F.targetPair from Equiv.apply_symm_apply _ _]
  rfl

end FinitePartUniversalOpen

end AlgebraicGeometry.Space

end
