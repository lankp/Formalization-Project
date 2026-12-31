/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/CanonicalDatumAlongRefinement.lean
StacksFrontier/AlgebraicGeometry/Descent/EffectivityAlongRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.ConstructionsOfSchemes.BoundedFibreDescent.GluingPoints
public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum
public import SchemeTheory.Descent.Scheme.PullbackFunctor

/-!
# Canonical descent data along morphisms of families

Let `F` be a morphism of families of morphisms of schemes over a morphism `R ⟶ S` of their targets.
The pullback along `F` of the canonical descent datum of an `S`-scheme `W` is the canonical descent
datum of the `R`-scheme `W ×_S R`.  For a refinement, where `R = S`, a descent datum is therefore
effective if its pullback is effective and the pullback functor is fully faithful.

## Main definitions

* `AlgebraicGeometry.pullbackCompObjIso`: the isomorphism `(W ×_S Y) ×_Y X ≅ W ×_S X`.
* `AlgebraicGeometry.DescentData.isoCanonicalDatum`: a descent datum with components `W ×_S X i` and
  gluing isomorphisms over `W` is the canonical descent datum of `W`.
* `AlgebraicGeometry.pullbackFunctorCanonicalIsoOver`: the pullback of canonical descent data along
  a morphism of families.
* `AlgebraicGeometry.canonicalFamilyDescentFunctorPullbackIso`: the case of a refinement.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_of_pullback_of_refinement`: effectivity descends
  along a refinement with a fully faithful pullback functor.

## References

* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
* [Stacks Project, Tag 02VZ](https://stacks.math.columbia.edu/tag/02VZ)
* [Stacks Project, Tag 02W0](https://stacks.math.columbia.edu/tag/02W0)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

section Canonicity

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The image under `Over.map g` of a morphism of schemes over `X'` commutes with the structure
maps. -/
private lemma map_comp_structureMap {X' S' : Scheme.{u}} (g : X' ⟶ S') {A B : Over X'}
    (m : A ⟶ B) : (Over.map g).map m ≫ structureMap g B = structureMap g A :=
  Over.OverMorphism.ext (Over.w m)

/-- The compatibility of morphisms `D.obj i ⟶ W ×_S X i` with the gluing isomorphisms, in terms
of products in `Over S`. -/
private lemma gluing_comp_originalProjection (D : DescentData f) (W : Over S)
    (e : ∀ i, D.obj i ⟶ (Over.pullback (f i)).obj W) (i j : ι)
    (he : (D.gluingPullbackIso i j).hom ≫
        pullback.snd (f i) ((D.obj j).hom ≫ f j) ≫ (e j).left ≫ pullback.fst W.hom (f j) =
      pullback.fst ((D.obj i).hom ≫ f i) (f j) ≫ (e i).left ≫ pullback.fst W.hom (f i)) :
    (D.gluing i j).hom.left ≫ prod.snd ≫ (Over.map (f j)).map (e j) ≫
        CanonicalDatum.originalProjection W (f j) =
      prod.fst ≫ (Over.map (f i)).map (e i) ≫ CanonicalDatum.originalProjection W (f i) := by
  apply Over.OverMorphism.ext
  have hsnd := Over.prodLeftIsoPullback_hom_snd (Over.mk (f i))
    ((Over.map (f j)).obj (D.obj j))
  change (Over.prodLeftIsoPullback (Over.mk (f i)) ((Over.map (f j)).obj (D.obj j))).hom ≫
      pullback.snd (f i) ((D.obj j).hom ≫ f j) =
    (prod.snd : Over.mk (f i) ⨯ (Over.map (f j)).obj (D.obj j) ⟶ _).left at hsnd
  have hfst := Over.prodLeftIsoPullback_hom_fst ((Over.map (f i)).obj (D.obj i))
    (Over.mk (f j))
  change (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).hom ≫
      pullback.fst ((D.obj i).hom ≫ f i) (f j) =
    (prod.fst : (Over.map (f i)).obj (D.obj i) ⨯ Over.mk (f j) ⟶ _).left at hfst
  have key := congrArg (fun q ↦ (Over.prodLeftIsoPullback
    ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).hom ≫ q) he
  simp only [DescentData.gluingPullbackIso, DescentData.gluingIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Over.forget_map, Category.assoc, Iso.hom_inv_id_assoc] at key
  rw [reassoc_of% hsnd, reassoc_of% hfst] at key
  simpa only [Over.comp_left, Over.map_map_left, CanonicalDatum.originalProjection,
    Over.homMk_left] using key

/-- The morphism of descent data from `D` to the canonical descent datum of `W` given by
morphisms `D.obj i ⟶ W ×_S X i` for which the gluing isomorphisms of `D` preserve the projections
to `W`. -/
def DescentData.toCanonicalDatum (D : DescentData f) (W : Over S)
    (e : ∀ i, D.obj i ⟶ (Over.pullback (f i)).obj W)
    (he : ∀ i j, (D.gluingPullbackIso i j).hom ≫
        pullback.snd (f i) ((D.obj j).hom ≫ f j) ≫ (e j).left ≫ pullback.fst W.hom (f j) =
      pullback.fst ((D.obj i).hom ≫ f i) (f j) ≫ (e i).left ≫ pullback.fst W.hom (f i)) :
    D ⟶ CanonicalDatum.datum f W where
  hom := e
  comm i j := by
    change prod.map ((Over.map (f i)).map (e i)) (𝟙 (Over.mk (f j))) ≫
        CanonicalDatum.transition W (f i) (f j) =
      (D.gluing i j).hom.left ≫
        prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (e j))
    apply prod.hom_ext
    · simp only [Category.assoc, CanonicalDatum.transition_fst, prod.map_fst_assoc,
        prod.map_fst, Category.comp_id]
      rw [DescentData.gluing_hom_fst, map_comp_structureMap]
    · apply CanonicalDatum.component_hom_ext
      · simp only [Category.assoc, CanonicalDatum.transition_original, prod.map_fst_assoc,
          prod.map_snd_assoc]
        exact (gluing_comp_originalProjection D W e i j (he i j)).symm
      · simp only [Category.assoc, CanonicalDatum.transition_structure, prod.map_snd,
          Category.comp_id]
        rw [map_comp_structureMap, DescentData.gluing_hom_snd_structureMap]

/-- The inverses of the components of an isomorphism of descent data are compatible with the
gluing isomorphisms. -/
lemma DescentData.gluing_comm_inv {D E : DescentData f} (φ : D ⟶ E)
    (e : ∀ i, D.obj i ≅ E.obj i) (hφ : ∀ i, φ.hom i = (e i).hom) (i j : ι) :
    prod.map ((Over.map (f i)).map (e i).inv) (𝟙 (Over.mk (f j))) ≫
        (D.gluing i j).hom.left =
      (E.gluing i j).hom.left ≫
        prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (e j).inv) := by
  have hcomm := φ.comm i j
  simp only [hφ] at hcomm
  rw [← cancel_mono (prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (e j).hom)),
    Category.assoc, Category.assoc, ← hcomm]
  simp

/-- A descent datum with components `W ×_S X i` whose gluing isomorphisms preserve the
projections to `W` is isomorphic to the canonical descent datum of `W`. -/
def DescentData.isoCanonicalDatum (D : DescentData f) (W : Over S)
    (e : ∀ i, D.obj i ≅ (Over.pullback (f i)).obj W)
    (he : ∀ i j, (D.gluingPullbackIso i j).hom ≫
        pullback.snd (f i) ((D.obj j).hom ≫ f j) ≫ (e j).hom.left ≫
          pullback.fst W.hom (f j) =
      pullback.fst ((D.obj i).hom ≫ f i) (f j) ≫ (e i).hom.left ≫
        pullback.fst W.hom (f i)) :
    D ≅ CanonicalDatum.datum f W where
  hom := D.toCanonicalDatum W (fun i ↦ (e i).hom) he
  inv :=
    { hom := fun i ↦ (e i).inv
      comm := DescentData.gluing_comm_inv (D.toCanonicalDatum W (fun i ↦ (e i).hom) he) e
        fun _ ↦ rfl }
  hom_inv_id := DescentData.hom_ext fun i ↦ (e i).hom_inv_id
  inv_hom_id := DescentData.hom_ext fun i ↦ (e i).inv_hom_id

end Canonicity

section PullbackComp

variable {S : Scheme.{u}}

/-- For `a ≫ g = b`, the isomorphism of schemes `(W ×_S Y) ×_Y X ≅ W ×_S X`. -/
def pullbackCompObjSchemeIso (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    pullback (pullback.snd W.hom g) a ≅ pullback W.hom b :=
  pullbackLeftPullbackSndIso W.hom g a ≪≫ pullback.congrHom rfl hw

/-- The isomorphism `(W ×_S Y) ×_Y X ≅ W ×_S X` preserves the projection to `W`. -/
lemma pullbackCompObjSchemeIso_hom_fst (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjSchemeIso W a g b hw).hom ≫ pullback.fst W.hom b =
      pullback.fst (pullback.snd W.hom g) a ≫ pullback.fst W.hom g := by
  simp [pullbackCompObjSchemeIso, pullback.congrHom]

/-- The isomorphism `(W ×_S Y) ×_Y X ≅ W ×_S X` preserves the projection to `X`. -/
lemma pullbackCompObjSchemeIso_hom_snd (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjSchemeIso W a g b hw).hom ≫ pullback.snd W.hom b =
      pullback.snd (pullback.snd W.hom g) a := by
  simp [pullbackCompObjSchemeIso, pullback.congrHom]

/-- For `a ≫ g = b`, the isomorphism `(W ×_S Y) ×_Y X ≅ W ×_S X` of schemes over `X`. -/
def pullbackCompObjIso (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (Over.pullback a).obj ((Over.pullback g).obj W) ≅ (Over.pullback b).obj W :=
  Over.isoMk (pullbackCompObjSchemeIso W a g b hw) (pullbackCompObjSchemeIso_hom_snd W a g b hw)

/-- The isomorphism `pullbackCompObjIso` preserves the projection to `W`. -/
lemma pullbackCompObjIso_hom_left_fst (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjIso W a g b hw).hom.left ≫ pullback.fst W.hom b =
      pullback.fst (pullback.snd W.hom g) a ≫ pullback.fst W.hom g :=
  pullbackCompObjSchemeIso_hom_fst W a g b hw

/-- The isomorphism `pullbackCompObjIso` preserves the projection to `X`. -/
lemma pullbackCompObjIso_hom_left_snd (W : Over S) {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S)
    (b : X ⟶ S) (hw : a ≫ g = b) :
    (pullbackCompObjIso W a g b hw).hom.left ≫ pullback.snd W.hom b =
      pullback.snd (pullback.snd W.hom g) a := by
  simpa only [Over.pullback_obj_hom] using Over.w (pullbackCompObjIso W a g b hw).hom

/-- The isomorphism `pullbackCompObjIso` is natural in `W`. -/
lemma pullbackCompObjIso_naturality {X Y : Scheme.{u}} (a : X ⟶ Y) (g : Y ⟶ S) (b : X ⟶ S)
    (hw : a ≫ g = b) {W W' : Over S} (k : W ⟶ W') :
    (Over.pullback a).map ((Over.pullback g).map k) ≫ (pullbackCompObjIso W' a g b hw).hom =
      (pullbackCompObjIso W a g b hw).hom ≫ (Over.pullback b).map k := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext <;>
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, Over.pullback_obj_hom,
      pullback.lift_fst, pullback.lift_snd, pullbackCompObjIso_hom_left_fst,
      reassoc_of% (pullbackCompObjIso_hom_left_fst W a g b hw), pullback.lift_fst_assoc,
      pullbackCompObjIso_hom_left_snd]

end PullbackComp

section Canonical

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] CanonicalDatum.datum CanonicalDatum.functor

namespace MorphismOfSchemeFamilies

/-- The first projection of the map between the sources of the gluing isomorphisms of a pullback. -/
@[reassoc]
lemma pulledBackDatumSourceMap_comp_fst (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (i j : F.sourceFamily.I₀) :
    pulledBackDatumSourceMap F D i j ≫
        pullback.fst ((D.obj (F.familyHom.s₀ i)).hom ≫
          F.targetFamily.f (F.familyHom.s₀ i)) (F.targetFamily.f (F.familyHom.s₀ j)) =
      pullback.fst (((pulledBackDatum F D).obj i).hom ≫ F.sourceFamily.f i)
          (F.sourceFamily.f j) ≫
        (pulledBackDatumObjIso F D i).hom.left ≫
        pullback.fst (D.obj (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) :=
  pullback.lift_fst _ _ _

/-- The second projection of the map between the sources of the gluing isomorphisms of a
pullback. -/
@[reassoc]
lemma pulledBackDatumSourceMap_comp_snd (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (i j : F.sourceFamily.I₀) :
    pulledBackDatumSourceMap F D i j ≫
        pullback.snd ((D.obj (F.familyHom.s₀ i)).hom ≫
          F.targetFamily.f (F.familyHom.s₀ i)) (F.targetFamily.f (F.familyHom.s₀ j)) =
      pullback.snd (((pulledBackDatum F D).obj i).hom ≫ F.sourceFamily.f i)
          (F.sourceFamily.f j) ≫ F.familyHom.h₀ j :=
  pullback.lift_snd _ _ _

/-- The second projection of the map between the targets of the gluing isomorphisms of a
pullback. -/
@[reassoc]
lemma pulledBackDatumTargetMap_comp_snd (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (i j : F.sourceFamily.I₀) :
    pulledBackDatumTargetMap F D i j ≫
        pullback.snd (F.targetFamily.f (F.familyHom.s₀ i))
          ((D.obj (F.familyHom.s₀ j)).hom ≫ F.targetFamily.f (F.familyHom.s₀ j)) =
      pullback.snd (F.sourceFamily.f i)
          (((pulledBackDatum F D).obj j).hom ≫ F.sourceFamily.f j) ≫
        (pulledBackDatumObjIso F D j).hom.left ≫
        pullback.fst (D.obj (F.familyHom.s₀ j)).hom (F.familyHom.h₀ j) :=
  pullback.lift_snd _ _ _

end MorphismOfSchemeFamilies

/-- The gluing isomorphisms of the canonical descent datum of `W` preserve the projections to
`W`. -/
lemma canonicalDatum_gluingPullbackIso_hom_snd_fst {I : Type v} {S : Scheme.{u}}
    {X : I → Scheme.{u}} (f : ∀ i, X i ⟶ S) (W : Over S) (i j : I) :
    ((CanonicalDatum.datum f W).gluingPullbackIso i j).hom ≫
        pullback.snd (f i) (((CanonicalDatum.datum f W).obj j).hom ≫ f j) ≫
        pullback.fst W.hom (f j) =
      pullback.fst (((CanonicalDatum.datum f W).obj i).hom ≫ f i) (f j) ≫
        pullback.fst W.hom (f i) := by
  have h := (canonicalFamilyDescentFunctor f).gluing W i j
  simp only [eqToHom_refl, Over.id_left, Category.id_comp] at h
  exact h

variable (F : MorphismOfSchemeFamilies.{u}) (W : Over F.targetBase)

/-- The pullback along a morphism of families of the canonical descent datum of `W`. -/
abbrev pulledBackCanonicalDatum : DescentData F.sourceFamily.f :=
  pulledBackDatum F (CanonicalDatum.datum F.targetFamily.f W)

/-- The component at `i` of the pullback of the canonical descent datum of `W` is the base change
of `W ×_S R` to the `i`-th member of the source family. -/
def pulledBackCanonicalObjIsoOver (i : F.sourceFamily.I₀) :
    (pulledBackCanonicalDatum F W).obj i ≅
      (Over.pullback (F.sourceFamily.f i)).obj ((Over.pullback F.baseHom).obj W) :=
  pullbackCompObjIso W (F.familyHom.h₀ i) (F.targetFamily.f (F.familyHom.s₀ i))
      (F.sourceFamily.f i ≫ F.baseHom) (F.familyHom.w₀ i) ≪≫
    (pullbackCompObjIso W (F.sourceFamily.f i) F.baseHom
      (F.sourceFamily.f i ≫ F.baseHom) rfl).symm

/-- The isomorphism `pulledBackCanonicalObjIsoOver` preserves the projections to `W`. -/
lemma pulledBackCanonicalObjIsoOver_hom_left_fst_fst (i : F.sourceFamily.I₀) :
    (pulledBackCanonicalObjIsoOver F W i).hom.left ≫
        pullback.fst (pullback.snd W.hom F.baseHom) (F.sourceFamily.f i) ≫
        pullback.fst W.hom F.baseHom =
      (pulledBackDatumObjIso F (CanonicalDatum.datum F.targetFamily.f W) i).hom.left ≫
        pullback.fst ((CanonicalDatum.datum F.targetFamily.f W).obj
          (F.familyHom.s₀ i)).hom (F.familyHom.h₀ i) ≫
        pullback.fst W.hom (F.targetFamily.f (F.familyHom.s₀ i)) := by
  have h₁ := pullbackCompObjIso_hom_left_fst W (F.familyHom.h₀ i)
    (F.targetFamily.f (F.familyHom.s₀ i)) (F.sourceFamily.f i ≫ F.baseHom) (F.familyHom.w₀ i)
  have h₂ := pullbackCompObjIso_hom_left_fst W (F.sourceFamily.f i) F.baseHom
    (F.sourceFamily.f i ≫ F.baseHom) rfl
  have hinv : (pullbackCompObjIso W (F.sourceFamily.f i) F.baseHom
          (F.sourceFamily.f i ≫ F.baseHom) rfl).inv.left ≫
        pullback.fst (pullback.snd W.hom F.baseHom) (F.sourceFamily.f i) ≫
        pullback.fst W.hom F.baseHom =
      pullback.fst W.hom (F.sourceFamily.f i ≫ F.baseHom) := by
    rw [← h₂, ← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left,
      Category.id_comp]
  change (_ ≫ _) ≫ _ = _
  rw [Category.assoc, Iso.symm_hom, hinv]
  exact h₁.trans (Category.id_comp _).symm

/-- The isomorphism `pulledBackCanonicalObjIsoOver` preserves the morphisms to the base of the
source family. -/
lemma pulledBackCanonicalObjIsoOver_hom_left_fst_snd (i : F.sourceFamily.I₀) :
    (pulledBackCanonicalObjIsoOver F W i).hom.left ≫
        pullback.fst (pullback.snd W.hom F.baseHom) (F.sourceFamily.f i) ≫
        pullback.snd W.hom F.baseHom =
      ((pulledBackCanonicalDatum F W).obj i).hom ≫ F.sourceFamily.f i := by
  rw [pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ F.sourceFamily.f i) (Over.w (pulledBackCanonicalObjIsoOver F W i).hom)

/-- Naturality of an isomorphism composed with the inverse of another. -/
private lemma trans_symm_hom_naturality {C : Type*} [Category C] {A A' B B' Z Z' : C}
    {e : A ≅ B} {e' : A' ≅ B'} {d : Z ≅ B} {d' : Z' ≅ B'} {a : A ⟶ A'} {b : B ⟶ B'} {c : Z ⟶ Z'}
    (h₁ : a ≫ e'.hom = e.hom ≫ b) (h₂ : c ≫ d'.hom = d.hom ≫ b) :
    a ≫ (e' ≪≫ d'.symm).hom = (e ≪≫ d.symm).hom ≫ c := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, reassoc_of% h₁, Category.assoc,
    (Iso.comp_inv_eq d').mpr (by rw [Category.assoc, h₂, Iso.inv_hom_id_assoc] :
      b = (d.inv ≫ c) ≫ d'.hom)]

/-- The isomorphism `pulledBackCanonicalObjIsoOver` is natural in `W`. -/
lemma pulledBackCanonicalObjIsoOver_naturality {W W' : Over F.targetBase} (k : W ⟶ W')
    (i : F.sourceFamily.I₀) :
    (Over.pullback (F.familyHom.h₀ i)).map
        ((Over.pullback (F.targetFamily.f (F.familyHom.s₀ i))).map k) ≫
        (pulledBackCanonicalObjIsoOver F W' i).hom =
      (pulledBackCanonicalObjIsoOver F W i).hom ≫
        (Over.pullback (F.sourceFamily.f i)).map ((Over.pullback F.baseHom).map k) :=
  trans_symm_hom_naturality
    (pullbackCompObjIso_naturality (F.familyHom.h₀ i) (F.targetFamily.f (F.familyHom.s₀ i))
      (F.sourceFamily.f i ≫ F.baseHom) (F.familyHom.w₀ i) k)
    (pullbackCompObjIso_naturality (F.sourceFamily.f i) F.baseHom
      (F.sourceFamily.f i ≫ F.baseHom) rfl k)

/-- The gluing isomorphisms of the pullback of the canonical descent datum of `W` preserve the
projections to the base change of `W`. -/
lemma pulledBackCanonicalObjIsoOver_gluing (i j : F.sourceFamily.I₀) :
    ((pulledBackCanonicalDatum F W).gluingPullbackIso i j).hom ≫
        pullback.snd (F.sourceFamily.f i)
          (((pulledBackCanonicalDatum F W).obj j).hom ≫ F.sourceFamily.f j) ≫
        (pulledBackCanonicalObjIsoOver F W j).hom.left ≫
        pullback.fst (pullback.snd W.hom F.baseHom) (F.sourceFamily.f j) =
      pullback.fst (((pulledBackCanonicalDatum F W).obj i).hom ≫ F.sourceFamily.f i)
          (F.sourceFamily.f j) ≫
        (pulledBackCanonicalObjIsoOver F W i).hom.left ≫
        pullback.fst (pullback.snd W.hom F.baseHom) (F.sourceFamily.f i) := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [pulledBackCanonicalObjIsoOver_hom_left_fst_fst F W j,
      pulledBackCanonicalObjIsoOver_hom_left_fst_fst F W i]
    have key := congrArg (fun q ↦ q ≫
        pullback.snd (F.targetFamily.f (F.familyHom.s₀ i))
          (((CanonicalDatum.datum F.targetFamily.f W).obj (F.familyHom.s₀ j)).hom ≫
            F.targetFamily.f (F.familyHom.s₀ j)) ≫
        pullback.fst W.hom (F.targetFamily.f (F.familyHom.s₀ j)))
      (pulledBackDatum_gluing F (CanonicalDatum.datum F.targetFamily.f W) i j)
    simp only [Category.assoc,
      reassoc_of% (pulledBackDatumTargetMap_comp_snd F
        (CanonicalDatum.datum F.targetFamily.f W) i j),
      canonicalDatum_gluingPullbackIso_hom_snd_fst F.targetFamily.f W (F.familyHom.s₀ i)
        (F.familyHom.s₀ j),
      reassoc_of% (pulledBackDatumSourceMap_comp_fst F
        (CanonicalDatum.datum F.targetFamily.f W) i j)] at key
    exact key
  · have hc : pullback.snd (F.sourceFamily.f i)
          (((pulledBackCanonicalDatum F W).obj j).hom ≫ F.sourceFamily.f j) ≫
        ((pulledBackCanonicalDatum F W).obj j).hom ≫ F.sourceFamily.f j =
        pullback.fst (F.sourceFamily.f i)
          (((pulledBackCanonicalDatum F W).obj j).hom ≫ F.sourceFamily.f j) ≫
          F.sourceFamily.f i := pullback.condition.symm
    simp only [Category.assoc]
    rw [pulledBackCanonicalObjIsoOver_hom_left_fst_snd F W j,
      pulledBackCanonicalObjIsoOver_hom_left_fst_snd F W i, hc,
      reassoc_of% (DescentData.gluingPullbackIso_hom_fst'
        (pulledBackCanonicalDatum F W) i j)]

/-- The pullback along a morphism of families of the canonical descent datum of `W` is that of
the base change of `W`. -/
def pulledBackCanonicalDatumIsoOver :
    pulledBackDatum F ((canonicalFamilyDescentFunctor F.targetFamily.f).functor.obj W) ≅
      (canonicalFamilyDescentFunctor F.sourceFamily.f).functor.obj
        ((Over.pullback F.baseHom).obj W) :=
  DescentData.isoCanonicalDatum _ _ (pulledBackCanonicalObjIsoOver F W)
    (pulledBackCanonicalObjIsoOver_gluing F W)

/-- The pullback functor along a morphism of families carries the canonical descent datum of `W`
to that of the base change of `W`. -/
def pullbackFunctorCanonicalObjIsoOver :
    (pullbackFunctor F).functor.obj
        ((canonicalFamilyDescentFunctor F.targetFamily.f).functor.obj W) ≅
      (canonicalFamilyDescentFunctor F.sourceFamily.f).functor.obj
        ((Over.pullback F.baseHom).obj W) :=
  eqToIso ((pullbackFunctor F).obj_eq _) ≪≫ pulledBackCanonicalDatumIsoOver F W

end Canonical

section Refinement

open MorphismOfSchemeFamilies

attribute [local implicit_reducible] MorphismOfSchemeFamilies.pullbackFunctor
  CanonicalDatum.datum CanonicalDatum.functor

/-- The components of the pullback of a morphism of descent data are the base changes of its
components. -/
lemma pullbackFunctor_map_hom (F : MorphismOfSchemeFamilies.{u})
    {D E : DescentData F.targetFamily.f} (φ : D ⟶ E) (i : F.sourceFamily.I₀) :
    ((pullbackFunctor F).functor.map φ).hom i =
      (Over.pullback (F.familyHom.h₀ i)).map (φ.hom (F.familyHom.s₀ i)) := by
  have h := (pullbackFunctor F).map D E φ i
  simp only [pulledBackDatumObjIso, eqToIso.hom, eqToHom_refl] at h
  exact h.symm

/-- The components of `pullbackFunctorCanonicalObjIsoOver`. -/
lemma pullbackFunctorCanonicalObjIsoOver_hom_hom (F : MorphismOfSchemeFamilies.{u})
    (W : Over F.targetBase) (i : F.sourceFamily.I₀) :
    (pullbackFunctorCanonicalObjIsoOver F W).hom.hom i =
      (pulledBackCanonicalObjIsoOver F W i).hom := by
  simp [pullbackFunctorCanonicalObjIsoOver, pulledBackCanonicalDatumIsoOver,
    DescentData.isoCanonicalDatum, DescentData.toCanonicalDatum]

/-- The pullback functor along a morphism of families carries the canonical descent datum of `W` to
that of the base change of `W`, naturally in `W`. -/
def pullbackFunctorCanonicalIsoOver (F : MorphismOfSchemeFamilies.{u}) :
    (canonicalFamilyDescentFunctor F.targetFamily.f).functor ⋙ (pullbackFunctor F).functor ≅
      Over.pullback F.baseHom ⋙ (canonicalFamilyDescentFunctor F.sourceFamily.f).functor :=
  NatIso.ofComponents (pullbackFunctorCanonicalObjIsoOver F) fun {W W'} k ↦
    DescentData.hom_ext fun i ↦ by
      rw [DescentData.comp_hom, DescentData.comp_hom, pullbackFunctorCanonicalObjIsoOver_hom_hom,
        pullbackFunctorCanonicalObjIsoOver_hom_hom, Functor.comp_map, pullbackFunctor_map_hom]
      exact pulledBackCanonicalObjIsoOver_naturality F k i

variable {S : Scheme.{u}} {U V : PreZeroHypercover.{u} S}

/-- A refinement of the family `V` by the family `U`, as a morphism of families over the identity of
their target. -/
abbrev MorphismOfSchemeFamilies.ofRefinement (α : U.HomOver V (𝟙 S)) :
    MorphismOfSchemeFamilies.{u} where
  sourceBase := S
  targetBase := S
  sourceFamily := U
  targetFamily := V
  baseHom := 𝟙 S
  familyHom := α

/-- The pullback functor along a refinement carries canonical descent data to canonical descent
data. -/
def canonicalFamilyDescentFunctorPullbackIso (α : U.HomOver V (𝟙 S)) :
    (canonicalFamilyDescentFunctor V.f).functor ⋙
        (MorphismOfSchemeFamilies.pullbackFunctor (ofRefinement α)).functor ≅
      (canonicalFamilyDescentFunctor U.f).functor :=
  pullbackFunctorCanonicalIsoOver (ofRefinement α) ≪≫
    Functor.isoWhiskerRight Over.pullbackId _ ≪≫ Functor.leftUnitor _

/-- If the pullback functor along a refinement is fully faithful, a descent datum whose pullback is
effective is effective. -/
theorem DescentData.isFamilyEffective_of_pullback_of_refinement (α : U.HomOver V (𝟙 S))
    (hff : (MorphismOfSchemeFamilies.pullbackFunctor (ofRefinement α)).functor.FullyFaithful)
    {D : DescentData V.f}
    (h : ((MorphismOfSchemeFamilies.pullbackFunctor
      (ofRefinement α)).functor.obj D).IsFamilyEffective) :
    D.IsFamilyEffective := by
  obtain ⟨W, ⟨e⟩⟩ := h
  exact ⟨W, ⟨hff.preimageIso ((canonicalFamilyDescentFunctorPullbackIso α).app W ≪≫ e)⟩⟩

end Refinement

end AlgebraicGeometry

end

end
