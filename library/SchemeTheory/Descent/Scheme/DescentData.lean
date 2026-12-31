/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/DescentData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Descent data for a family of morphisms of schemes

## Main definitions

* `AlgebraicGeometry.DescentData`: the category of descent data for a family `X i ⟶ S`. Such a datum
  has a scheme over every `X i`, an isomorphism of the pullbacks over every `X i ×[S] X j`, and
  satisfies the cocycle condition on the triple fibre products.
* `AlgebraicGeometry.DescentData.gluingPullbackIso`: the gluing isomorphisms on fibre products.
* `AlgebraicGeometry.DescentData.evaluation`: the scheme over one member, as a functor.
* `CategoryTheory.Limits.prodMapLastTwo`, `CategoryTheory.Limits.prodMapFirstThird`: a morphism
  applied to two of three factors.

## References

* [Stacks Project, Tag 023W](https://stacks.math.columbia.edu/tag/023W)
-/

@[expose] public section

noncomputable section

universe u v

namespace CategoryTheory.Limits

section Products

variable {C : Type*} [Category C] [HasBinaryProducts C]

/-- A morphism applied to the last two of three factors. -/
abbrev prodMapLastTwo {A B C' D E : C} (φ : B ⨯ C' ⟶ D ⨯ E) :
    (A ⨯ B) ⨯ C' ⟶ (A ⨯ D) ⨯ E :=
  (prod.associator A B C').hom ≫ prod.map (𝟙 A) φ ≫ (prod.associator A D E).inv

/-- A morphism applied to the first and the third of three factors. -/
abbrev prodMapFirstThird {A B C' D E : C} (φ : A ⨯ C' ⟶ D ⨯ E) :
    (A ⨯ B) ⨯ C' ⟶ (D ⨯ B) ⨯ E :=
  prodMapLastTwo (prod.braiding B C').hom ≫ prod.map φ (𝟙 B) ≫
    prodMapLastTwo (prod.braiding E B).hom

end Products

section ProductNaturality

variable {C : Type*} [Category C] [HasBinaryProducts C]
variable {A B C₀ D E A' B' C' D' E' : C}

/-- The construction `prodMapLastTwo` is natural. -/
lemma prodMapLastTwo_naturality
    (a : A ⟶ A') (b : B ⟶ B') (c : C₀ ⟶ C')
    (d : D ⟶ D') (e : E ⟶ E') (φ : B ⨯ C₀ ⟶ D ⨯ E)
    (ψ : B' ⨯ C' ⟶ D' ⨯ E')
    (h : prod.map b c ≫ ψ = φ ≫ prod.map d e) :
    prod.map (prod.map a b) c ≫ prodMapLastTwo ψ =
      prodMapLastTwo φ ≫ prod.map (prod.map a d) e := by
  have hn : prod.map a (prod.map d e) ≫ (prod.associator A' D' E').inv =
      (prod.associator A D E).inv ≫ prod.map (prod.map a d) e := by
    apply prod.hom_ext
    · apply prod.hom_ext <;> simp
    · simp
  dsimp only [prodMapLastTwo]
  rw [prod.associator_naturality_assoc]
  rw [← Category.assoc (prod.map a _) (prod.map (𝟙 A') ψ), prod.map_map]
  simp only [Category.comp_id]
  rw [h]
  rw [show prod.map a (φ ≫ prod.map d e) =
    prod.map (𝟙 A) φ ≫ prod.map a (prod.map d e) by simp]
  simp only [Category.assoc]
  rw [hn]

/-- The construction `prodMapFirstThird` is natural. -/
lemma prodMapFirstThird_naturality
    (a : A ⟶ A') (b : B ⟶ B') (c : C₀ ⟶ C')
    (d : D ⟶ D') (e : E ⟶ E') (φ : A ⨯ C₀ ⟶ D ⨯ E)
    (ψ : A' ⨯ C' ⟶ D' ⨯ E')
    (h : prod.map a c ≫ ψ = φ ≫ prod.map d e) :
    prod.map (prod.map a b) c ≫ prodMapFirstThird ψ =
      prodMapFirstThird φ ≫ prod.map (prod.map d b) e := by
  have h' := congrArg (fun t ↦ (prod.lift (prod.fst ≫ prod.fst) prod.snd :
    (A ⨯ B) ⨯ C₀ ⟶ A ⨯ C₀) ≫ t) h
  apply prod.hom_ext
  · apply prod.hom_ext
    · simpa [prodMapFirstThird, prodMapLastTwo, prod.comp_lift, prod.comp_lift_assoc,
        ← prod.lift_fst_comp_snd_comp] using congrArg (· ≫ prod.fst) h'
    · simp [prodMapFirstThird, prodMapLastTwo, prod.comp_lift, prod.comp_lift_assoc,
        ← prod.lift_fst_comp_snd_comp]
  · simpa [prodMapFirstThird, prodMapLastTwo, prod.comp_lift, prod.comp_lift_assoc,
      ← prod.lift_fst_comp_snd_comp] using congrArg (· ≫ prod.snd) h'

end ProductNaturality

end CategoryTheory.Limits

namespace AlgebraicGeometry

open CategoryTheory Limits

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} (f : ∀ i, X i ⟶ S)

/-- The structure morphism of a scheme over `X` as a morphism of schemes over `S`. -/
abbrev structureMap {X S : Scheme.{u}} (f : X ⟶ S) (V : Over X) :
    (Over.map f).obj V ⟶ Over.mk f :=
  Over.homMk V.hom

/-- A descent datum for a family of morphisms `f i : X i ⟶ S`: schemes `V i` over `X i` and
isomorphisms `V i ×[S] X j ≃ X i ×[S] V j` over `X i ×[S] X j` with the cocycle condition. -/
@[stacks 023W "(1) descent data",
  stacks 02VQ "the gluing isomorphisms read over the pairwise fibre product, with the cocycle",
  stacks 02VP "remark reading the gluing isomorphism as pr_0^*V → pr_1^*V over X ×_S X",
  sga "3 IV 2.1" "descent datum"]
structure DescentData where
  /-- The schemes over the members of the family. -/
  obj (i : ι) : Over (X i)
  /-- The gluing isomorphisms over the fibre products `X i ×[S] X j`. -/
  gluing (i j : ι) :
    Over.mk (prod.map (structureMap (f i) (obj i)) (𝟙 (Over.mk (f j)))) ≅
      Over.mk (prod.map (𝟙 (Over.mk (f i))) (structureMap (f j) (obj j)))
  /-- The cocycle condition on the triple fibre products. -/
  cocycle (i j k : ι) :
    prod.map (gluing i j).hom.left (𝟙 (Over.mk (f k))) ≫
        prodMapLastTwo (gluing j k).hom.left =
      prodMapFirstThird (gluing i k).hom.left

namespace DescentData

variable {f}

/-- The gluing isomorphism as an isomorphism of schemes over `S`. -/
abbrev gluingIso (D : DescentData f) (i j : ι) :
    (Over.map (f i)).obj (D.obj i) ⨯ Over.mk (f j) ≅
      Over.mk (f i) ⨯ (Over.map (f j)).obj (D.obj j) :=
  (Over.forget _).mapIso (D.gluing i j)

/-- The gluing isomorphism is compatible with the projections to `X i`. -/
@[reassoc (attr := simp)]
lemma gluing_hom_fst (D : DescentData f) (i j : ι) :
    (D.gluing i j).hom.left ≫ prod.fst =
      prod.fst ≫ structureMap (f i) (D.obj i) := by
  simpa using congrArg (fun g ↦ g ≫ prod.fst) (Over.w (D.gluing i j).hom)

/-- The gluing isomorphism is compatible with the projections to `X j`. -/
@[reassoc (attr := simp)]
lemma gluing_hom_snd_structureMap (D : DescentData f) (i j : ι) :
    (D.gluing i j).hom.left ≫ prod.snd ≫ structureMap (f j) (D.obj j) = prod.snd := by
  simpa using congrArg (fun g ↦ g ≫ prod.snd) (Over.w (D.gluing i j).hom)

/-- The gluing isomorphism `V i ×[S] X j ≃ X i ×[S] V j` on the fibre products of schemes. -/
abbrev gluingPullbackIso (D : DescentData f) (i j : ι) :
    pullback ((D.obj i).hom ≫ f i) (f j) ≅
      pullback (f i) ((D.obj j).hom ≫ f j) :=
  (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).symm ≪≫
    (Over.forget S).mapIso (D.gluingIso i j) ≪≫
    Over.prodLeftIsoPullback (Over.mk (f i)) ((Over.map (f j)).obj (D.obj j))

/-- A morphism of descent data: morphisms of the schemes over the `X i` that are compatible with the
gluing isomorphisms. -/
@[ext, stacks 023W "(2) morphisms of descent data"]
structure Hom (D E : DescentData f) where
  /-- The morphisms over the members of the family. -/
  hom (i : ι) : D.obj i ⟶ E.obj i
  /-- They are compatible with the gluing isomorphisms. -/
  comm (i j : ι) :
    prod.map ((Over.map (f i)).map (hom i)) (𝟙 (Over.mk (f j))) ≫
        (E.gluing i j).hom.left =
      (D.gluing i j).hom.left ≫
        prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (hom j))

/-- The category of descent data for `f`. -/
instance : Category (DescentData f) where
  Hom := Hom
  id D := { hom := fun i ↦ 𝟙 (D.obj i), comm := by intros; simp }
  comp φ ψ :=
    { hom := fun i ↦ φ.hom i ≫ ψ.hom i
      comm := by
        intro i j; simp only [Functor.map_comp, prod.map_comp_id, prod.map_id_comp]
        rw [Category.assoc, ψ.comm, ← Category.assoc, φ.comm, Category.assoc] }
  id_comp := by intros; apply Hom.ext; funext i; exact Category.id_comp _
  comp_id := by intros; apply Hom.ext; funext i; exact Category.comp_id _
  assoc := by intros; apply Hom.ext; funext i; exact Category.assoc _ _ _

/-- The components of the identity are identities. -/
@[simp]
lemma id_hom (D : DescentData f) (i : ι) : (𝟙 D : D ⟶ D).hom i = 𝟙 (D.obj i) := rfl

/-- The components of a composite are the composites of the components. -/
@[simp]
lemma comp_hom {D E F : DescentData f} (φ : D ⟶ E) (ψ : E ⟶ F) (i : ι) :
    (φ ≫ ψ).hom i = φ.hom i ≫ ψ.hom i := rfl

/-- Morphisms of descent data are determined by their components. -/
@[ext]
lemma hom_ext {D E : DescentData f} {φ ψ : D ⟶ E}
    (h : ∀ i, φ.hom i = ψ.hom i) : φ = ψ := Hom.ext (funext h)

/-- The scheme over `X i` of a descent datum, as a functor. -/
@[simps, implicit_reducible]
def evaluation (i : ι) : DescentData f ⥤ Over (X i) where
  obj D := D.obj i
  map φ := φ.hom i

/-- A product of morphisms over `S` is the morphism of the fibre products. -/
lemma prodMap_left {A B C D : Over S} (a : A ⟶ C) (b : B ⟶ D) :
    (Over.prodLeftIsoPullback A B).inv ≫ (prod.map a b).left ≫
        (Over.prodLeftIsoPullback C D).hom =
      pullback.map A.hom B.hom C.hom D.hom a.left b.left (𝟙 S) (by simp) (by simp) := by
  apply pullback.hom_ext <;>
    simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.prodLeftIsoPullback_hom_snd,
      pullback.map, pullback.lift_fst, pullback.lift_snd] <;>
    (first
      | rw [← Over.comp_left, prod.map_fst, Over.comp_left]
      | rw [← Over.comp_left, prod.map_snd, Over.comp_left]) <;>
    simp

/-- The morphism of the sources of the gluing isomorphisms that a morphism of schemes over a member
of the family induces. -/
abbrev sourceMap {i : ι} {V W : Over (X i)} (φ : V ⟶ W) {T : Scheme.{u}} (g : T ⟶ S) :
    pullback (V.hom ≫ f i) g ⟶ pullback (W.hom ≫ f i) g :=
  pullback.map _ _ _ _ φ.left (𝟙 T) (𝟙 S) (by simp) (by simp)

/-- The second component of the gluing isomorphism on the fibre products of schemes. -/
@[reassoc]
lemma prodLeftIso_comp_gluingPullbackIso_snd (D : DescentData f) (i j : ι) :
    (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).hom ≫
        (D.gluingPullbackIso i j).hom ≫ pullback.snd _ _ =
      (D.gluing i j).hom.left.left ≫
        (prod.snd : Over.mk (f i) ⨯ (Over.map (f j)).obj (D.obj j) ⟶ _).left := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map, Category.assoc,
    Iso.hom_inv_id_assoc]
  congr 1
  exact Over.prodLeftIsoPullback_hom_snd _ _

private lemma sourceMap_eq {i j : ι} {V W : Over (X i)} (φ : V ⟶ W) :
    (Over.prodLeftIsoPullback ((Over.map (f i)).obj V) (Over.mk (f j))).hom ≫
        sourceMap φ (f j) =
      (prod.map ((Over.map (f i)).map φ) (𝟙 (Over.mk (f j)))).left ≫
        (Over.prodLeftIsoPullback ((Over.map (f i)).obj W) (Over.mk (f j))).hom :=
  ((Iso.inv_comp_eq _).mp (prodMap_left ((Over.map (f i)).map φ) (𝟙 (Over.mk (f j))))).symm

/-- Morphisms of the schemes over two members of the family are compatible with the gluing
isomorphisms if and only if they are so on the fibre products of schemes. -/
lemma comm_iff {D E : DescentData f} {i j : ι} {a : D.obj i ⟶ E.obj i} {b : D.obj j ⟶ E.obj j} :
    prod.map ((Over.map (f i)).map a) (𝟙 (Over.mk (f j))) ≫ (E.gluing i j).hom.left =
        (D.gluing i j).hom.left ≫ prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map b) ↔
      sourceMap a (f j) ≫ (E.gluingPullbackIso i j).hom ≫ pullback.snd _ _ =
        (D.gluingPullbackIso i j).hom ≫ pullback.snd _ _ ≫ b.left := by
  have hE := congrArg ((prod.map ((Over.map (f i)).map a) (𝟙 (Over.mk (f j)))).left ≫ ·)
    (E.prodLeftIso_comp_gluingPullbackIso_snd i j)
  have hD := congrArg (· ≫ b.left) (D.prodLeftIso_comp_gluingPullbackIso_snd i j)
  simp only [Category.assoc] at hE hD
  rw [← cancel_epi (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).hom,
    ← Category.assoc, sourceMap_eq, Category.assoc, hE, hD]
  refine ⟨fun h ↦ ?_, fun h ↦ prod.hom_ext ?_ (Over.OverMorphism.ext ?_)⟩
  · have := congrArg (fun q ↦ (q ≫ (prod.snd : _ ⟶ (Over.map (f j)).obj (E.obj j))).left) h
    simpa only [Over.comp_left, prod.map_snd, Category.assoc, Over.map_map_left] using this
  · rw [Category.assoc, Category.assoc, E.gluing_hom_fst, prod.map_fst, Category.comp_id,
      D.gluing_hom_fst, prod.map_fst_assoc]
    exact congrArg (prod.fst ≫ ·) (Over.OverMorphism.ext (Over.w a))
  · simpa only [Over.comp_left, prod.map_snd, Category.assoc, Over.map_map_left] using h

/-- The isomorphism of descent data given by isomorphisms of the schemes over the members of the
family that are compatible with the gluing isomorphisms. -/
@[simps]
def isoMk {D E : DescentData f} (e : ∀ i, D.obj i ≅ E.obj i)
    (comm : ∀ i j,
      prod.map ((Over.map (f i)).map (e i).hom) (𝟙 (Over.mk (f j))) ≫ (E.gluing i j).hom.left =
        (D.gluing i j).hom.left ≫
          prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (e j).hom)) : D ≅ E where
  hom := { hom := fun i ↦ (e i).hom, comm := comm }
  inv :=
    { hom := fun i ↦ (e i).inv
      comm := by
        intro i j
        apply (cancel_epi
          (prod.map ((Over.map (f i)).map (e i).hom) (𝟙 (Over.mk (f j))))).mp
        apply (cancel_mono
          (prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (e j).hom))).mp
        simpa [Category.assoc, prod.map_map, Functor.map_comp] using (comm i j).symm }
  hom_inv_id := hom_ext fun i ↦ (e i).hom_inv_id
  inv_hom_id := hom_ext fun i ↦ (e i).inv_hom_id

/-- The gluing isomorphism that an isomorphism of the fibre products of schemes defines. -/
def gluingOfPullbackIso {i j : ι} {V : Over (X i)} {W : Over (X j)}
    (e : pullback (V.hom ≫ f i) (f j) ≅ pullback (f i) (W.hom ≫ f j))
    (h₁ : e.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ V.hom)
    (h₂ : e.hom ≫ pullback.snd _ _ ≫ W.hom = pullback.snd _ _) :
    Over.mk (prod.map (structureMap (f i) V) (𝟙 (Over.mk (f j)))) ≅
      Over.mk (prod.map (𝟙 (Over.mk (f i))) (structureMap (f j) W)) :=
  let p := Over.prodLeftIsoPullback ((Over.map (f i)).obj V) (Over.mk (f j))
  let q := Over.prodLeftIsoPullback (Over.mk (f i)) ((Over.map (f j)).obj W)
  have hp₁ : p.hom ≫ pullback.fst (V.hom ≫ f i) (f j) = _ := Over.prodLeftIsoPullback_hom_fst _ _
  have hp₂ : p.hom ≫ pullback.snd (V.hom ≫ f i) (f j) = _ := Over.prodLeftIsoPullback_hom_snd _ _
  have hq₁ : q.inv ≫ _ = pullback.fst (f i) (W.hom ≫ f j) := Over.prodLeftIsoPullback_inv_fst _ _
  have hq₂ : q.inv ≫ _ = pullback.snd (f i) (W.hom ≫ f j) := Over.prodLeftIsoPullback_inv_snd _ _
  have hfst : (p ≪≫ e ≪≫ q.symm).hom ≫
      (prod.fst : Over.mk (f i) ⨯ (Over.map (f j)).obj W ⟶ _).left =
      (prod.fst : (Over.map (f i)).obj V ⨯ Over.mk (f j) ⟶ _).left ≫ V.hom := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hq₁, h₁, reassoc_of% hp₁]
  have hsnd : (p ≪≫ e ≪≫ q.symm).hom ≫
      (prod.snd : Over.mk (f i) ⨯ (Over.map (f j)).obj W ⟶ _).left ≫ W.hom =
      (prod.snd : (Over.map (f i)).obj V ⨯ Over.mk (f j) ⟶ _).left := by
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, reassoc_of% hq₂, h₂, hp₂]
  Over.isoMk (Over.isoMk (p ≪≫ e ≪≫ q.symm) (by
      have h₃ := Over.w (prod.fst : Over.mk (f i) ⨯ (Over.map (f j)).obj W ⟶ _)
      have h₄ := Over.w (prod.fst : (Over.map (f i)).obj V ⨯ Over.mk (f j) ⟶ _)
      exact (congrArg (_ ≫ ·) h₃.symm).trans (((reassoc_of% hfst) (f i)).trans h₄))) <|
    prod.hom_ext (Over.OverMorphism.ext (by simpa using hfst))
      (Over.OverMorphism.ext (by simpa using hsnd))

end DescentData

end AlgebraicGeometry
