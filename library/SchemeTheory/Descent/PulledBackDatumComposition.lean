/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/PulledBackDatumComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.FamilyEffectivityBaseLocal

/-!
# Pullback of a descent datum along a composite of morphisms of families

Let `𝒳 ⟶ 𝒴 ⟶ 𝒵` be morphisms of families of morphisms of schemes and `D` a descent datum relative to
`𝒵`.  The pullback to `𝒳` of the pullback of `D` to `𝒴` is canonically isomorphic to the pullback of
`D` along the composite.

## Main definitions

* `AlgebraicGeometry.DescentData.isoOfComponents`: an isomorphism of descent data from isomorphisms
  of the components compatible with the gluing isomorphisms on fibre products.
* `AlgebraicGeometry.MorphismOfSchemeFamilies.pulledBackDatumCompIso`: the pullback along a
  composite.

## References

* [Stacks Project, Tag 02VS](https://stacks.math.columbia.edu/tag/02VS)
* [Stacks Project, Tag 02VT](https://stacks.math.columbia.edu/tag/02VT)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

namespace DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The morphism of descent data given by morphisms of the components which are compatible with
the gluing isomorphisms on fibre products. -/
def homOfComponents {D E : DescentData f} (u : ∀ i, D.obj i ⟶ E.obj i)
    (hu : ∀ i j, srcGluingMap u i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap u i j) :
    D ⟶ E where
  hom := u
  comm i j := (comm_iff_gluingPullback u i j).mp (hu i j)

/-- The components of `homOfComponents u hu`. -/
@[simp]
lemma homOfComponents_hom {D E : DescentData f} (u : ∀ i, D.obj i ⟶ E.obj i)
    (hu : ∀ i j, srcGluingMap u i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap u i j) (i : ι) :
    (homOfComponents u hu).hom i = u i := rfl

/-- The isomorphism of descent data given by isomorphisms of the components which are compatible
with the gluing isomorphisms on fibre products. -/
def isoOfComponents {D E : DescentData f} (e : ∀ i, D.obj i ≅ E.obj i)
    (he : ∀ i j, srcGluingMap (fun i ↦ (e i).hom) i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap (fun i ↦ (e i).hom) i j) :
    D ≅ E where
  hom := homOfComponents (fun i ↦ (e i).hom) he
  inv :=
    { hom := fun i ↦ (e i).inv
      comm := gluing_comm_inv (homOfComponents (fun i ↦ (e i).hom) he) e fun _ ↦ rfl }
  hom_inv_id := hom_ext fun i ↦ (e i).hom_inv_id
  inv_hom_id := hom_ext fun i ↦ (e i).inv_hom_id

/-- The components of `isoOfComponents e he`. -/
@[simp]
lemma isoOfComponents_hom_hom {D E : DescentData f} (e : ∀ i, D.obj i ≅ E.obj i)
    (he : ∀ i j, srcGluingMap (fun i ↦ (e i).hom) i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap (fun i ↦ (e i).hom) i j) (i : ι) :
    (isoOfComponents e he).hom.hom i = (e i).hom := rfl

/-- The components of the inverse of `isoOfComponents e he`. -/
@[simp]
lemma isoOfComponents_inv_hom {D E : DescentData f} (e : ∀ i, D.obj i ≅ E.obj i)
    (he : ∀ i j, srcGluingMap (fun i ↦ (e i).hom) i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap (fun i ↦ (e i).hom) i j) (i : ι) :
    (isoOfComponents e he).inv.hom i = (e i).inv := rfl

end DescentData

namespace MorphismOfSchemeFamilies

variable {R T W : Scheme.{u}} {𝒳 : PreZeroHypercover.{u} R} {𝒴 : PreZeroHypercover.{u} T}
  {𝒵 : PreZeroHypercover.{u} W} {g : R ⟶ T} {h : T ⟶ W} {k : R ⟶ W}

attribute [local implicit_reducible] CategoryTheory.PreZeroHypercover.HomOver.comp

/-- The isomorphism of a component of a pullback with a fibre product is the identity on schemes. -/
private lemma objIso_hom_left_comp (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (i : F.sourceFamily.I₀) {Z : Scheme.{u}}
    (p : ((Over.pullback (F.familyHom.h₀ i)).obj (D.obj (F.familyHom.s₀ i))).left ⟶ Z) :
    (pulledBackDatumObjIso F D i).hom.left ≫ p = p :=
  Category.id_comp p

/-- Two morphisms to a component of a pullback agree if they agree after the projection to the
component of the given datum and after the structure morphism. -/
private lemma hom_ext_objIso (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (j : F.sourceFamily.I₀) {Z : Scheme.{u}}
    {a b : Z ⟶ ((pulledBackDatum F D).obj j).left}
    (h₁ : a ≫ (pulledBackDatumObjIso F D j).hom.left ≫
          pullback.fst (D.obj (F.familyHom.s₀ j)).hom (F.familyHom.h₀ j) =
        b ≫ (pulledBackDatumObjIso F D j).hom.left ≫
          pullback.fst (D.obj (F.familyHom.s₀ j)).hom (F.familyHom.h₀ j))
    (h₂ : a ≫ ((pulledBackDatum F D).obj j).hom = b ≫ ((pulledBackDatum F D).obj j).hom) :
    a = b := by
  simp only [objIso_hom_left_comp] at h₁
  exact pullback.hom_ext h₁ h₂

/-- The gluing isomorphism of a pullback, followed by the projection to a component of the given
datum. -/
@[reassoc]
private lemma gluing_snd_fst (F : MorphismOfSchemeFamilies.{u})
    (D : DescentData F.targetFamily.f) (i j : F.sourceFamily.I₀) :
    ((pulledBackDatum F D).gluingPullbackIso i j).hom ≫
        pullback.snd (F.sourceFamily.f i)
          (((pulledBackDatum F D).obj j).hom ≫ F.sourceFamily.f j) ≫
        (pulledBackDatumObjIso F D j).hom.left ≫
        pullback.fst (D.obj (F.familyHom.s₀ j)).hom (F.familyHom.h₀ j) =
      pulledBackDatumSourceMap F D i j ≫
        (D.gluingPullbackIso (F.familyHom.s₀ i) (F.familyHom.s₀ j)).hom ≫
        pullback.snd (F.targetFamily.f (F.familyHom.s₀ i))
          ((D.obj (F.familyHom.s₀ j)).hom ≫
            F.targetFamily.f (F.familyHom.s₀ j)) := by
  have key := congrArg (fun q ↦ q ≫ pullback.snd (F.targetFamily.f (F.familyHom.s₀ i))
      ((D.obj (F.familyHom.s₀ j)).hom ≫ F.targetFamily.f (F.familyHom.s₀ j)))
    (pulledBackDatum_gluing F D i j)
  simpa only [Category.assoc, pulledBackDatumTargetMap_comp_snd] using key

/-- The components of the pullback along `ψ` and then `φ` and of the pullback along the composite
are isomorphic. -/
def pulledBackDatumCompObjIso (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h) (hk : g ≫ h = k)
    (D : DescentData 𝒵.f) (i : 𝒳.I₀) :
    (pulledBackDatum (ofHomOver 𝒳 𝒴 g φ)
        (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D)).obj i ≅
      (pulledBackDatum (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D).obj i :=
  pullbackCompObjIso (D.obj (ψ.s₀ (φ.s₀ i))) (φ.h₀ i) (ψ.h₀ (φ.s₀ i))
    (φ.h₀ i ≫ ψ.h₀ (φ.s₀ i)) rfl

/-- The isomorphism `pulledBackDatumCompObjIso` preserves the projections to the components of
the given datum. -/
@[reassoc]
private lemma compObjIso_fst (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h) (hk : g ≫ h = k)
    (D : DescentData 𝒵.f) (i : 𝒳.I₀) :
    (pulledBackDatumCompObjIso φ ψ hk D i).hom.left ≫
        (pulledBackDatumObjIso (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D i).hom.left ≫
        pullback.fst (D.obj ((φ.comp ψ hk).s₀ i)).hom ((φ.comp ψ hk).h₀ i) =
      (pulledBackDatumObjIso (ofHomOver 𝒳 𝒴 g φ)
            (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) i).hom.left ≫
        pullback.fst ((pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D).obj (φ.s₀ i)).hom (φ.h₀ i) ≫
        (pulledBackDatumObjIso (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i)).hom.left ≫
        pullback.fst (D.obj (ψ.s₀ (φ.s₀ i))).hom (ψ.h₀ (φ.s₀ i)) := by
  simp only [objIso_hom_left_comp]
  exact pullbackCompObjIso_hom_left_fst (D.obj (ψ.s₀ (φ.s₀ i))) (φ.h₀ i) (ψ.h₀ (φ.s₀ i))
    (φ.h₀ i ≫ ψ.h₀ (φ.s₀ i)) rfl

/-- The first projection of the map between the sources for `ψ`, at indices coming from `φ`. -/
@[reassoc]
private lemma sourceMapMid_fst (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h) (hk : g ≫ h = k)
    (D : DescentData 𝒵.f) (i j : 𝒳.I₀) :
    pulledBackDatumSourceMap (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j) ≫
        pullback.fst ((D.obj ((φ.comp ψ hk).s₀ i)).hom ≫ 𝒵.f ((φ.comp ψ hk).s₀ i))
          (𝒵.f ((φ.comp ψ hk).s₀ j)) =
      pullback.fst
          (((pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D).obj (φ.s₀ i)).hom ≫ 𝒴.f (φ.s₀ i))
          (𝒴.f (φ.s₀ j)) ≫
        (pulledBackDatumObjIso (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i)).hom.left ≫
        pullback.fst (D.obj (ψ.s₀ (φ.s₀ i))).hom (ψ.h₀ (φ.s₀ i)) :=
  pulledBackDatumSourceMap_comp_fst (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j)

/-- The second projection of the map between the sources for `ψ`, at indices coming from `φ`. -/
@[reassoc]
private lemma sourceMapMid_snd (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h) (hk : g ≫ h = k)
    (D : DescentData 𝒵.f) (i j : 𝒳.I₀) :
    pulledBackDatumSourceMap (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j) ≫
        pullback.snd ((D.obj ((φ.comp ψ hk).s₀ i)).hom ≫ 𝒵.f ((φ.comp ψ hk).s₀ i))
          (𝒵.f ((φ.comp ψ hk).s₀ j)) =
      pullback.snd
          (((pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D).obj (φ.s₀ i)).hom ≫ 𝒴.f (φ.s₀ i))
          (𝒴.f (φ.s₀ j)) ≫ ψ.h₀ (φ.s₀ j) :=
  pulledBackDatumSourceMap_comp_snd (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j)

/-- The maps between the sources of the gluing isomorphisms are compatible with
`pulledBackDatumCompObjIso`. -/
lemma srcGluingMap_comp_pulledBackDatumSourceMap (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h)
    (hk : g ≫ h = k) (D : DescentData 𝒵.f) (i j : 𝒳.I₀) :
    DescentData.srcGluingMap
          (fun i ↦ (pulledBackDatumCompObjIso φ ψ hk D i).hom) i j ≫
        pulledBackDatumSourceMap (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D i j =
      pulledBackDatumSourceMap (ofHomOver 𝒳 𝒴 g φ)
          (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) i j ≫
        pulledBackDatumSourceMap (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j) := by
  refine pullback.hom_ext
    (f := (D.obj ((φ.comp ψ hk).s₀ i)).hom ≫ 𝒵.f ((φ.comp ψ hk).s₀ i))
    (g := 𝒵.f ((φ.comp ψ hk).s₀ j)) ?_ ?_
  · simp only [Category.assoc]
    rw [pulledBackDatumSourceMap_comp_fst (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D i j,
      DescentData.srcGluingMap_fst_assoc, compObjIso_fst, sourceMapMid_fst φ ψ hk D i j,
      pulledBackDatumSourceMap_comp_fst_assoc (ofHomOver 𝒳 𝒴 g φ)
        (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) i j]
  · simp only [Category.assoc]
    rw [pulledBackDatumSourceMap_comp_snd (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D i j,
      DescentData.srcGluingMap_snd_assoc, sourceMapMid_snd φ ψ hk D i j,
      pulledBackDatumSourceMap_comp_snd_assoc (ofHomOver 𝒳 𝒴 g φ)
        (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) i j]
    exact congrArg (pullback.snd _ _ ≫ ·)
      (rfl : (φ.comp ψ hk).h₀ j = φ.h₀ j ≫ ψ.h₀ (φ.s₀ j))

/-- The isomorphisms `pulledBackDatumCompObjIso` are compatible with the gluing isomorphisms. -/
lemma pulledBackDatumCompObjIso_gluing (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h)
    (hk : g ≫ h = k) (D : DescentData 𝒵.f) (i j : 𝒳.I₀) :
    DescentData.srcGluingMap
          (fun i ↦ (pulledBackDatumCompObjIso φ ψ hk D i).hom) i j ≫
        ((pulledBackDatum (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D).gluingPullbackIso i j).hom =
      ((pulledBackDatum (ofHomOver 𝒳 𝒴 g φ)
            (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D)).gluingPullbackIso i j).hom ≫
        DescentData.tgtGluingMap
          (fun i ↦ (pulledBackDatumCompObjIso φ ψ hk D i).hom) i j := by
  apply pullback.hom_ext
  · simp only [Category.assoc]
    rw [DescentData.gluingPullbackIso_hom_fst', DescentData.tgtGluingMap_fst,
      DescentData.srcGluingMap_fst_assoc, DescentData.gluingPullbackIso_hom_fst', Over.w]
  · refine hom_ext_objIso (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D j ?_ ?_
    · simp only [Category.assoc]
      rw [gluing_snd_fst (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D i j,
        DescentData.tgtGluingMap_snd_assoc, compObjIso_fst,
        gluing_snd_fst_assoc (ofHomOver 𝒳 𝒴 g φ)
          (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) i j,
        gluing_snd_fst (ofHomOver 𝒴 𝒵 h ψ) D (φ.s₀ i) (φ.s₀ j),
        ← Category.assoc, srcGluingMap_comp_pulledBackDatumSourceMap φ ψ hk D i j]
      exact Category.assoc _ _ _
    · simp only [Category.assoc]
      rw [DescentData.tgtGluingMap_snd_assoc,
        Over.w (pulledBackDatumCompObjIso φ ψ hk D j).hom,
        DescentData.gluingPullbackIso_hom_snd, DescentData.gluingPullbackIso_hom_snd,
        DescentData.srcGluingMap_snd]

/-- For morphisms of families `φ : 𝒳 ⟶ 𝒴` and `ψ : 𝒴 ⟶ 𝒵`, the pullback of a descent datum along
`ψ` and then along `φ` is isomorphic to its pullback along the composite. -/
def pulledBackDatumCompIso (φ : 𝒳.HomOver 𝒴 g) (ψ : 𝒴.HomOver 𝒵 h) (hk : g ≫ h = k)
    (D : DescentData 𝒵.f) :
    pulledBackDatum (ofHomOver 𝒳 𝒴 g φ) (pulledBackDatum (ofHomOver 𝒴 𝒵 h ψ) D) ≅
      pulledBackDatum (ofHomOver 𝒳 𝒵 k (φ.comp ψ hk)) D :=
  DescentData.isoOfComponents (pulledBackDatumCompObjIso φ ψ hk D)
    (pulledBackDatumCompObjIso_gluing φ ψ hk D)

end MorphismOfSchemeFamilies

end AlgebraicGeometry

end

end
