/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/EffectivityAlongCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.CanonicalDatumAlongRefinement
public import SchemeTheory.Descent.Scheme.FamilyCoproduct

/-!
# Effectivity of descent data and the coproduct of a family

Descent data for a family `f i : X i ⟶ S` of morphisms of schemes are equivalent to descent data for
the morphism `∐ X i ⟶ S`.  The equivalence preserves canonical descent data, so a descent datum for
the family is effective if the corresponding one for the morphism is.

## Main definitions

* `AlgebraicGeometry.DescentData.canonicalCoproductIso`: the equivalence preserves canonical descent
  data.

## Main results

* `AlgebraicGeometry.isPullback_sigmaDesc_sigmaMap`: `W ×_S ∐ X i` is the coproduct of the fibre
  products `W ×_S X i`.
* `AlgebraicGeometry.DescentData.isFamilyEffective_of_coproduct`: effectivity.

## References

* [Stacks Project, Tag 023X](https://stacks.math.columbia.edu/tag/023X)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}} {X : I → Scheme.{u}}

/-- For a family `f i : X i ⟶ S` and a scheme `W` over `S`, the fibre product `W ×_S ∐ X i` is
the coproduct of the fibre products `W ×_S X i`. -/
theorem isPullback_sigmaDesc_sigmaMap (f : ∀ i, X i ⟶ S) (W : Over S) :
    IsPullback (Sigma.desc (fun i ↦ pullback.fst W.hom (f i)))
      (Limits.Sigma.map (fun i ↦ pullback.snd W.hom (f i))) W.hom (Sigma.desc f) :=
  (isUniversalColimit_sigmaCofan X).isPullback_of_isColimit_left f (Sigma.desc f) W.hom
    (fun i ↦ pullback.fst W.hom (f i)) (fun i ↦ pullback.snd W.hom (f i))
    (fun i ↦ IsPullback.of_hasPullback W.hom (f i)) (coproductIsCoproduct _)

namespace DescentData

variable {f : ∀ i, X i ⟶ S}

/-- Two morphisms from the source of the gluing isomorphism of the datum for the morphism from the
coproduct agree if they agree on the sources of all gluing isomorphisms of the descent datum. -/
private lemma coproductSourceMap_hom_ext (c : FamilyCoproductEquivalence f)
    (D : DescentData f) {Z : Scheme.{u}}
    {a b : pullback (((c.equivalence.functor.obj D).obj ()).hom ≫ Sigma.desc f)
      (Sigma.desc f) ⟶ Z}
    (h : ∀ i j, c.sourceMap D i j ≫ a = c.sourceMap D i j ≫ b) : a = b := by
  let C := Cofan.mk ((c.equivalence.functor.obj D).obj ()).left
    (fun i ↦ Sigma.ι (fun i ↦ (D.obj i).left) i ≫ (c.objIso D).inv.left)
  have hC : IsColimit C := (coproductIsCoproduct (fun i ↦ (D.obj i).left)).ofIsoColimit
    (Cocone.ext ((Over.forget _).mapIso (c.objIso D)).symm (by intro j; rfl))
  let E := Cofan.mk _ (fun r : I × I ↦ c.sourceMap D r.1 r.2)
  have hE : Nonempty (IsColimit E) :=
    ((isUniversalColimit_sigmaCofan _).of_iso
      ((coproductIsCoproduct _).uniqueUpToIso hC)).nonempty_isColimit_prod_of_isPullback
      (isUniversalColimit_sigmaCofan X) (fun i ↦ (D.obj i).hom ≫ f i) f
      (((c.equivalence.functor.obj D).obj ()).hom ≫ Sigma.desc f) (Sigma.desc f)
      (fun i j ↦ IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
      (d := E) (Iso.refl _)
      (by intro i; dsimp [C]; simp [Category.assoc, Over.w_assoc])
      (by intro i; simp)
      (by intro i j; simpa [E, C] using c.sourceMap_fst D i j)
      (by intro i j; simpa [E] using c.sourceMap_snd D i j)
  exact Cofan.IsColimit.hom_ext hE.some a b (fun r ↦ h r.1 r.2)

/-- If morphisms `p i : D.obj i ⟶ U` are preserved by the gluing isomorphisms of `D`, then the
morphism `q` which they give on the coproduct is preserved by the gluing isomorphism there. -/
private lemma coproduct_gluing_proj (c : FamilyCoproductEquivalence f)
    (D : DescentData f) {U : Scheme.{u}} (p : ∀ i, (D.obj i).left ⟶ U)
    (q : ((c.equivalence.functor.obj D).obj ()).left ⟶ U)
    (hq : ∀ i, Sigma.ι (fun i ↦ (D.obj i).left) i ≫ (c.objIso D).inv.left ≫ q = p i)
    (hp : ∀ i j, (D.gluingPullbackIso i j).hom ≫ pullback.snd _ _ ≫ p j =
      pullback.fst _ _ ≫ p i) :
    ((c.equivalence.functor.obj D).gluingPullbackIso () ()).hom ≫
        pullback.snd _ _ ≫ q = pullback.fst _ _ ≫ q := by
  apply coproductSourceMap_hom_ext c D
  intro i j
  rw [← Category.assoc, c.gluing, Category.assoc, ← Category.assoc (c.targetMap D i j),
    c.targetMap_snd, Category.assoc, Category.assoc, hq, hp, ← Category.assoc, c.sourceMap_fst,
    Category.assoc, Category.assoc, hq]

/-- The member of the datum corresponding to the canonical descent datum of `W` is `W ×_S ∐ X i`. -/
private def canonicalCoproductComponentIso (f : ∀ i, X i ⟶ S) (W : Over S) :
    ((familyCoproductEquivalence f).equivalence.functor.obj
        ((canonicalFamilyDescentFunctor f).functor.obj W)).obj () ≅
      (Over.pullback (Sigma.desc f)).obj W := by
  let C := (canonicalFamilyDescentFunctor f).functor.obj W
  let e (i : I) : C.obj i ≅ (Over.pullback (f i)).obj W :=
    eqToIso ((canonicalFamilyDescentFunctor f).obj W i)
  let a : Over.mk (Limits.Sigma.map (fun i ↦ (C.obj i).hom)) ≅
      Over.mk (Limits.Sigma.map (fun i ↦ pullback.snd W.hom (f i))) :=
    Over.isoMk (Sigma.mapIso (fun i ↦ (Over.forget (X i)).mapIso (e i))) (by
      apply Sigma.hom_ext
      intro i
      simp [Category.assoc, ← Over.w (e i).hom])
  exact (familyCoproductEquivalence f).objIso C ≪≫ a ≪≫
    Over.isoMk (isPullback_sigmaDesc_sigmaMap f W).isoPullback
      (isPullback_sigmaDesc_sigmaMap f W).isoPullback_hom_snd

/-- The isomorphism `canonicalCoproductComponentIso` preserves the projections to `W`. -/
private lemma canonicalCoproductComponentIso_proj (f : ∀ i, X i ⟶ S) (W : Over S) (i : I) :
    let c := familyCoproductEquivalence f
    let C := (canonicalFamilyDescentFunctor f).functor.obj W
    Sigma.ι (fun i ↦ (C.obj i).left) i ≫ (c.objIso C).inv.left ≫
        (canonicalCoproductComponentIso f W).hom.left ≫
          pullback.fst W.hom (Sigma.desc f) =
      (eqToHom ((canonicalFamilyDescentFunctor f).obj W i)).left ≫
        pullback.fst W.hom (f i) := by
  dsimp only
  simp only [canonicalCoproductComponentIso, Iso.trans_hom, Over.comp_left,
    Over.isoMk_hom_left, Category.assoc, IsPullback.isoPullback_hom_fst]
  simp only [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
  simp only [Category.assoc]
  simp only [Over.mk_left, Category.id_comp, Sigma.ι_mapIso_hom_assoc, Sigma.ι_comp_desc,
    Functor.mapIso_hom, eqToIso.hom, Over.forget_map]

/-- The descent datum for `∐ X i ⟶ S` corresponding to the canonical descent datum of `W` for the
family is the canonical descent datum of `W`. -/
@[no_expose]
def canonicalCoproductIso (f : ∀ i, X i ⟶ S) (W : Over S) :
    (familyCoproductEquivalence f).equivalence.functor.obj
        ((canonicalFamilyDescentFunctor f).functor.obj W) ≅
      (canonicalFamilyDescentFunctor (fun _ : Unit ↦ Sigma.desc f)).functor.obj W :=
  DescentData.isoCanonicalDatum _ W (fun _ ↦ canonicalCoproductComponentIso f W) (by
    rintro ⟨⟩ ⟨⟩
    exact coproduct_gluing_proj (familyCoproductEquivalence f)
      ((canonicalFamilyDescentFunctor f).functor.obj W)
      (fun i ↦ (eqToHom ((canonicalFamilyDescentFunctor f).obj W i)).left ≫
        pullback.fst W.hom (f i))
      ((canonicalCoproductComponentIso f W).hom.left ≫
        pullback.fst W.hom (Sigma.desc f))
      (canonicalCoproductComponentIso_proj f W)
      ((canonicalFamilyDescentFunctor f).gluing W))

/-- A descent datum for a family is effective if the corresponding one for the morphism from the
coproduct is. -/
theorem isFamilyEffective_of_coproduct (f : ∀ i, X i ⟶ S) {D : DescentData f}
    (h : ((familyCoproductEquivalence f).equivalence.functor.obj D).IsFamilyEffective) :
    D.IsFamilyEffective := by
  obtain ⟨W, ⟨e⟩⟩ := h
  exact ⟨W, ⟨(familyCoproductEquivalence f).equivalence.fullyFaithfulFunctor.preimageIso
    (canonicalCoproductIso f W ≪≫ e)⟩⟩

end DescentData

end AlgebraicGeometry

end

end
