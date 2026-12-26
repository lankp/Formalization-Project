/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank

This file is not part of AxiomMath/Stacks (https://github.com/AxiomMath/Stacks); it was added to this
copy of commit f56a316 in 2026.  results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import StacksFrontier.Homology.Tor.DerivedTensor
public import StacksFrontier.Homology.Tor.ModuleKFlatDescent

/-!
# A derived tensor product datum over a ring is unique up to a unique isomorphism

Let `R` be a commutative ring. A derived tensor product datum (Stacks 064M)
`CochainComplex.DerivedTensor.DerivedTensorProduct R` is a bifunctor on `D(R)` together with
natural comparison isomorphisms `K ⊗^L L ≅ K ⊗ L` with the total tensor product, for K-flat
complexes `K`, `L`. For two data `T` and `T'` there is a natural isomorphism
`T.tensor ≅ T'.tensor` carrying the comparisons of `T` to those of `T'`, and it is the only
natural transformation with that property; it carries the right unit isomorphism of `T` to that
of `T'`.

## Main definitions

* `CochainComplex.DerivedTensor.DerivedTensorProduct.tensorIso`: the isomorphism
  `T.tensor ≅ T'.tensor`.

## Main results

* `CochainComplex.DerivedTensor.DerivedTensorProduct.tensorIso_hom_app_app_comp_comparison`: it
  carries the comparisons of `T` to those of `T'`.
* `CochainComplex.DerivedTensor.DerivedTensorProduct.eq_tensorIso_hom`: it is the only natural
  transformation that does.
* `CochainComplex.DerivedTensor.DerivedTensorProduct.tensorIso_refl`, `tensorIso_trans`,
  `tensorIso_symm`: the comparison of a datum with itself is the identity, comparisons compose,
  and the reverse comparison is the inverse.
* `…DerivedTensorProduct.tensorIso_hom_app_app_comp_rightUnitor_hom_app`: it carries the right
  unit isomorphism `K ⊗^L R ≅ K` of `T` to that of `T'`.

## Implementation notes

`D(R)` is the localization of the K-flat objects of the homotopy category at the
quasi-isomorphisms (`CochainComplex.DerivedTensor.kFlatHomotopyQ_isLocalization`, which rests on
the K-flat resolutions of Stacks 06Y4). On pairs of
such objects the two bifunctors are identified by the two comparisons, and that identification
descends to `D(R) × D(R)`; uniqueness is the uniqueness of natural transformations out of a
localization.

## References

* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor.DerivedTensorProduct

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]

attribute [local instance] kFlatHomotopyQ_isLocalization

/-- The restriction of a bifunctor on `D(R)` to pairs of K-flat objects of the homotopy category,
lifted along the localization to the bifunctor itself. -/
@[instance_reducible]
def restrictionLifting (F : DObj R ⥤ DObj R ⥤ DObj R) :
    Localization.Lifting₂ (kFlatHomotopyQ R) (kFlatHomotopyQ R) (kFlatHomotopyQuasiIso R)
      (kFlatHomotopyQuasiIso R)
      ((((Functor.whiskeringLeft₂ (DObj R)).obj (kFlatHomotopyQ R)).obj (kFlatHomotopyQ R)).obj F)
      F where
  iso := Iso.refl _

attribute [local instance] restrictionLifting

/-- The isomorphism between the image in `D(R)` of a K-flat object of the homotopy category and the
image of its underlying complex. -/
def kFlatHomotopyQIso (M : (kFlatHomotopyObjects R).FullSubcategory) :
    (kFlatHomotopyQ R).obj M ≅ DerivedCategory.Q.obj M.obj.as :=
  (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app M.obj.as

/-- The comparison `T.comparison` of a datum, read at a pair of K-flat objects of the homotopy
category: an isomorphism with the image of the total tensor product of their underlying
complexes. -/
def kFlatComparison (T : DerivedTensorProduct R) (M N : (kFlatHomotopyObjects R).FullSubcategory) :
    (T.tensor.obj ((kFlatHomotopyQ R).obj M)).obj ((kFlatHomotopyQ R).obj N) ≅
      DerivedCategory.Q.obj (M.obj.as ⊗ N.obj.as) :=
  (T.tensor.mapIso (kFlatHomotopyQIso M)).app _ ≪≫
    (T.tensor.obj _).mapIso (kFlatHomotopyQIso N) ≪≫
    T.comparison M.obj.as N.obj.as M.property N.property

/-- If a chain map `b` represents a morphism `g` of K-flat objects of the homotopy category, then
the image of `g` in `D(R)`, read through `kFlatHomotopyQIso`, is the image of `b`. -/
@[reassoc]
theorem kFlatHomotopyQ_map_comp_kFlatHomotopyQIso_hom
    {M N : (kFlatHomotopyObjects R).FullSubcategory} (g : M ⟶ N)
    (b : M.obj.as ⟶ N.obj.as)
    (hb : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map b = g.hom) :
    (kFlatHomotopyQ R).map g ≫ (kFlatHomotopyQIso N).hom =
      (kFlatHomotopyQIso M).hom ≫ DerivedCategory.Q.map b := by
  have h := (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality b
  rw [Functor.comp_map, hb] at h
  exact h

/-- The comparison of a datum is natural in the second complex alone. -/
@[reassoc]
theorem comparison_naturality_right (T : DerivedTensorProduct R)
    (K : CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (b : L ⟶ L') (hK : CochainComplex.KFlat.{u, u} K)
    (hL : CochainComplex.KFlat.{u, u} L)
    (hL' : CochainComplex.KFlat.{u, u} L') :
    (T.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map b) ≫
        (T.comparison K L' hK hL').hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 K) b) := by
  simpa only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] using
    T.comparison_naturality (𝟙 K) b hK hK hL hL'

/-- The comparison of a datum is natural in the first complex alone. -/
@[reassoc]
theorem comparison_naturality_left (T : DerivedTensorProduct R)
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} (a : K ⟶ K')
    (L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
    (hK' : CochainComplex.KFlat.{u, u} K') (hL : CochainComplex.KFlat.{u, u} L) :
    (T.tensor.map (DerivedCategory.Q.map a)).app (DerivedCategory.Q.obj L) ≫
        (T.comparison K' L hK' hL).hom =
      (T.comparison K L hK hL).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom a (𝟙 L)) := by
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp] using
    T.comparison_naturality a (𝟙 L) hK hK' hL hL

/-- The comparison of a datum at K-flat objects is natural in the second object. -/
@[reassoc]
theorem kFlatComparison_naturality_right (T : DerivedTensorProduct R)
    (M : (kFlatHomotopyObjects R).FullSubcategory) {N N' : (kFlatHomotopyObjects R).FullSubcategory}
    (g : N ⟶ N') (b : N.obj.as ⟶ N'.obj.as)
    (hb : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map b = g.hom) :
    (T.tensor.obj ((kFlatHomotopyQ R).obj M)).map ((kFlatHomotopyQ R).map g) ≫
        (kFlatComparison T M N').hom =
      (kFlatComparison T M N).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom (𝟙 M.obj.as) b) := by
  have h := congrArg (T.tensor.obj (DerivedCategory.Q.obj M.obj.as)).map
    (kFlatHomotopyQ_map_comp_kFlatHomotopyQIso_hom g b hb)
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at h
  simp only [kFlatComparison, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [NatTrans.naturality_assoc]
  congr 1
  rw [← Category.assoc, h, Category.assoc,
    comparison_naturality_right T _ b M.property N.property N'.property]

/-- The comparison of a datum at K-flat objects is natural in the first object. -/
@[reassoc]
theorem kFlatComparison_naturality_left (T : DerivedTensorProduct R)
    {M M' : (kFlatHomotopyObjects R).FullSubcategory} (f : M ⟶ M')
    (a : M.obj.as ⟶ M'.obj.as)
    (ha : (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).map a = f.hom)
    (N : (kFlatHomotopyObjects R).FullSubcategory) :
    (T.tensor.map ((kFlatHomotopyQ R).map f)).app ((kFlatHomotopyQ R).obj N) ≫
        (kFlatComparison T M' N).hom =
      (kFlatComparison T M N).hom ≫
        DerivedCategory.Q.map (HomologicalComplex.tensorHom a (𝟙 N.obj.as)) := by
  have h := congrArg (fun φ ↦ (T.tensor.map φ).app ((kFlatHomotopyQ R).obj N))
    (kFlatHomotopyQ_map_comp_kFlatHomotopyQIso_hom f a ha)
  rw [CategoryTheory.Functor.map_comp, NatTrans.comp_app, CategoryTheory.Functor.map_comp,
    NatTrans.comp_app] at h
  simp only [kFlatComparison, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  have hn := (T.tensor.map (DerivedCategory.Q.map a)).naturality (kFlatHomotopyQIso N).hom
  rw [← Category.assoc, h, Category.assoc]
  congr 1
  rw [← Category.assoc, ← hn, Category.assoc,
    comparison_naturality_left T a _ M.property M'.property N.property]

/-- The comparison of `T` followed by the inverse of the comparison of `T'`, at K-flat objects, is
natural in the second object. -/
theorem kFlatComparison_trans_symm_naturality_right (T T' : DerivedTensorProduct R)
    (M : (kFlatHomotopyObjects R).FullSubcategory) {N N' : (kFlatHomotopyObjects R).FullSubcategory}
    (g : N ⟶ N') :
    (T.tensor.obj ((kFlatHomotopyQ R).obj M)).map ((kFlatHomotopyQ R).map g) ≫
        (kFlatComparison T M N' ≪≫ (kFlatComparison T' M N').symm).hom =
      (kFlatComparison T M N ≪≫ (kFlatComparison T' M N).symm).hom ≫
        (T'.tensor.obj ((kFlatHomotopyQ R).obj M)).map ((kFlatHomotopyQ R).map g) := by
  obtain ⟨b, hb⟩ := (HomotopyCategory.quotient (ModuleCat.{u} R)
    (ComplexShape.up ℤ)).map_surjective g.hom
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
    kFlatComparison_naturality_right T M g b hb, Category.assoc, Category.assoc,
    Iso.cancel_iso_hom_left,
    Iso.comp_inv_eq, Category.assoc, kFlatComparison_naturality_right T' M g b hb,
    Iso.inv_hom_id_assoc]

/-- The comparison of `T` followed by the inverse of the comparison of `T'`, at K-flat objects, is
natural in the first object. -/
theorem kFlatComparison_trans_symm_naturality_left (T T' : DerivedTensorProduct R)
    {M M' : (kFlatHomotopyObjects R).FullSubcategory} (f : M ⟶ M')
    (N : (kFlatHomotopyObjects R).FullSubcategory) :
    (T.tensor.map ((kFlatHomotopyQ R).map f)).app ((kFlatHomotopyQ R).obj N) ≫
        (kFlatComparison T M' N ≪≫ (kFlatComparison T' M' N).symm).hom =
      (kFlatComparison T M N ≪≫ (kFlatComparison T' M N).symm).hom ≫
        (T'.tensor.map ((kFlatHomotopyQ R).map f)).app ((kFlatHomotopyQ R).obj N) := by
  obtain ⟨a, ha⟩ := (HomotopyCategory.quotient (ModuleCat.{u} R)
    (ComplexShape.up ℤ)).map_surjective f.hom
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc,
    kFlatComparison_naturality_left T f a ha N, Category.assoc, Category.assoc,
    Iso.cancel_iso_hom_left,
    Iso.comp_inv_eq, Category.assoc, kFlatComparison_naturality_left T' f a ha N,
    Iso.inv_hom_id_assoc]

/-- The comparison of two data on pairs of K-flat objects of the homotopy category: the comparison
of the first followed by the inverse of the comparison of the second. -/
def kFlatTensorIso (T T' : DerivedTensorProduct R) :
    (((Functor.whiskeringLeft₂ (DObj R)).obj (kFlatHomotopyQ R)).obj (kFlatHomotopyQ R)).obj
        T.tensor ≅
      (((Functor.whiskeringLeft₂ (DObj R)).obj (kFlatHomotopyQ R)).obj (kFlatHomotopyQ R)).obj
        T'.tensor :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun N ↦ kFlatComparison T M N ≪≫ (kFlatComparison T' M N).symm)
      (fun g ↦ kFlatComparison_trans_symm_naturality_right T T' M g))
    (fun f ↦ NatTrans.ext (funext fun N ↦ kFlatComparison_trans_symm_naturality_left T T' f N))

/-- **The comparison of two derived tensor product data over a ring**: the natural isomorphism
`T.tensor ≅ T'.tensor` obtained by descending, along the localization of the K-flat objects of the
homotopy category, the identification of the two bifunctors through their comparisons. -/
def tensorIso (T T' : DerivedTensorProduct R) : T.tensor ≅ T'.tensor :=
  Localization.lift₂NatIso (kFlatHomotopyQ R) (kFlatHomotopyQ R) (kFlatHomotopyQuasiIso R)
    (kFlatHomotopyQuasiIso R)
    ((((Functor.whiskeringLeft₂ (DObj R)).obj (kFlatHomotopyQ R)).obj (kFlatHomotopyQ R)).obj
      T.tensor)
    ((((Functor.whiskeringLeft₂ (DObj R)).obj (kFlatHomotopyQ R)).obj (kFlatHomotopyQ R)).obj
      T'.tensor)
    T.tensor T'.tensor (kFlatTensorIso T T')

/-- On a pair of K-flat objects of the homotopy category the comparison `tensorIso T T'` is
`kFlatComparison` of `T` followed by the inverse of `kFlatComparison` of `T'`. -/
theorem tensorIso_hom_app_app_kFlatHomotopyQ (T T' : DerivedTensorProduct R)
    (M N : (kFlatHomotopyObjects R).FullSubcategory) :
    ((tensorIso T T').hom.app ((kFlatHomotopyQ R).obj M)).app ((kFlatHomotopyQ R).obj N) =
      (kFlatComparison T M N).hom ≫ (kFlatComparison T' M N).inv := by
  refine (Localization.lift₂NatTrans_app_app (kFlatHomotopyQ R) (kFlatHomotopyQ R)
    (kFlatHomotopyQuasiIso R) (kFlatHomotopyQuasiIso R) _ _ T.tensor T'.tensor
    (kFlatTensorIso T T').hom M N).trans ?_
  change 𝟙 _ ≫ ((kFlatComparison T M N).hom ≫ (kFlatComparison T' M N).inv) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

/-- A natural transformation of bifunctors on `D(R)`, at a pair of K-flat objects of the homotopy
category, read through `kFlatHomotopyQIso` at the underlying complexes. -/
private theorem app_app_kFlatHomotopyQ_comp {T T' : DerivedTensorProduct R}
    (θ : T.tensor ⟶ T'.tensor) (M N : (kFlatHomotopyObjects R).FullSubcategory) :
    (T.tensor.map (kFlatHomotopyQIso M).hom).app ((kFlatHomotopyQ R).obj N) ≫
        (T.tensor.obj (DerivedCategory.Q.obj M.obj.as)).map (kFlatHomotopyQIso N).hom ≫
        (θ.app (DerivedCategory.Q.obj M.obj.as)).app (DerivedCategory.Q.obj N.obj.as) =
      (θ.app ((kFlatHomotopyQ R).obj M)).app ((kFlatHomotopyQ R).obj N) ≫
        (T'.tensor.map (kFlatHomotopyQIso M).hom).app ((kFlatHomotopyQ R).obj N) ≫
        (T'.tensor.obj (DerivedCategory.Q.obj M.obj.as)).map (kFlatHomotopyQIso N).hom := by
  rw [(θ.app _).naturality, ← Category.assoc, ← Category.assoc, NatTrans.naturality_app]

/-- A natural transformation `T.tensor ⟶ T'.tensor` carrying the comparisons of `T` to those of
`T'` is, at a pair of K-flat objects of the homotopy category, `kFlatComparison` of `T` followed
by the inverse of `kFlatComparison` of `T'`. -/
private theorem app_app_kFlatHomotopyQ_eq_of_comp_comparison (T T' : DerivedTensorProduct R)
    (θ : T.tensor ⟶ T'.tensor)
    (hθ : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
      (hL : CochainComplex.KFlat.{u, u} L),
      (θ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          (T'.comparison K L hK hL).hom =
        (T.comparison K L hK hL).hom)
    (M N : (kFlatHomotopyObjects R).FullSubcategory) :
    (θ.app ((kFlatHomotopyQ R).obj M)).app ((kFlatHomotopyQ R).obj N) =
      (kFlatComparison T M N).hom ≫ (kFlatComparison T' M N).inv := by
  have hnat := app_app_kFlatHomotopyQ_comp θ M N
  have h := hnat =≫ (T'.comparison M.obj.as N.obj.as M.property N.property).hom
  simp only [Category.assoc] at h
  rw [hθ] at h
  rw [Iso.eq_comp_inv]
  simp only [kFlatComparison, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  exact h.symm

/-- `tensorIso_hom_app_app_comp_comparison` at the complexes underlying K-flat objects of the
homotopy category. -/
private theorem tensorIso_hom_app_app_comp_comparison_of_kFlatHomotopyObjects
    (T T' : DerivedTensorProduct R)
    (M N : (kFlatHomotopyObjects R).FullSubcategory) :
    ((tensorIso T T').hom.app (DerivedCategory.Q.obj M.obj.as)).app
        (DerivedCategory.Q.obj N.obj.as) ≫
        (T'.comparison M.obj.as N.obj.as M.property N.property).hom =
      (T.comparison M.obj.as N.obj.as M.property N.property).hom := by
  have hnat := app_app_kFlatHomotopyQ_comp (tensorIso T T').hom M N
  have h := hnat =≫ (T'.comparison M.obj.as N.obj.as M.property N.property).hom
  simp only [Category.assoc] at h
  rw [tensorIso_hom_app_app_kFlatHomotopyQ] at h
  rw [← cancel_epi ((T.tensor.map (kFlatHomotopyQIso M).hom).app ((kFlatHomotopyQ R).obj N) ≫
      (T.tensor.obj (DerivedCategory.Q.obj M.obj.as)).map (kFlatHomotopyQIso N).hom),
    Category.assoc, Category.assoc, h]
  simp [kFlatComparison]

/-- **The comparison of two data carries the K-flat comparisons of the first to those of the
second**: for K-flat complexes `K`, `L`, the K-flat comparison `K ⊗^L L ≅ K ⊗ L` of `T` is
`tensorIso T T'` followed by the K-flat comparison of `T'`. -/
@[reassoc (attr := simp)]
theorem tensorIso_hom_app_app_comp_comparison (T T' : DerivedTensorProduct R)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
    (hL : CochainComplex.KFlat.{u, u} L) :
    ((tensorIso T T').hom.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
        (T'.comparison K L hK hL).hom =
      (T.comparison K L hK hL).hom :=
  tensorIso_hom_app_app_comp_comparison_of_kFlatHomotopyObjects T T'
    ⟨(HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj K, hK⟩
    ⟨(HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.up ℤ)).obj L, hL⟩

/-- **The comparison of two data is the only natural transformation carrying the K-flat comparisons
of the first to those of the second.** -/
theorem eq_tensorIso_hom (T T' : DerivedTensorProduct R) (θ : T.tensor ⟶ T'.tensor)
    (hθ : ∀ (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K)
      (hL : CochainComplex.KFlat.{u, u} L),
      (θ.app (DerivedCategory.Q.obj K)).app (DerivedCategory.Q.obj L) ≫
          (T'.comparison K L hK hL).hom =
        (T.comparison K L hK hL).hom) :
    θ = (tensorIso T T').hom :=
  Localization.natTrans₂_ext (kFlatHomotopyQ R) (kFlatHomotopyQ R) (kFlatHomotopyQuasiIso R)
    (kFlatHomotopyQuasiIso R) fun M N ↦
      (app_app_kFlatHomotopyQ_eq_of_comp_comparison T T' θ hθ M N).trans
        (tensorIso_hom_app_app_kFlatHomotopyQ T T' M N).symm

/-- The comparison of a datum with itself is the identity. -/
@[simp]
theorem tensorIso_refl (T : DerivedTensorProduct R) : tensorIso T T = Iso.refl T.tensor :=
  Iso.ext (eq_tensorIso_hom T T (𝟙 T.tensor) fun _ _ _ _ ↦ Category.id_comp _).symm

/-- The comparisons of three data compose. -/
@[simp]
theorem tensorIso_trans (T T' T'' : DerivedTensorProduct R) :
    tensorIso T T' ≪≫ tensorIso T' T'' = tensorIso T T'' :=
  Iso.ext (eq_tensorIso_hom T T'' _ fun K L hK hL ↦ by simp)

/-- The comparison in the other direction is the inverse comparison. -/
@[simp]
theorem tensorIso_symm (T T' : DerivedTensorProduct R) :
    (tensorIso T T').symm = tensorIso T' T :=
  Iso.ext (eq_tensorIso_hom T' T _ fun K L hK hL ↦ by
    rw [Iso.symm_hom, ← tensorIso_hom_app_app_comp_comparison T T' K L hK hL,
      Iso.inv_hom_id_app_app_assoc])

/-- **The right unit isomorphism does not depend on the datum**: the comparison of two data carries
the right unit isomorphism `K ⊗^L R ≅ K` of the first to that of the second. -/
theorem tensorIso_hom_app_app_comp_rightUnitor_hom_app (T T' : DerivedTensorProduct R)
    (K : DObj R) :
    ((tensorIso T T').hom.app K).app
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≫
        T'.rightUnitor.hom.app K =
      T.rightUnitor.hom.app K := by
  have h := OneSided.natTrans_ext_of_kFlat R
    (NatTrans.flipApp (tensorIso T T').hom
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≫
      T'.rightUnitor.hom)
    T.rightUnitor.hom fun K hK ↦ by
      rw [NatTrans.comp_app, ← T.rightUnitor_comparison K hK KFlatHomotopyTensor.kFlat_unit,
        ← T'.rightUnitor_comparison K hK KFlatHomotopyTensor.kFlat_unit]
      exact tensorIso_hom_app_app_comp_comparison_assoc T T' K _ hK _ _
  exact NatTrans.congr_app h K

end CochainComplex.DerivedTensor.DerivedTensorProduct
