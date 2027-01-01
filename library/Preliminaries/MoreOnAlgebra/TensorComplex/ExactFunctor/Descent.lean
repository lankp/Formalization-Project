/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TensorComplex/ExactFunctor/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Tensor–total functors and their descent to the homotopy category

For a cochain complex `G`, the functors `Tot(G ⊗ -)` and `Tot(- ⊗ G)` are additive, preserve
homotopies and descend to functors on the homotopy category that commute with the shift.

## Implementation notes

The three lemmas `…_assoc` are stated by hand: `@[reassoc]` does not unfold `tleftCochain` and
`trightCochain` and so leaves their composites associated to the left.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits

/-- The degree of the summand `(p, q)` in the total complex shape on `ℤ × ℤ` is `p + q`. -/
theorem ComplexShape.π_up (p q : ℤ) :
    ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = p + q :=
  rfl

namespace CochainComplex

variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C] [HasZeroObject C]
  [HasBinaryBiproducts C]
  [(curriedTensor C).Additive] [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
      HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)]

/-- The functor `F ↦ Tot(G ⊗ F)` on cochain complexes. See also [SGA, 4 XVII 7.3.3],
[SGA, 7 VII 3.6]. -/
noncomputable def tleftCochain (G : CochainComplex C ℤ) :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (curriedTensor C).map₂CochainComplex.obj G

/-- The functor `F ↦ Tot(F ⊗ G)` on cochain complexes. See also [SGA, 4 XVII 7.3.3]. -/
noncomputable def trightCochain (G : CochainComplex C ℤ) :
    CochainComplex C ℤ ⥤ CochainComplex C ℤ :=
  (curriedTensor C).map₂CochainComplex.flip.obj G

/-- The functor `Tot(G ⊗ -)` is additive. -/
instance tleftCochain_additive (G : CochainComplex C ℤ) : (tleftCochain G).Additive := by
  constructor
  intro X Y f g
  change HomologicalComplex.mapBifunctorMap (𝟙 G) (f + g) (curriedTensor C) (ComplexShape.up ℤ)
      = HomologicalComplex.mapBifunctorMap (𝟙 G) f (curriedTensor C) (ComplexShape.up ℤ)
        + HomologicalComplex.mapBifunctorMap (𝟙 G) g (curriedTensor C) (ComplexShape.up ℤ)
  ext n i₁ i₂ h
  rw [HomologicalComplex.add_f_apply,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h,
    Preadditive.comp_add,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h]
  simp only [HomologicalComplex.add_f_apply, Functor.map_add,
    Preadditive.add_comp, Preadditive.comp_add]

/-- The functor `Tot(- ⊗ G)` is additive. -/
instance trightCochain_additive (G : CochainComplex C ℤ) : (trightCochain G).Additive := by
  constructor
  intro X Y f g
  change HomologicalComplex.mapBifunctorMap (f + g) (𝟙 G) (curriedTensor C) (ComplexShape.up ℤ)
      = HomologicalComplex.mapBifunctorMap f (𝟙 G) (curriedTensor C) (ComplexShape.up ℤ)
        + HomologicalComplex.mapBifunctorMap g (𝟙 G) (curriedTensor C) (ComplexShape.up ℤ)
  ext n i₁ i₂ h
  rw [HomologicalComplex.add_f_apply,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h,
    Preadditive.comp_add,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h,
    HomologicalComplex.ι_mapBifunctorMap _ _ _ _ i₁ i₂ n h]
  simp only [HomologicalComplex.add_f_apply, Functor.map_add,
    Preadditive.add_comp, NatTrans.app_add]

/-- `F` preserves the chain-homotopy relation: homotopic morphisms have homotopic images.
This is the condition that lets a cochain-level functor descend to the homotopy category
("homotopic morphisms are sent to homotopic morphisms"). -/
def PreservesHomotopyRel (F : CochainComplex C ℤ ⥤ CochainComplex C ℤ) : Prop :=
  ∀ {X Y : CochainComplex C ℤ} {f g : X ⟶ Y},
    homotopic C (ComplexShape.up ℤ) f g → homotopic C (ComplexShape.up ℤ) (F.map f) (F.map g)

/-- The Koszul sign `ε₁` of the total complex shape on `ℤ × ℤ` is trivial. -/
private theorem up_ε₁_eq (a b : ℤ) :
    (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = 1 := rfl

/-- The Koszul sign `ε₂` of the total complex shape on `ℤ × ℤ` is `(-1) ^ a`. -/
private theorem up_ε₂_eq (a b : ℤ) :
    (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (a, b) = a.negOnePow := rfl

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- The differential of `Tot(K ⊗ L)` on the summand `K^p ⊗ L^q`. -/
@[reassoc]
theorem ι_curriedTensor_d (K L : CochainComplex C ℤ) {p p' q q' n n' : ℤ} (h : p + q = n)
    (hp : p + 1 = p') (hq : q + 1 = q') (hn : n + 1 = n') :
    HomologicalComplex.ιMapBifunctor K L (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        (HomologicalComplex.mapBifunctor K L (curriedTensor C) (ComplexShape.up ℤ)).d n n' =
      ((curriedTensor C).map (K.d p p')).app (L.X q) ≫
          HomologicalComplex.ιMapBifunctor K L (curriedTensor C) (ComplexShape.up ℤ) p' q n'
            (by rw [ComplexShape.π_up]; lia) +
        p.negOnePow • ((curriedTensor C).obj (K.X p)).map (L.d q q') ≫
          HomologicalComplex.ιMapBifunctor K L (curriedTensor C) (ComplexShape.up ℤ) p q' n'
            (by rw [ComplexShape.π_up]; lia) := by
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K L (curriedTensor C) (ComplexShape.up ℤ) hp q n'
      (by rw [ComplexShape.π_up]; lia),
    HomologicalComplex.mapBifunctor.d₂_eq K L (curriedTensor C) (ComplexShape.up ℤ) p hq n'
      (by rw [ComplexShape.π_up]; lia), up_ε₁_eq, up_ε₂_eq, one_smul]

/-- The cochain `Tot(G ⊗ K) ⟶ Tot(G ⊗ L)` of degree `m` that a cochain `z : K ⟶ L` of degree `m`
induces.  Its sign on `G^p ⊗ K^q` is `(-1)^(pm)`. -/
noncomputable def tleftCochainMap (G : CochainComplex C ℤ) {K L : CochainComplex C ℤ} {m : ℤ}
    (z : HomComplex.Cochain K L m) :
    HomComplex.Cochain ((tleftCochain G).obj K) ((tleftCochain G).obj L) m :=
  HomComplex.Cochain.mk fun n n' _ ↦ HomologicalComplex.mapBifunctorDesc
    fun p q (_ : p + q = n) ↦ (p * m).negOnePow •
      ((curriedTensor C).obj (G.X p)).map (z.v q (q + m) rfl) ≫
        HomologicalComplex.ιMapBifunctor G L (curriedTensor C) (ComplexShape.up ℤ) p (q + m) n'
          (by rw [ComplexShape.π_up]; lia)

/-- The cochain `Tot(K ⊗ G) ⟶ Tot(L ⊗ G)` of degree `m` that a cochain `z : K ⟶ L` of degree `m`
induces. -/
noncomputable def trightCochainMap (G : CochainComplex C ℤ) {K L : CochainComplex C ℤ} {m : ℤ}
    (z : HomComplex.Cochain K L m) :
    HomComplex.Cochain ((trightCochain G).obj K) ((trightCochain G).obj L) m :=
  HomComplex.Cochain.mk fun n n' _ ↦ HomologicalComplex.mapBifunctorDesc
    fun p q (_ : p + q = n) ↦
      ((curriedTensor C).map (z.v p (p + m) rfl)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor L G (curriedTensor C) (ComplexShape.up ℤ) (p + m) q n'
          (by rw [ComplexShape.π_up]; lia)

section

variable (G : CochainComplex C ℤ) {K L M : CochainComplex C ℤ}

omit [HasZeroObject C] [HasBinaryBiproducts C]

/-- The value of `tleftCochainMap` on a summand. -/
theorem ι_tleftCochainMap_v {m : ℤ} (z : HomComplex.Cochain K L m) {p q q' n n' : ℤ}
    (h : p + q = n) (hn : n + m = n') (hq : q + m = q') :
    HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        (tleftCochainMap G z).v n n' hn =
      (p * m).negOnePow • ((curriedTensor C).obj (G.X p)).map (z.v q q' hq) ≫
        HomologicalComplex.ιMapBifunctor G L (curriedTensor C) (ComplexShape.up ℤ) p q' n'
          (by rw [ComplexShape.π_up]; lia) := by
  subst hq
  exact (_ ≫= HomComplex.Cochain.mk_v _ n n' hn).trans <| HomologicalComplex.ι_mapBifunctorDesc
    (F := curriedTensor C) (c := ComplexShape.up ℤ) (K₁ := G) (K₂ := K) _ p q h

/-- `ι_tleftCochainMap_v`, followed by a morphism. -/
theorem ι_tleftCochainMap_v_assoc {m : ℤ} (z : HomComplex.Cochain K L m) {p q q' n n' : ℤ}
    (h : p + q = n) (hn : n + m = n') (hq : q + m = q')
    {Z : C} (g : ((tleftCochain G).obj L).X n' ⟶ Z) :
    HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        (tleftCochainMap G z).v n n' hn ≫ g =
      ((p * m).negOnePow • ((curriedTensor C).obj (G.X p)).map (z.v q q' hq) ≫
        HomologicalComplex.ιMapBifunctor G L (curriedTensor C) (ComplexShape.up ℤ) p q' n'
          (by rw [ComplexShape.π_up]; lia)) ≫ g :=
  (Category.assoc _ _ _).symm.trans (ι_tleftCochainMap_v G z h hn hq =≫ g)

/-- The value of `trightCochainMap` on a summand. -/
theorem ι_trightCochainMap_v {m : ℤ} (z : HomComplex.Cochain K L m) {p p' q n n' : ℤ}
    (h : p + q = n) (hn : n + m = n') (hp : p + m = p') :
    HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        (trightCochainMap G z).v n n' hn =
      ((curriedTensor C).map (z.v p p' hp)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor L G (curriedTensor C) (ComplexShape.up ℤ) p' q n'
          (by rw [ComplexShape.π_up]; lia) := by
  subst hp
  exact (_ ≫= HomComplex.Cochain.mk_v _ n n' hn).trans <| HomologicalComplex.ι_mapBifunctorDesc
    (F := curriedTensor C) (c := ComplexShape.up ℤ) (K₁ := K) (K₂ := G) _ p q h

/-- `ι_trightCochainMap_v`, followed by a morphism. -/
theorem ι_trightCochainMap_v_assoc {m : ℤ} (z : HomComplex.Cochain K L m) {p p' q n n' : ℤ}
    (h : p + q = n) (hn : n + m = n') (hp : p + m = p')
    {Z : C} (g : ((trightCochain G).obj L).X n' ⟶ Z) :
    HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        (trightCochainMap G z).v n n' hn ≫ g =
      ((curriedTensor C).map (z.v p p' hp)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor L G (curriedTensor C) (ComplexShape.up ℤ) p' q n'
          (by rw [ComplexShape.π_up]; lia) ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((ι_trightCochainMap_v G z h hn hp =≫ g).trans (Category.assoc _ _ _))

/-- `Tot(G ⊗ φ)` on a summand. -/
theorem ι_tleftCochain_map (φ : K ⟶ L) {p q n : ℤ} (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        ((tleftCochain G).map φ).f n =
      ((curriedTensor C).obj (G.X p)).map (φ.f q) ≫
        HomologicalComplex.ιMapBifunctor G L (curriedTensor C) (ComplexShape.up ℤ) p q n h :=
  (HomologicalComplex.ι_mapBifunctorMap (𝟙 G) φ (curriedTensor C) _ p q n h).trans (by simp)

/-- `Tot(φ ⊗ G)` on a summand. -/
theorem ι_trightCochain_map (φ : K ⟶ L) {p q n : ℤ} (h : p + q = n) :
    HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        ((trightCochain G).map φ).f n =
      ((curriedTensor C).map (φ.f p)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor L G (curriedTensor C) (ComplexShape.up ℤ) p q n h :=
  (HomologicalComplex.ι_mapBifunctorMap φ (𝟙 G) (curriedTensor C) _ p q n h).trans (by simp)

/-- `ι_trightCochain_map`, followed by a morphism. -/
theorem ι_trightCochain_map_assoc (φ : K ⟶ L) {p q n : ℤ} (h : p + q = n)
    {Z : C} (g : ((trightCochain G).obj L).X n ⟶ Z) :
    HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        ((trightCochain G).map φ).f n ≫ g =
      ((curriedTensor C).map (φ.f p)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor L G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫ g :=
  (Category.assoc _ _ _).symm.trans
    ((ι_trightCochain_map G φ h =≫ g).trans (Category.assoc _ _ _))

/-- The inclusion of a summand in `Tot(G ⊗ K)`. -/
private noncomputable def ιLeft (G K : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ((curriedTensor C).obj (G.X p)).obj (K.X q) ⟶ ((tleftCochain G).obj K).X n :=
  HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q n h

private theorem ιLeft_hom_ext {A : C} {n : ℤ} {f g : ((tleftCochain G).obj K).X n ⟶ A}
    (hfg : ∀ p q h, ιLeft G K p q n h ≫ f = ιLeft G K p q n h ≫ g) : f = g :=
  HomologicalComplex.mapBifunctor.hom_ext hfg

@[reassoc]
private theorem ιLeft_v {m : ℤ} (z : HomComplex.Cochain K L m) {p q q' n n' : ℤ} (h : p + q = n)
    (hn : n + m = n') (hq : q + m = q') :
    ιLeft G K p q n h ≫ (tleftCochainMap G z).v n n' hn =
      (p * m).negOnePow • ((curriedTensor C).obj (G.X p)).map (z.v q q' hq) ≫
        ιLeft G L p q' n' (by lia) :=
  ι_tleftCochainMap_v G z h hn hq

@[reassoc]
private theorem ιLeft_d {p p' q q' n n' : ℤ} (h : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q')
    (hn : n + 1 = n') :
    ιLeft G K p q n h ≫ ((tleftCochain G).obj K).d n n' =
      ((curriedTensor C).map (G.d p p')).app (K.X q) ≫ ιLeft G K p' q n' (by lia) +
        p.negOnePow • ((curriedTensor C).obj (G.X p)).map (K.d q q') ≫
          ιLeft G K p q' n' (by lia) :=
  ι_curriedTensor_d G K h hp hq hn

/-- The inclusion of a summand in `Tot(K ⊗ G)`. -/
private noncomputable def ιRight (G K : CochainComplex C ℤ) (p q n : ℤ) (h : p + q = n) :
    ((curriedTensor C).obj (K.X p)).obj (G.X q) ⟶ ((trightCochain G).obj K).X n :=
  HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h

private theorem ιRight_hom_ext {A : C} {n : ℤ} {f g : ((trightCochain G).obj K).X n ⟶ A}
    (hfg : ∀ p q h, ιRight G K p q n h ≫ f = ιRight G K p q n h ≫ g) : f = g :=
  HomologicalComplex.mapBifunctor.hom_ext hfg

@[reassoc]
private theorem ιRight_v {m : ℤ} (z : HomComplex.Cochain K L m) {p p' q n n' : ℤ} (h : p + q = n)
    (hn : n + m = n') (hp : p + m = p') :
    ιRight G K p q n h ≫ (trightCochainMap G z).v n n' hn =
      ((curriedTensor C).map (z.v p p' hp)).app (G.X q) ≫ ιRight G L p' q n' (by lia) :=
  ι_trightCochainMap_v G z h hn hp

@[reassoc]
private theorem ιRight_d {p p' q q' n n' : ℤ} (h : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q')
    (hn : n + 1 = n') :
    ιRight G K p q n h ≫ ((trightCochain G).obj K).d n n' =
      ((curriedTensor C).map (K.d p p')).app (G.X q) ≫ ιRight G K p' q n' (by lia) +
        p.negOnePow • ((curriedTensor C).obj (K.X p)).map (G.d q q') ≫
          ιRight G K p q' n' (by lia) :=
  ι_curriedTensor_d K G h hp hq hn

/-- `tleftCochainMap` extends the functor `Tot(G ⊗ -)`. -/
theorem tleftCochainMap_ofHom (φ : K ⟶ L) :
    tleftCochainMap G (HomComplex.Cochain.ofHom φ) =
      HomComplex.Cochain.ofHom ((tleftCochain G).map φ) := by
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q (h : p + q = n)
  rw [ι_tleftCochainMap_v G _ h (add_zero n) (add_zero q), HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHom_v, mul_zero, Int.negOnePow_zero, one_smul]
  exact (ι_tleftCochain_map G φ h).symm

/-- `trightCochainMap` extends the functor `Tot(- ⊗ G)`. -/
theorem trightCochainMap_ofHom (φ : K ⟶ L) :
    trightCochainMap G (HomComplex.Cochain.ofHom φ) =
      HomComplex.Cochain.ofHom ((trightCochain G).map φ) := by
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q (h : p + q = n)
  rw [ι_trightCochainMap_v G _ h (add_zero n) (add_zero p), HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHom_v]
  exact (ι_trightCochain_map G φ h).symm

/-- `tleftCochainMap` is additive. -/
theorem tleftCochainMap_add {m : ℤ} (z w : HomComplex.Cochain K L m) :
    tleftCochainMap G (z + w) = tleftCochainMap G z + tleftCochainMap G w := by
  ext n n' hn
  refine ιLeft_hom_ext G fun p q h ↦ ?_
  rw [HomComplex.Cochain.add_v, Preadditive.comp_add]
  simp only [ιLeft_v G _ h hn rfl, HomComplex.Cochain.add_v, Functor.map_add,
    Preadditive.add_comp, smul_add]

/-- `trightCochainMap` is additive. -/
theorem trightCochainMap_add {m : ℤ} (z w : HomComplex.Cochain K L m) :
    trightCochainMap G (z + w) = trightCochainMap G z + trightCochainMap G w := by
  ext n n' hn
  refine ιRight_hom_ext G fun p q h ↦ ?_
  rw [HomComplex.Cochain.add_v, Preadditive.comp_add]
  simp only [ιRight_v G _ h hn rfl, HomComplex.Cochain.add_v, Functor.map_add,
    NatTrans.app_add, Preadditive.add_comp]

/-- `tleftCochainMap` takes zero to zero. -/
@[simp]
theorem tleftCochainMap_zero (m : ℤ) :
    tleftCochainMap G (0 : HomComplex.Cochain K L m) = 0 := by
  simpa using tleftCochainMap_add G (0 : HomComplex.Cochain K L m) 0

/-- `trightCochainMap` takes zero to zero. -/
@[simp]
theorem trightCochainMap_zero (m : ℤ) :
    trightCochainMap G (0 : HomComplex.Cochain K L m) = 0 := by
  simpa using trightCochainMap_add G (0 : HomComplex.Cochain K L m) 0

/-- `tleftCochainMap` takes composites to composites. -/
theorem tleftCochainMap_comp {m m' k : ℤ} (z : HomComplex.Cochain K L m)
    (w : HomComplex.Cochain L M m') (hk : m + m' = k) :
    tleftCochainMap G (z.comp w hk) = (tleftCochainMap G z).comp (tleftCochainMap G w) hk := by
  ext n n' hn
  refine ιLeft_hom_ext G fun p q h ↦ ?_
  rw [HomComplex.Cochain.comp_v _ _ hk n (n + m) n' rfl (by lia),
    ιLeft_v G _ h hn rfl, ιLeft_v_assoc G _ h rfl rfl,
    Linear.units_smul_comp, Category.assoc,
    ιLeft_v G w (q' := q + k) (by lia) (by lia) (by lia),
    HomComplex.Cochain.comp_v _ _ hk q (q + m) (q + k) rfl (by lia)]
  simp only [Linear.comp_units_smul, smul_smul, Functor.map_comp, Category.assoc, ← hk, mul_add,
    Int.negOnePow_add]

/-- `trightCochainMap` takes composites to composites. -/
theorem trightCochainMap_comp {m m' k : ℤ} (z : HomComplex.Cochain K L m)
    (w : HomComplex.Cochain L M m') (hk : m + m' = k) :
    trightCochainMap G (z.comp w hk) = (trightCochainMap G z).comp (trightCochainMap G w) hk := by
  ext n n' hn
  refine ιRight_hom_ext G fun p q h ↦ ?_
  rw [HomComplex.Cochain.comp_v _ _ hk n (n + m) n' rfl (by lia),
    ιRight_v G _ h hn rfl, ιRight_v_assoc G _ h rfl rfl,
    ιRight_v G w (p' := p + k) (by lia) (by lia) (by lia),
    HomComplex.Cochain.comp_v _ _ hk p (p + m) (p + k) rfl (by lia)]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

/-- The differential of `Tot(G ⊗ K)` on a summand. -/
theorem ι_tleftCochain_d {p p' q q' n n' : ℤ} (h : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q')
    (hn : n + 1 = n') :
    HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        ((tleftCochain G).obj K).d n n' =
      ((curriedTensor C).map (G.d p p')).app (K.X q) ≫
          HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p' q n'
            (by rw [ComplexShape.π_up]; lia) +
        p.negOnePow • ((curriedTensor C).obj (G.X p)).map (K.d q q') ≫
          HomologicalComplex.ιMapBifunctor G K (curriedTensor C) (ComplexShape.up ℤ) p q' n'
            (by rw [ComplexShape.π_up]; lia) :=
  ι_curriedTensor_d G K h hp hq hn

/-- The differential of `Tot(K ⊗ G)` on a summand. -/
theorem ι_trightCochain_d {p p' q q' n n' : ℤ} (h : p + q = n) (hp : p + 1 = p') (hq : q + 1 = q')
    (hn : n + 1 = n') :
    HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q n h ≫
        ((trightCochain G).obj K).d n n' =
      ((curriedTensor C).map (K.d p p')).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p' q n'
            (by rw [ComplexShape.π_up]; lia) +
        p.negOnePow • ((curriedTensor C).obj (K.X p)).map (G.d q q') ≫
          HomologicalComplex.ιMapBifunctor K G (curriedTensor C) (ComplexShape.up ℤ) p q' n'
            (by rw [ComplexShape.π_up]; lia) :=
  ι_curriedTensor_d K G h hp hq hn

/-- `tleftCochainMap` commutes with the differential of cochains. -/
theorem δ_tleftCochainMap {m m' : ℤ} (hm : m + 1 = m') (z : HomComplex.Cochain K L m) :
    HomComplex.δ m m' (tleftCochainMap G z) = tleftCochainMap G (HomComplex.δ m m' z) := by
  ext n n' hn
  refine ιLeft_hom_ext G fun p q h ↦ ?_
  rw [ιLeft_v G _ h hn rfl, HomComplex.δ_v m m' hm _ n n' hn (n + m) (n + 1)
      (by lia) rfl, HomComplex.δ_v m m' hm z q (q + m') rfl (q + m) (q + 1) (by lia) rfl,
    Preadditive.comp_add, ιLeft_v_assoc G z h rfl rfl, Linear.comp_units_smul,
    Linear.units_smul_comp, Category.assoc, ιLeft_d G (q' := q + m') (by lia) rfl (by lia)
      (by lia), ιLeft_d_assoc G h rfl rfl rfl]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
  rw [ιLeft_v G z (q' := q + m) (by lia) (by lia) rfl,
    ιLeft_v G z (q' := q + m') (by lia) (by lia) (by lia)]
  have hpm : ((p + 1) * m).negOnePow = m.negOnePow * (p * m).negOnePow := by
    rw [add_mul, one_mul, add_comm, Int.negOnePow_add]
  have hpm' : (p * m').negOnePow = p.negOnePow * (p * m).negOnePow := by
    rw [← hm, mul_add, mul_one, add_comm, Int.negOnePow_add]
  have hm' : m'.negOnePow = -m.negOnePow := by rw [← hm, Int.negOnePow_succ]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, Functor.map_add,
    Functor.map_units_smul, Functor.map_comp, Preadditive.add_comp, Linear.units_smul_comp,
    Category.assoc, smul_add, smul_smul, NatTrans.naturality_assoc, hpm, hpm', hm']
  rw [show -m.negOnePow * (m.negOnePow * (p * m).negOnePow) = -(p * m).negOnePow by
      rw [neg_mul, ← mul_assoc, Int.units_mul_self, one_mul],
    mul_comm (p * m).negOnePow p.negOnePow, mul_right_comm (p.negOnePow), Units.neg_smul]
  simp only [mul_assoc, mul_comm, mul_neg]
  abel

/-- `trightCochainMap` commutes with the differential of cochains. -/
theorem δ_trightCochainMap {m m' : ℤ} (hm : m + 1 = m') (z : HomComplex.Cochain K L m) :
    HomComplex.δ m m' (trightCochainMap G z) = trightCochainMap G (HomComplex.δ m m' z) := by
  ext n n' hn
  refine ιRight_hom_ext G fun p q h ↦ ?_
  rw [ιRight_v G _ h hn rfl, HomComplex.δ_v m m' hm _ n n' hn (n + m) (n + 1)
      (by lia) rfl, HomComplex.δ_v m m' hm z p (p + m') rfl (p + m) (p + 1) (by lia) rfl,
    Preadditive.comp_add, ιRight_v_assoc G z h rfl rfl, Linear.comp_units_smul,
    ιRight_d G (p' := p + m') (by lia) (by lia) rfl (by lia),
    ιRight_d_assoc G h rfl rfl rfl]
  simp only [Preadditive.add_comp, Linear.units_smul_comp, Category.assoc]
  rw [ιRight_v G z (p' := p + m') (by lia) (by lia) (by lia),
    ιRight_v G z (p' := p + m) (by lia) (by lia) rfl]
  have hs : m'.negOnePow * p.negOnePow = -(p + m).negOnePow := by
    rw [← hm, Int.negOnePow_succ, Int.negOnePow_add, neg_mul, mul_comm]
  simp only [Preadditive.comp_add, Linear.comp_units_smul, Functor.map_add, NatTrans.app_add,
    Functor.map_units_smul, NatTrans.app_units_zsmul, Functor.map_comp, NatTrans.comp_app,
    Preadditive.add_comp, Linear.units_smul_comp, Category.assoc, smul_add, smul_smul,
    NatTrans.naturality_assoc, hs, Units.neg_smul]
  abel

end

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- The left tensor–total functor descends to the homotopy category. See also
[SGA, 4½ Etat_0 1.3.3]. -/
theorem tleftCochain_preservesHomotopyRel (G : CochainComplex C ℤ) :
    PreservesHomotopyRel (tleftCochain G) := by
  rintro X Y f g ⟨H⟩
  obtain ⟨z, hz⟩ := HomComplex.Cochain.equivHomotopy f g H
  refine ⟨(HomComplex.Cochain.equivHomotopy _ _).symm ⟨tleftCochainMap G z, ?_⟩⟩
  rw [← tleftCochainMap_ofHom, hz, tleftCochainMap_add, tleftCochainMap_ofHom,
    δ_tleftCochainMap G (neg_add_cancel 1)]

omit [HasZeroObject C] [HasBinaryBiproducts C] in
/-- The right tensor–total functor descends to the homotopy category. -/
theorem trightCochain_preservesHomotopyRel (G : CochainComplex C ℤ) :
    PreservesHomotopyRel (trightCochain G) := by
  rintro X Y f g ⟨H⟩
  obtain ⟨z, hz⟩ := HomComplex.Cochain.equivHomotopy f g H
  refine ⟨(HomComplex.Cochain.equivHomotopy _ _).symm ⟨trightCochainMap G z, ?_⟩⟩
  rw [← trightCochainMap_ofHom, hz, trightCochainMap_add, trightCochainMap_ofHom,
    δ_trightCochainMap G (neg_add_cancel 1)]

/-- The functor on the homotopy category that a functor on cochain complexes preserving homotopies
induces. -/
noncomputable def descendF (F : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (hF : PreservesHomotopyRel F) :
    HomotopyCategory C (ComplexShape.up ℤ) ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift (homotopic C (ComplexShape.up ℤ))
    (F ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ))
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound _ (hF h))

omit [HasZeroObject C] [HasBinaryBiproducts C] [MonoidalCategory C] [(curriedTensor C).Additive]
  [∀ X₁ : C, ((curriedTensor C).obj X₁).Additive]
  [∀ (K₁ K₂ : CochainComplex C ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (curriedTensor C) (ComplexShape.up ℤ)] in
/-- The functor `descendF F hF` commutes with the quotient functor to the homotopy category. -/
theorem descendF_comp_quotient (F : CochainComplex C ℤ ⥤ CochainComplex C ℤ)
    (hF : PreservesHomotopyRel F) :
    HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙ descendF F hF
      = F ⋙ HomotopyCategory.quotient C (ComplexShape.up ℤ) :=
  CategoryTheory.Quotient.lift_spec _ _ _

/-- The functor `F ↦ Tot(G ⊗ F)` on the homotopy category. -/
noncomputable def tleft (G : CochainComplex C ℤ) :
    HomotopyCategory C (ComplexShape.up ℤ) ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  descendF (tleftCochain G) (tleftCochain_preservesHomotopyRel G)

/-- The functor `F ↦ Tot(F ⊗ G)` on the homotopy category. See also [SGA, 4 XVII 7.3.3]. -/
noncomputable def tright (G : CochainComplex C ℤ) :
    HomotopyCategory C (ComplexShape.up ℤ) ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  descendF (trightCochain G) (trightCochain_preservesHomotopyRel G)

/-- The functor `tleft G` commutes with the shift. -/
@[reducible] noncomputable def tleftCommShift (G : CochainComplex C ℤ) :
    (tleft G).CommShift ℤ := by
  unfold tleft descendF
  have : (tleftCochain G).CommShift ℤ := by unfold tleftCochain; infer_instance
  exact Quotient.liftCommShift _ _ _ _

/-- The functor `tright G` commutes with the shift. -/
@[reducible] noncomputable def trightCommShift (G : CochainComplex C ℤ) :
    (tright G).CommShift ℤ := by
  unfold tright descendF
  have : (trightCochain G).CommShift ℤ := by unfold trightCochain; infer_instance
  exact Quotient.liftCommShift _ _ _ _

end CochainComplex
