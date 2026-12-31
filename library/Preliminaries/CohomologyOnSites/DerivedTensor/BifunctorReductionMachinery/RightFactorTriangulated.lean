/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/
RightFactorTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules; mapping cones by `MappingConeOfCochainMap`; docstrings.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.MappingConeOfCochainMap
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.TotalComplexDescent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The right-factor functor is triangulated

For an additive bifunctor `F` and a complex `G`, the functor of homotopy categories given by
`Tot(F(-, G))`, the map `ΨcochR` that `Tot(F(-, G))` induces on cochains, and the proof that the
functor is triangulated.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]

variable [HasBinaryBiproducts (SheafOfModules (ringSheaf R))]

namespace Reduction

attribute [local implicit_reducible] Functor.map₂HomologicalComplex

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D]

/-- The functor `K(A) ⥤ K(D)` given by `Tot(F(-, G))`. -/
@[sga "4½ Etat_0 1.3.3" "partial"]
noncomputable def bifunctorPhiR
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    HomotopyCategory A (ComplexShape.up ℤ) ⥤ HomotopyCategory D (ComplexShape.up ℤ) :=
  haveI := map₂HomologicalComplex_flip_obj_additive F G
  CategoryTheory.Quotient.lift (homotopic A (ComplexShape.up ℤ))
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G ⋙ HomotopyCategory.quotient D (ComplexShape.up ℤ))
    (by
      rintro x y f₁ f₂ ⟨hfg⟩
      dsimp
      rw [HomotopyCategory.eq_of_homotopy]
      exact HomologicalComplex.mapBifunctorMapHomotopy₁ hfg (𝟙 G) F (ComplexShape.up ℤ))

/-- `bifunctorPhiR F G` after the quotient functor is the quotient functor after `Tot(F(-, G))`. -/
noncomputable def bifunctorPhiRFactors
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ bifunctorPhiR F G ≅
      (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G ⋙ HomotopyCategory.quotient D (ComplexShape.up ℤ) :=
  haveI := map₂HomologicalComplex_flip_obj_additive F G
  Quotient.lift.isLift _ _ _

/-- `bifunctorPhiR F G` is additive. -/
instance bifunctorPhiR_additive
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    (bifunctorPhiR F G).Additive := by
  have := map₂HomologicalComplex_flip_obj_additive F G
  have : (HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ bifunctorPhiR F G).Additive :=
    Functor.additive_of_iso (bifunctorPhiRFactors F G).symm
  exact Functor.additive_of_full_essSurj_comp
    (HomotopyCategory.quotient A (ComplexShape.up ℤ)) _

/-- `bifunctorPhiR F G` commutes with the shift, as `Tot(F(-, G))` does ([Stacks, Tag 0FLG]). -/
@[reducible]
noncomputable def bifunctorXiR
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    (bifunctorPhiR F G).CommShift ℤ :=
  haveI := map₂HomologicalComplex_flip_obj_additive F G
  Quotient.liftCommShift _ _ _ _

/-- The cochain `Tot(F(X, G)) → Tot(F(Y, G))` given by a cochain `z : X → Y`: on the summand of
degrees `p` and `q` it is `F(z, G^q)`. -/
noncomputable def ΨcochR
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {X Y : CochainComplex A ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) :
    CochainComplex.HomComplex.Cochain
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).obj X)
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).obj Y) n :=
  CochainComplex.HomComplex.Cochain.mk fun a a' h =>
    X.mapBifunctorDesc (K₂ := G) (c := ComplexShape.up ℤ) fun p q hpq =>
      (F.map (z.v p (p + n) (by lia))).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + n) q a'
          (by have : p + q = a := hpq; change (p + n) + q = a'; lia)

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The value of `ΨcochR z` on the summand of degrees `p` and `q`. -/
lemma ΨcochR_v
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {X Y : CochainComplex A ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a a' : ℤ) (h : a + n = a')
    (p q : ℤ) (hpq : p + q = a) :
    HomologicalComplex.ιMapBifunctor X G F (ComplexShape.up ℤ) p q a hpq ≫ (ΨcochR F G z).v a a' h =
        (F.map (z.v p (p + n) (by lia))).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + n) q a'
            (by change (p + n) + q = a'; lia) := by
  simp only [ΨcochR, CochainComplex.HomComplex.Cochain.mk_v]
  rw [X.ι_mapBifunctorDesc]

/-- Two ways of writing the target index of a morphism followed by `ιMapBifunctor` agree. -/
private theorem map_app_comp_ιMapBifunctor_congr
    {A B D : Type*} [Category A] [Category B] [Category D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) (Y : CochainComplex A ℤ) {X' : A} {c : ℤ}
    (f : ∀ r, c = r → (X' ⟶ Y.X r)) (q a' r r' : ℤ) (hr : c = r) (hr' : c = r')
    (hι : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (r, q) = a')
    (hι' : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (r', q) = a') :
    (F.map (f r hr)).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) r q a' hι =
      (F.map (f r' hr')).app (G.X q) ≫
        HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) r' q a' hι' := by
  subst hr hr'
  rfl

/-- Cochains of `Tot(F(-, G))` are equal if they agree after each `ιMapBifunctor`. -/
private theorem cochain_ext_of_ιMapBifunctor_comp
    {A B D : Type*} [Category A] [Category B] [Category D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) {X Y : CochainComplex A ℤ} {n : ℤ}
    {z z' : CochainComplex.HomComplex.Cochain
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).obj X)
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).obj Y) n}
    (h : ∀ (a a' : ℤ) (h : a + n = a') (p q : ℤ) (hpq : p + q = a),
      HomologicalComplex.ιMapBifunctor X G F (ComplexShape.up ℤ) p q a hpq ≫ z.v a a' h =
        HomologicalComplex.ιMapBifunctor X G F (ComplexShape.up ℤ) p q a hpq ≫ z'.v a a' h) :
    z = z' := by
  refine CochainComplex.HomComplex.Cochain.ext _ _ fun a a' ha => ?_
  exact HomologicalComplex.mapBifunctor.hom_ext fun p q hpq => h a a' ha p q hpq

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `ΨcochR` takes the cochain of a morphism `f` to that of its image. -/
lemma ΨcochR_ofHom
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
    ΨcochR F G (CochainComplex.HomComplex.Cochain.ofHom f) =
      CochainComplex.HomComplex.Cochain.ofHom
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).flip.obj G).map f) := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq2 => ?_
  obtain rfl : a = a' := by lia
  rw [ΨcochR_v F G _ a a h p q hpq2,
    map_app_comp_ιMapBifunctor_congr F G Y
      (fun r hr => (CochainComplex.HomComplex.Cochain.ofHom f).v p r hr) q a (p + 0) p
      (by lia) (by lia) _ (by simpa using hpq2),
    CochainComplex.HomComplex.Cochain.ofHom_v, Functor.flip_obj_map,
    Functor.map₂HomologicalComplex_map_app, CochainComplex.HomComplex.Cochain.ofHom_v,
    HomologicalComplex.ι_mapBifunctorMap]
  simp

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `ΨcochR` commutes with composition. -/
lemma ΨcochR_comp
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {X Y Z : CochainComplex A ℤ} {n₁ n₂ n₁₂ : ℤ}
    (z₁ : CochainComplex.HomComplex.Cochain X Y n₁)
    (z₂ : CochainComplex.HomComplex.Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    ΨcochR F G (z₁.comp z₂ h) = (ΨcochR F G z₁).comp (ΨcochR F G z₂) h := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h' p q hpq2 => ?_
  rw [ΨcochR_v F G (z₁.comp z₂ h) a a' h' p q hpq2,
    CochainComplex.HomComplex.Cochain.comp_v z₁ z₂ h p (p + n₁) (p + n₁₂)
      rfl (by lia),
    Functor.map_comp, NatTrans.comp_app]
  rw [CochainComplex.HomComplex.Cochain.comp_v (ΨcochR F G z₁) (ΨcochR F G z₂) h
      a (a + n₁) a' rfl (by lia),
    ← Category.assoc,
    ΨcochR_v F G z₁ a (a + n₁) rfl p q hpq2,
    Category.assoc ((F.map (z₁.v p (p + n₁) (by lia))).app (G.X q))
      (HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + n₁) q (a + n₁)
        (by simp; lia))
      ((ΨcochR F G z₂).v (a + n₁) a' (by lia)),
    ΨcochR_v F G z₂ (a + n₁) a' (by lia) (p + n₁) q (by lia)]
  rw [map_app_comp_ιMapBifunctor_congr F G Z (fun r hr => z₂.v (p + n₁) r hr) q a'
      (p + n₁ + n₂) (p + n₁₂) rfl (by lia) (by simp; lia) (by simp; lia),
    ← Category.assoc]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `ΨcochR` is additive. -/
lemma ΨcochR_add
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) {X Y : CochainComplex A ℤ} {n : ℤ}
    (z₁ z₂ : CochainComplex.HomComplex.Cochain X Y n) :
    ΨcochR F G (z₁ + z₂) = ΨcochR F G z₁ + ΨcochR F G z₂ := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq ↦ ?_
  rw [CochainComplex.HomComplex.Cochain.add_v, Preadditive.comp_add, ΨcochR_v F G _ a a' h p q hpq,
    ΨcochR_v F G _ a a' h p q hpq, ΨcochR_v F G _ a a' h p q hpq,
    CochainComplex.HomComplex.Cochain.add_v, Functor.map_add, NatTrans.app_add,
    Preadditive.add_comp]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The value of `ΨcochR z` followed by the differential, on the summand of degrees `p` and `q`. -/
private lemma ι_ΨcochR_v_comp_d
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) {X Y : CochainComplex A ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a b a' p q : ℤ) (h : a + n = b)
    (h' : b + 1 = a') (hpq : p + q = a) :
    HomologicalComplex.ιMapBifunctor X G F (ComplexShape.up ℤ) p q a hpq ≫
        (ΨcochR F G z).v a b h ≫
          (HomologicalComplex.mapBifunctor Y G F (ComplexShape.up ℤ)).d b a' =
      (F.map (z.v p (p + n) rfl ≫ Y.d (p + n) (p + (n + 1)))).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + (n + 1)) q a'
            (by simp; lia) +
        (p + n).negOnePow • ((F.obj (X.X p)).map (G.d q (q + 1)) ≫
          (F.map (z.v p (p + n) rfl)).app (G.X (q + 1)) ≫
            HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + n) (q + 1) a'
              (by simp; lia)) := by
  rw [← Category.assoc, ΨcochR_v F G z a b h p q hpq, Category.assoc,
    ιMapBifunctor_comp_d F Y G (p + n) q (p + (n + 1)) (q + 1) b a' (by lia) (by ring) rfl
      (by lia) (by lia),
    Preadditive.comp_add, Linear.comp_units_smul, NatTrans.naturality_assoc, Functor.map_comp,
    NatTrans.comp_app, Category.assoc]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The differential followed by the value of `ΨcochR z`, on the summand of degrees `p` and `q`. -/
private lemma ι_comp_d_ΨcochR_v
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) {X Y : CochainComplex A ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a a' p q : ℤ) (h : a + 1 + n = a')
    (hpq : p + q = a) :
    HomologicalComplex.ιMapBifunctor X G F (ComplexShape.up ℤ) p q a hpq ≫
        (HomologicalComplex.mapBifunctor X G F (ComplexShape.up ℤ)).d a (a + 1) ≫
          (ΨcochR F G z).v (a + 1) a' h =
      (F.map (X.d p (p + 1) ≫ z.v (p + 1) (p + (n + 1)) (by ring))).app (G.X q) ≫
          HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + (n + 1)) q a'
            (by simp; lia) +
        p.negOnePow • ((F.obj (X.X p)).map (G.d q (q + 1)) ≫
          (F.map (z.v p (p + n) rfl)).app (G.X (q + 1)) ≫
            HomologicalComplex.ιMapBifunctor Y G F (ComplexShape.up ℤ) (p + n) (q + 1) a'
              (by simp; lia)) := by
  rw [← Category.assoc, ιMapBifunctor_comp_d F X G p q (p + 1) (q + 1) a (a + 1) hpq rfl rfl
      (by lia) (by lia),
    Preadditive.add_comp, Category.assoc, ΨcochR_v F G z (a + 1) a' h (p + 1) q (by lia),
    Linear.units_smul_comp, Category.assoc, ΨcochR_v F G z (a + 1) a' h p (q + 1) (by lia),
    map_app_comp_ιMapBifunctor_congr F G Y (fun r hr ↦ z.v (p + 1) r hr) q a'
      (p + 1 + n) (p + (n + 1)) rfl (by ring) (by simp; lia) (by simp; lia),
    Functor.map_comp, NatTrans.comp_app, Category.assoc]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `ΨcochR` commutes with the differential of cochains. -/
lemma ΨcochR_δ
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {X Y : CochainComplex A ℤ} (n m : ℤ)
    (z : CochainComplex.HomComplex.Cochain X Y n) :
    CochainComplex.HomComplex.δ n m (ΨcochR F G z) =
      ΨcochR F G (CochainComplex.HomComplex.δ n m z) := by
  by_cases hnm : n + 1 = m
  · subst hnm
    refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq ↦ ?_
    have hsign : (n + 1).negOnePow * p.negOnePow = -(p + n).negOnePow := by
      rw [← Int.negOnePow_add, show (n + 1) + p = (p + n) + 1 by ring, Int.negOnePow_succ]
    rw [CochainComplex.HomComplex.δ_v n (n + 1) rfl _ a a' h (a' - 1) (a + 1) (by ring) (by ring),
      Preadditive.comp_add, Linear.comp_units_smul]
    refine (congrArg₂ (fun (u v : (F.obj (X.X p)).obj (G.X q) ⟶
        (HomologicalComplex.mapBifunctor Y G F (ComplexShape.up ℤ)).X a') ↦
          u + (n + 1).negOnePow • v)
      (ι_ΨcochR_v_comp_d F G z a (a' - 1) a' p q (by lia) (by lia) hpq)
      (ι_comp_d_ΨcochR_v F G z a a' p q (by lia) hpq)).trans ?_
    rw [ΨcochR_v F G _ a a' h p q hpq,
      CochainComplex.HomComplex.δ_v n (n + 1) rfl z p (p + (n + 1)) rfl
        (p + n) (p + 1) (by ring) rfl,
      Functor.map_add, NatTrans.app_add, Functor.map_units_smul, NatTrans.app_units_zsmul,
      Preadditive.add_comp, Linear.units_smul_comp, smul_add, smul_smul, hsign, Units.neg_smul]
    abel
  · rw [CochainComplex.HomComplex.δ_shape n m hnm, CochainComplex.HomComplex.δ_shape n m hnm]
    exact (map_zero (AddMonoidHom.mk' (ΨcochR F G) (ΨcochR_add F G))).symm

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `ΨcochR` agrees with the shift on cocycles of degree one. -/
lemma ΨcochR_v_comp_shiftFunctorObjXIso_inv
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) {X Y : CochainComplex A ℤ}
    (z : CochainComplex.HomComplex.Cocycle X Y 1) (a a' : ℤ) (h : a + 1 = a') :
    letI Ψ := (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).flip.obj G
    (Ψ.map (CochainComplex.HomComplex.Cocycle.homOf (z.rightShift 1 0 (zero_add 1)))).f a ≫
        ((Ψ.commShiftIso (1 : ℤ)).hom.app Y).f a =
      (ΨcochR F G z.1).v a a' h ≫
        (CochainComplex.shiftFunctorObjXIso (Ψ.obj Y) 1 a a' h.symm).inv := by
  refine HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ ?_
  have hpq' : p + q = a := hpq
  rw [← Category.assoc, ← Category.assoc, ΨcochR_v F G _ a a' h p q hpq', Functor.flip_obj_map,
    Functor.map₂HomologicalComplex_map_app, HomologicalComplex.ι_mapBifunctorMap,
    Functor.commShiftIso_map₂CochainComplex_flip_hom_app]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc]
  rw [CochainComplex.ι_mapBifunctorShift₁Iso_hom_f G (F := F) (K₁ := Y) 1 p q a hpq' (p + 1) a'
      rfl h.symm,
    CochainComplex.HomComplex.Cocycle.homOf_f, CochainComplex.HomComplex.Cocycle.rightShift_coe,
    CochainComplex.HomComplex.Cochain.rightShift_v _ 1 0 (zero_add 1) p p (add_zero p) (p + 1) rfl,
    ← NatTrans.comp_app_assoc, ← Functor.map_comp, Category.assoc, Iso.inv_hom_id]
  exact congrArg (fun f ↦ (F.map f).app (G.X q) ≫ _) (Category.comp_id _)

/-- The isomorphism of the image under `Tot(F(-, G))` of the mapping cone of `φ` with the mapping
cone of the image of `φ`. -/
noncomputable def bifunctorMappingConeIsoR
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).obj (CochainComplex.mappingCone φ) ≅
      CochainComplex.mappingCone
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).flip.obj G).map φ) :=
  CochainComplex.mappingCone.isoOfCochainMap _ (.mk' (ΨcochR F G) (ΨcochR_add F G))
    (ΨcochR_ofHom F G) (ΨcochR_comp F G) (ΨcochR_δ F G) φ

/-- The isomorphism of the image under `Tot(F(-, G))` of the triangle of the mapping cone of `φ`
with the triangle of the mapping cone of the image of `φ`. -/
noncomputable def bifunctorMapTriangleIsoR
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    letI := map₂HomologicalComplex_flip_obj_additive F G
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G).mapTriangle.obj (CochainComplex.mappingCone.triangle φ) ≅
      CochainComplex.mappingCone.triangle
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).flip.obj G).map φ) :=
  letI := map₂HomologicalComplex_flip_obj_additive F G
  CochainComplex.mappingCone.triangleIsoOfCochainMap _ (.mk' (ΨcochR F G) (ΨcochR_add F G))
    (ΨcochR_ofHom F G) (ΨcochR_comp F G) (ΨcochR_δ F G) φ
    (ΨcochR_v_comp_shiftFunctorObjXIso_inv F G)

/-- The isomorphism of the image under `bifunctorPhiR F G` of the triangle of the mapping cone of
`φ` with the triangle of the mapping cone of the image of `φ`, in the homotopy category. -/
noncomputable def bifunctorPhiRMapTrianglehIso
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ))
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    letI := bifunctorXiR F G;
    (bifunctorPhiR F G).mapTriangle.obj (CochainComplex.mappingCone.triangleh φ) ≅
      CochainComplex.mappingCone.triangleh
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ)
          (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj G).map φ) := by
  letI := bifunctorXiR F G
  letI := map₂HomologicalComplex_flip_obj_additive F G
  letI Ψ := (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).flip.obj G
  haveI : NatTrans.CommShift (bifunctorPhiRFactors F G).hom ℤ :=
    Quotient.liftCommShift_compatibility _ _ _ _
  exact
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).mapTriangleCompIso
          (bifunctorPhiR F G)).symm.app
        (CochainComplex.mappingCone.triangle φ) ≪≫
      (Functor.mapTriangleIso (bifunctorPhiRFactors F G)).app
          (CochainComplex.mappingCone.triangle φ) ≪≫
        (Ψ.mapTriangleCompIso (HomotopyCategory.quotient D (ComplexShape.up ℤ))).app
            (CochainComplex.mappingCone.triangle φ) ≪≫
          (HomotopyCategory.quotient D (ComplexShape.up ℤ)).mapTriangle.mapIso
            (bifunctorMapTriangleIsoR F G φ)

omit [HasZeroObject B] [HasBinaryBiproducts B] in
/-- The functor `K(A) ⥤ K(D)` given by `Tot(F(-, G))` is triangulated [Stacks, Tag 0G6E]. -/
theorem bifunctorPhiR_isTriangulated
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    letI := bifunctorXiR F G; (bifunctorPhiR F G).IsTriangulated := by
  let := bifunctorXiR F G
  apply Functor.IsTriangulated.mk
  rintro T ⟨K, L, φ, ⟨e⟩⟩
  exact ⟨_, _, _, ⟨(bifunctorPhiR F G).mapTriangle.mapIso e ≪≫
    bifunctorPhiRMapTrianglehIso F G φ⟩⟩

end Reduction

end DCAG.SheafOfModules.Tensor

end
