/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/MayerVietorisTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.CommSq

/-!
# The distinguished triangle of a square of functors

Let $F_1, F_2, F_3$ be additive endofunctors of an abelian category $\mathcal A$ and
$F_1 \to F_2 \to \mathrm{id}$, $F_1 \to F_3 \to \mathrm{id}$ two factorizations of one morphism.  If
$0 \to F_1(X) \to F_2(X) \oplus F_3(X) \to X \to 0$ is exact for every $X$, then the functors
$D_1, D_2, D_3$ of $D(\mathcal A)$ which they induce have functorial distinguished triangles
$D_1(E) \to D_2(E) \oplus D_3(E) \to E \to D_1(E)[1]$.

## Main results

* `CategoryTheory.CommSq.shortComplexMapIso`: an additive functor maps the short complex of a
  commutative square to that of the image.
* `DerivedCategory.exists_natTrans_mem_distTriang_of_commSq`: the functorial triangles. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.CommSq

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasBinaryBiproducts C] [HasBinaryBiproducts D] {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

omit [HasBinaryBiproducts D] in
/-- For an additive functor $F$ and morphisms $a \colon Z \to X$, $b \colon Z \to Y$, the
isomorphism $F(X \oplus Y) \cong F(X) \oplus F(Y)$ identifies $F(a, -b)$ with $(F(a), -F(b))$. -/
theorem map_lift_neg_mapBiprod (F : C ⥤ D) [F.Additive] {X Y Z : C} [PreservesBinaryBiproduct X Y F]
    (a : Z ⟶ X) (b : Z ⟶ Y) :
    F.map (biprod.lift a (-b)) ≫ (F.mapBiprod X Y).hom = biprod.lift (F.map a) (-F.map b) := by
  rw [biprod.map_lift_mapBiprod, F.map_neg]

/-- An additive functor maps the short complex $X_1 \to X_2 \oplus X_3 \to X_4$ of a commutative
square to the short complex of the image of the square. -/
noncomputable def shortComplexMapIso (sq : CommSq t l r b) (F : C ⥤ D) [F.Additive] :
    sq.shortComplex.map F ≅ (sq.map F).shortComplex :=
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  ShortComplex.isoMk (Iso.refl _) (F.mapBiprod X₂ X₃) (Iso.refl _)
    ((Category.id_comp _).trans (map_lift_neg_mapBiprod F t l).symm)
    ((biprod.mapBiprod_hom_desc F _ _ r b).trans (Category.comp_id _).symm)

/-- If the horizontal morphisms of a commutative square are isomorphisms, then
$0 \to X_1 \to X_2 \oplus X_3 \to X_4 \to 0$ is exact. -/
theorem shortExact_shortComplex_of_isIso {C : Type*} [Category* C] [Abelian C]
    {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : CommSq t l r b) [IsIso t] [IsIso b] : sq.shortComplex.ShortExact where
  exact := (IsPushout.of_horiz_isIso sq).exact_shortComplex
  mono_f := by
    have : Mono (biprod.lift t (-l) ≫ biprod.fst) := by
      rw [biprod.lift_fst]
      infer_instance
    exact mono_of_mono (biprod.lift t (-l)) biprod.fst
  epi_g := (IsPushout.of_horiz_isIso sq).epi_shortComplex_g

/-- If the vertical morphisms of a commutative square are isomorphisms, then
$0 \to X_1 \to X_2 \oplus X_3 \to X_4 \to 0$ is exact. -/
theorem shortExact_shortComplex_of_isIso' {C : Type*} [Category* C] [Abelian C]
    {X₁ X₂ X₃ X₄ : C} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : CommSq t l r b) [IsIso l] [IsIso r] : sq.shortComplex.ShortExact where
  exact := (IsPushout.of_vert_isIso sq).exact_shortComplex
  mono_f := by
    have : Mono (biprod.lift t (-l) ≫ biprod.snd) := by
      rw [biprod.lift_snd]
      infer_instance
    exact mono_of_mono (biprod.lift t (-l)) biprod.snd
  epi_g := (IsPushout.of_vert_isIso sq).epi_shortComplex_g

end CategoryTheory.CommSq

namespace DerivedCategory

section Biproducts

variable {C : Type*} [Category* C] [Preadditive C] [HasBinaryBiproducts C] {X X' Y Y' Z Z' : C}

private theorem lift_comp_map {a : Z ⟶ X} {b : Z ⟶ Y} {p : X ⟶ X'} {q : Y ⟶ Y'} {r : Z ⟶ Z'}
    {x : Z' ⟶ X'} {y : Z' ⟶ Y'} (hx : r ≫ x = a ≫ p) (hy : r ≫ y = b ≫ q) :
    biprod.lift a (-b) ≫ biprod.map p q = r ≫ biprod.lift x (-y) := by
  apply biprod.hom_ext <;> simp [hx, hy]

private theorem map_comp_desc {p : X ⟶ X'} {q : Y ⟶ Y'} {x : X' ⟶ Z} {y : Y' ⟶ Z} {a : X ⟶ Z}
    {b : Y ⟶ Z} (hx : p ≫ x = a) (hy : q ≫ y = b) :
    biprod.desc a b = biprod.map p q ≫ biprod.desc x y := by
  apply biprod.hom_ext' <;> simp [hx, hy]

end Biproducts

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
  {F₁ F₂ F₃ : A ⥤ A} [F₁.Additive] [F₂.Additive] [F₃.Additive]

/-- The morphism $F(K) \to K$ of complexes given by a morphism $F \to \mathrm{id}$. -/
@[simps]
def mapComplexToSelf {F : A ⥤ A} [F.Additive] (c : F ⟶ 𝟭 A) (K : CochainComplex A ℤ) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ K where
  f n := c.app (K.X n)
  comm' _ _ _ := (c.naturality _).symm

variable {i₂ : F₁ ⟶ F₂} {i₃ : F₁ ⟶ F₃} {c₂ : F₂ ⟶ 𝟭 A} {c₃ : F₃ ⟶ 𝟭 A}

omit [HasDerivedCategory A] in
private theorem commSq_complex (w : i₂ ≫ c₂ = i₃ ≫ c₃) (K : CochainComplex A ℤ) :
    CommSq ((NatTrans.mapHomologicalComplex i₂ (ComplexShape.up ℤ)).app K)
      ((NatTrans.mapHomologicalComplex i₃ (ComplexShape.up ℤ)).app K)
      (mapComplexToSelf c₂ K) (mapComplexToSelf c₃ K) :=
  ⟨by ext n; exact congr_app w (K.X n)⟩

omit [HasDerivedCategory A] in
private theorem shortExact_complex (w : i₂ ≫ c₂ = i₃ ≫ c₃)
    (h : ∀ X, (CommSq.mk (congr_app w X)).shortComplex.ShortExact) (K : CochainComplex A ℤ) :
    (commSq_complex w K).shortComplex.ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2 fun n ↦
    ShortComplex.shortExact_of_iso ((commSq_complex w K).shortComplexMapIso
      (HomologicalComplex.eval A (ComplexShape.up ℤ) n)).symm (h (K.X n))

/-- The morphism of short complexes induced by a morphism of complexes. -/
private noncomputable def complexShortComplexMap (w : i₂ ≫ c₂ = i₃ ≫ c₃)
    {K L : CochainComplex A ℤ} (f : K ⟶ L) :
    (commSq_complex w K).shortComplex ⟶ (commSq_complex w L).shortComplex where
  τ₁ := (F₁.mapHomologicalComplex (ComplexShape.up ℤ)).map f
  τ₂ := biprod.map ((F₂.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
    ((F₃.mapHomologicalComplex (ComplexShape.up ℤ)).map f)
  τ₃ := f
  comm₁₂ := by
    apply biprod.hom_ext <;>
      simp [CommSq.shortComplex, (NatTrans.mapHomologicalComplex _ _).naturality]
  comm₂₃ := by
    apply biprod.hom_ext' <;> ext n <;> simp [CommSq.shortComplex]

variable {D₁ D₂ D₃ : DerivedCategory A ⥤ DerivedCategory A}
  (γ₁ : F₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ≅ Q ⋙ D₁)
  (γ₂ : F₂.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ≅ Q ⋙ D₂)
  (γ₃ : F₃.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ≅ Q ⋙ D₃)
  {I₂ : D₁ ⟶ D₂} {I₃ : D₁ ⟶ D₃} {C₂ : D₂ ⟶ 𝟭 _} {C₃ : D₃ ⟶ 𝟭 _}

/-- The connecting morphism $K \to F_1(K)[1] \cong D_1(K)[1]$, for complexes $K$. -/
private noncomputable def connectingQ (w : i₂ ≫ c₂ = i₃ ≫ c₃)
    (h : ∀ X, (CommSq.mk (congr_app w X)).shortComplex.ShortExact) :
    Q ⟶ Q ⋙ D₁ ⋙ shiftFunctor (DerivedCategory A) (1 : ℤ) where
  app K := triangleOfSESδ (shortExact_complex w h K) ≫ (γ₁.hom.app K)⟦(1 : ℤ)⟧'
  naturality K L f := by
    have h₁ := triangleOfSESδ_naturality (shortExact_complex w h K) (shortExact_complex w h L)
      (complexShortComplexMap w f)
    have h₂ := congrArg (fun φ ↦ φ⟦(1 : ℤ)⟧') (γ₁.hom.naturality f)
    simp only [Functor.map_comp] at h₂
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)

private theorem mem_distTriang_Q (w : i₂ ≫ c₂ = i₃ ≫ c₃)
    (h : ∀ X, (CommSq.mk (congr_app w X)).shortComplex.ShortExact) (K : CochainComplex A ℤ)
    (hI₂ : γ₁.hom.app K ≫ I₂.app (Q.obj K) =
      Q.map ((NatTrans.mapHomologicalComplex i₂ (ComplexShape.up ℤ)).app K) ≫ γ₂.hom.app K)
    (hI₃ : γ₁.hom.app K ≫ I₃.app (Q.obj K) =
      Q.map ((NatTrans.mapHomologicalComplex i₃ (ComplexShape.up ℤ)).app K) ≫ γ₃.hom.app K)
    (hC₂ : γ₂.hom.app K ≫ C₂.app (Q.obj K) = Q.map (mapComplexToSelf c₂ K))
    (hC₃ : γ₃.hom.app K ≫ C₃.app (Q.obj K) = Q.map (mapComplexToSelf c₃ K)) :
    Triangle.mk (biprod.lift (I₂.app (Q.obj K)) (-I₃.app (Q.obj K)))
      (biprod.desc (C₂.app (Q.obj K)) (C₃.app (Q.obj K))) ((connectingQ γ₁ w h).app K) ∈
        distTriang (DerivedCategory A) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts (Q (C := A))
  refine isomorphic_distinguished _ (triangleOfSES_distinguished (shortExact_complex w h K)) _
    (Triangle.isoMk (triangleOfSES (shortExact_complex w h K)) (Triangle.mk _ _ _) (γ₁.app K)
      (Q.mapBiprod _ _ ≪≫ biprod.mapIso (γ₂.app K) (γ₃.app K)) (Iso.refl _) ?_ ?_ ?_).symm
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (CommSq.map_lift_neg_mapBiprod Q _ _)).trans (lift_comp_map hI₂ hI₃))
  · exact (Category.comp_id _).trans ((biprod.mapBiprod_hom_desc Q _ _ _ _).symm.trans
      ((congrArg (_ ≫ ·) (map_comp_desc hC₂ hC₃)).trans (Category.assoc _ _ _).symm))
  · exact (Category.id_comp _).symm

/-- Let $0 \to F_1(X) \to F_2(X) \oplus F_3(X) \to X \to 0$ be exact for every $X$, the first map
being $(i_2, -i_3)$.  Let $D_1, D_2, D_3$ be functors of $D(\mathcal A)$ with $D_j(K) \cong F_j(K)$
for complexes $K$, and let $I_2, I_3, C_2, C_3$ be the morphisms which $i_2, i_3, c_2, c_3$ induce.
Then there is a morphism $\delta \colon \mathrm{id} \to D_1[1]$ such that $D_1(E) \to D_2(E) \oplus
D_3(E) \to E \to D_1(E)[1]$ is a distinguished triangle for every $E$. -/
theorem exists_natTrans_mem_distTriang_of_commSq (w : i₂ ≫ c₂ = i₃ ≫ c₃)
    (h : ∀ X, (CommSq.mk (congr_app w X)).shortComplex.ShortExact)
    (hI₂ : ∀ K, γ₁.hom.app K ≫ I₂.app (Q.obj K) =
      Q.map ((NatTrans.mapHomologicalComplex i₂ (ComplexShape.up ℤ)).app K) ≫ γ₂.hom.app K)
    (hI₃ : ∀ K, γ₁.hom.app K ≫ I₃.app (Q.obj K) =
      Q.map ((NatTrans.mapHomologicalComplex i₃ (ComplexShape.up ℤ)).app K) ≫ γ₃.hom.app K)
    (hC₂ : ∀ K, γ₂.hom.app K ≫ C₂.app (Q.obj K) = Q.map (mapComplexToSelf c₂ K))
    (hC₃ : ∀ K, γ₃.hom.app K ≫ C₃.app (Q.obj K) = Q.map (mapComplexToSelf c₃ K)) :
    ∃ δ : 𝟭 (DerivedCategory A) ⟶ D₁ ⋙ shiftFunctor (DerivedCategory A) (1 : ℤ),
      ∀ E, Triangle.mk (biprod.lift (I₂.app E) (-I₃.app E)) (biprod.desc (C₂.app E) (C₃.app E))
        (δ.app E) ∈ distTriang (DerivedCategory A) := by
  let δ : 𝟭 (DerivedCategory A) ⟶ D₁ ⋙ shiftFunctor (DerivedCategory A) (1 : ℤ) :=
    Localization.liftNatTrans Q (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) Q
      (Q ⋙ D₁ ⋙ shiftFunctor (DerivedCategory A) (1 : ℤ)) _ _ (connectingQ γ₁ w h)
  have hδ (K : CochainComplex A ℤ) : δ.app (Q.obj K) = (connectingQ γ₁ w h).app K := by
    rw [Localization.liftNatTrans_app]
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine ⟨δ, fun E ↦ ?_⟩
  let e := Q.objObjPreimageIso E
  have hK := mem_distTriang_Q γ₁ γ₂ γ₃ w h _ (hI₂ (Q.objPreimage E)) (hI₃ _) (hC₂ _) (hC₃ _)
  rw [← hδ] at hK
  refine isomorphic_distinguished _ hK _ (Triangle.isoMk (Triangle.mk _ _ _) (Triangle.mk _ _ _)
    (D₁.mapIso e) (biprod.mapIso (D₂.mapIso e) (D₃.mapIso e)) e ?_ ?_
      (δ.naturality e.hom).symm).symm
  · apply biprod.hom_ext <;> simp
  · apply biprod.hom_ext' <;> simp

end DerivedCategory
