/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InverseImageTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBilinear

/-!
# Bilinear pairings of inverse images of sheaves of modules

Let `f` be a morphism of topoi and `O` a sheaf of rings on its target.

## Main definitions

* `DCAG.SheafOfModules.inverseImageBilinearEquiv`: the bilinear pairings of `f⁻¹F` and `f⁻¹G` with
  values in `N` are those of `F` and `G` with values in `f_*N`.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry CategoryTheory.Sheaf
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.ToposPushforward

namespace DCAG.SheafOfModules

/-! ## Transport of a pairing square across an adjunction -/

section Transport

universe v u v' u'

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]
  [HasFiniteProducts E] [HasFiniteProducts F]
  {Φ : F ⥤ E} {Ψ : E ⥤ F} (adj : Φ ⊣ Ψ)

/-- The adjunct of a product comparison followed by a product of two morphisms and a binary
operation is the product of the adjuncts followed by the transported operation. -/
lemma homEquiv_prodComparison_prodMap_comp {A₁ A₂ : F} {B₁ B₂ B : E}
    (a₁ : Φ.obj A₁ ⟶ B₁) (a₂ : Φ.obj A₂ ⟶ B₂) (n : B₁ ⨯ B₂ ⟶ B)
    (n' : Ψ.obj B₁ ⨯ Ψ.obj B₂ ⟶ Ψ.obj B) (hn : prodComparison Ψ B₁ B₂ ≫ n' = Ψ.map n) :
    adj.homEquiv (A₁ ⨯ A₂) B (prodComparison Φ A₁ A₂ ≫ prod.map a₁ a₂ ≫ n) =
      prod.map (adj.homEquiv A₁ B₁ a₁) (adj.homEquiv A₂ B₂ a₂) ≫ n' := by
  rw [← Category.assoc, adj.homEquiv_naturality_right, ← hn, ← Category.assoc,
    homEquiv_prodComparison_prodMap adj]

/-- A square of pairings commutes if and only if the square of the adjoint morphisms commutes. -/
lemma homEquiv_pairSquare_iff {X A A₁ A₂ : F} {B B₁ B₂ : E} (a : Φ.obj A ⟶ B)
    (a₁ : Φ.obj A₁ ⟶ B₁) (a₂ : Φ.obj A₂ ⟶ B₂) (m : X ⟶ A) (d₁ : X ⟶ A₁) (d₂ : X ⟶ A₂)
    (n : B₁ ⨯ B₂ ⟶ B) (n' : Ψ.obj B₁ ⨯ Ψ.obj B₂ ⟶ Ψ.obj B)
    (hn : prodComparison Ψ B₁ B₂ ≫ n' = Ψ.map n) :
    Φ.map m ≫ a = prod.lift (Φ.map d₁ ≫ a₁) (Φ.map d₂ ≫ a₂) ≫ n ↔
      m ≫ adj.homEquiv A B a =
        prod.lift (d₁ ≫ adj.homEquiv A₁ B₁ a₁) (d₂ ≫ adj.homEquiv A₂ B₂ a₂) ≫ n' := by
  have key : prod.lift (Φ.map d₁ ≫ a₁) (Φ.map d₂ ≫ a₂) =
      Φ.map (prod.lift d₁ d₂) ≫ prodComparison Φ A₁ A₂ ≫ prod.map a₁ a₂ :=
    prod.hom_ext (by simp [← Functor.map_comp_assoc])
      (by simp [← Functor.map_comp_assoc])
  have key' : prod.lift (d₁ ≫ adj.homEquiv A₁ B₁ a₁) (d₂ ≫ adj.homEquiv A₂ B₂ a₂) =
      prod.lift d₁ d₂ ≫
        prod.map (adj.homEquiv A₁ B₁ a₁) (adj.homEquiv A₂ B₂ a₂) :=
    prod.hom_ext (by simp) (by simp)
  rw [key, key']
  simp only [Category.assoc]
  rw [← Equiv.apply_eq_iff_eq (adj.homEquiv X B), adj.homEquiv_naturality_left,
    adj.homEquiv_naturality_left, homEquiv_prodComparison_prodMap_comp adj a₁ a₂ n n' hn]

omit [HasFiniteProducts F] in
/-- A morphism into a product, composed with `u` on the first factor and then with a pairing, is the
morphism composed with the pairing of `u`. -/
lemma lift_comp_prodMap_eq {Y W W' B B' : E} (u : W ⟶ W') (y : Y ⟶ B') (d : Y ⟶ W)
    (n : W' ⨯ B' ⟶ B) (n' : W ⨯ B' ⟶ B) (hn : n' = prod.map u (𝟙 B') ≫ n) :
    prod.lift (d ≫ u) y ≫ n = prod.lift d y ≫ n' := by
  rw [hn, ← Category.assoc, prod.lift_map, Category.comp_id]

omit [HasFiniteProducts E] [HasFiniteProducts F] in
/-- Appending a morphism to a compatibility between two comparisons. -/
lemma comp_assoc_eq {X P W B Y : E} {γ : X ⟶ P} {D : P ⟶ W} {u : X ⟶ Y} {c : Y ⟶ W}
    (q : W ⟶ B) (h : γ ≫ D = u ≫ c) : γ ≫ D ≫ q = u ≫ c ≫ q := by
  rw [← Category.assoc, h, Category.assoc]

/-- A square of pairings whose source is a product of images of `Φ` commutes if and only if the
square of the adjoint morphisms commutes. -/
lemma square_transport_iff {Y A A₁ A₂ : F} {P B B₁ B₂ : E}
    (γ : Φ.obj Y ⟶ P) [IsIso γ]
    (L : P ⟶ B) (D₁ : P ⟶ B₁) (D₂ : P ⟶ B₂)
    (a : Φ.obj A ⟶ B) (a₁ : Φ.obj A₁ ⟶ B₁) (a₂ : Φ.obj A₂ ⟶ B₂)
    (m : Y ⟶ A) (d₁ : Y ⟶ A₁) (d₂ : Y ⟶ A₂)
    (n : B₁ ⨯ B₂ ⟶ B) (n' : Ψ.obj B₁ ⨯ Ψ.obj B₂ ⟶ Ψ.obj B)
    (hn : prodComparison Ψ B₁ B₂ ≫ n' = Ψ.map n)
    (hL : γ ≫ L = Φ.map m ≫ a) (h₁ : γ ≫ D₁ = Φ.map d₁ ≫ a₁)
    (h₂ : γ ≫ D₂ = Φ.map d₂ ≫ a₂) :
    L = prod.lift D₁ D₂ ≫ n ↔
      m ≫ adj.homEquiv A B a =
        prod.lift (d₁ ≫ adj.homEquiv A₁ B₁ a₁) (d₂ ≫ adj.homEquiv A₂ B₂ a₂) ≫ n' := by
  have eR : γ ≫ prod.lift D₁ D₂ ≫ n = prod.lift (Φ.map d₁ ≫ a₁) (Φ.map d₂ ≫ a₂) ≫ n := by
    rw [← Category.assoc, prod.comp_lift, h₁, h₂]
  rw [← cancel_epi γ, hL, eR]
  exact homEquiv_pairSquare_iff adj a a₁ a₂ m d₁ d₂ n n' hn

/-- The statement `square_transport_iff` for a pairing with a scalar as first argument. -/
private lemma square_transport_iff_of_comp {Y A A₁ A₂ : F} {P B B₁ B₂ : E}
    (γ : Φ.obj Y ⟶ P) [IsIso γ]
    (L : P ⟶ B) (D₁ : P ⟶ B₁) (D₂ : P ⟶ B₂)
    (a : Φ.obj A ⟶ B) (a₁ : Φ.obj A₁ ⟶ B₁) (a₂ : Φ.obj A₂ ⟶ B₂)
    (m : Y ⟶ A) (d₁ : Y ⟶ A₁) (d₂ : Y ⟶ A₂)
    (n : B₁ ⨯ B₂ ⟶ B) (n' : Ψ.obj B₁ ⨯ Ψ.obj B₂ ⟶ Ψ.obj B)
    (n₀ : A₁ ⨯ Ψ.obj B₂ ⟶ Ψ.obj B)
    (hn : prodComparison Ψ B₁ B₂ ≫ n' = Ψ.map n)
    (hn₀ : n₀ = prod.map (adj.homEquiv A₁ B₁ a₁) (𝟙 (Ψ.obj B₂)) ≫ n')
    (hL : γ ≫ L = Φ.map m ≫ a) (h₁ : γ ≫ D₁ = Φ.map d₁ ≫ a₁)
    (h₂ : γ ≫ D₂ = Φ.map d₂ ≫ a₂) :
    L = prod.lift D₁ D₂ ≫ n ↔
      m ≫ adj.homEquiv A B a = prod.lift d₁ (d₂ ≫ adj.homEquiv A₂ B₂ a₂) ≫ n₀ :=
  (square_transport_iff adj γ _ _ _ _ _ _ _ _ _ _ _ hn hL h₁ h₂).trans
    (Eq.congr rfl (lift_comp_prodMap_eq _ _ _ _ _ hn₀))

end Transport

/-! ## Iterated product comparisons -/

section Iterated

universe v u v' u'

variable {E : Type u} [Category.{v} E] {F : Type u'} [Category.{v'} F]
  [HasFiniteProducts E] [HasFiniteProducts F] (Φ : F ⥤ E)

/-- The iterated product comparison `Φ((X ⨯ Y) ⨯ Z) ⟶ (ΦX ⨯ ΦY) ⨯ ΦZ`. -/
def prodComparison₃ (X Y Z : F) :
    Φ.obj ((X ⨯ Y) ⨯ Z) ⟶ (Φ.obj X ⨯ Φ.obj Y) ⨯ Φ.obj Z :=
  prodComparison Φ (X ⨯ Y) Z ≫ prod.map (prodComparison Φ X Y) (𝟙 (Φ.obj Z))

/-- The iterated product comparison `Φ(X ⨯ (Y ⨯ Z)) ⟶ ΦX ⨯ (ΦY ⨯ ΦZ)`. -/
def prodComparison₃' (X Y Z : F) :
    Φ.obj (X ⨯ (Y ⨯ Z)) ⟶ Φ.obj X ⨯ (Φ.obj Y ⨯ Φ.obj Z) :=
  prodComparison Φ X (Y ⨯ Z) ≫ prod.map (𝟙 (Φ.obj X)) (prodComparison Φ Y Z)

variable [PreservesFiniteProducts Φ]

/-- The iterated product comparison `Φ((X ⨯ Y) ⨯ Z) ⟶ (ΦX ⨯ ΦY) ⨯ ΦZ` is an isomorphism
when `Φ` preserves finite products. -/
instance isIso_prodComparison₃ (X Y Z : F) : IsIso (prodComparison₃ Φ X Y Z) := by
  have h₁ : IsIso (prodComparison Φ (X ⨯ Y) Z) := by
    rw [← PreservesLimitPair.iso_hom]; infer_instance
  have h₂ : IsIso (prodComparison Φ X Y) := by
    rw [← PreservesLimitPair.iso_hom]; infer_instance
  rw [prodComparison₃]
  infer_instance

/-- The iterated product comparison `Φ(X ⨯ (Y ⨯ Z)) ⟶ ΦX ⨯ (ΦY ⨯ ΦZ)` is an isomorphism
when `Φ` preserves finite products. -/
instance isIso_prodComparison₃' (X Y Z : F) : IsIso (prodComparison₃' Φ X Y Z) := by
  have h₁ : IsIso (prodComparison Φ X (Y ⨯ Z)) := by
    rw [← PreservesLimitPair.iso_hom]; infer_instance
  have h₂ : IsIso (prodComparison Φ Y Z) := by
    rw [← PreservesLimitPair.iso_hom]; infer_instance
  rw [prodComparison₃']
  infer_instance

variable {Φ}

/-- A binary operation on the first two factors, read through the iterated product
comparison. -/
lemma prodComparison₃_comp_prodMap {X Y X' Z : F} (opO : X ⨯ Y ⟶ X')
    (opΦ : Φ.obj X ⨯ Φ.obj Y ⟶ Φ.obj X')
    (hop : prodComparison Φ X Y ≫ opΦ = Φ.map opO) :
    prodComparison₃ Φ X Y Z ≫ prod.map opΦ (𝟙 (Φ.obj Z)) =
      Φ.map (prod.map opO (𝟙 Z)) ≫ prodComparison Φ X' Z := by
  rw [prodComparison₃, Category.assoc, prod.map_map, hop, Category.comp_id,
    ← CategoryTheory.Functor.map_id Φ Z, ← prodComparison_natural]

/-- A binary operation on the last two factors, read through the iterated product
comparison. -/
lemma prodComparison₃'_comp_prodMap {X Y Z Z' : F} (opO : Y ⨯ Z ⟶ Z')
    (opΦ : Φ.obj Y ⨯ Φ.obj Z ⟶ Φ.obj Z')
    (hop : prodComparison Φ Y Z ≫ opΦ = Φ.map opO) :
    prodComparison₃' Φ X Y Z ≫ prod.map (𝟙 (Φ.obj X)) opΦ =
      Φ.map (prod.map (𝟙 X) opO) ≫ prodComparison Φ X Z' := by
  rw [prodComparison₃', Category.assoc, prod.map_map, hop, Category.comp_id,
    ← CategoryTheory.Functor.map_id Φ X, ← prodComparison_natural]

/-- Keeping the first and third factors, read through the iterated product comparison. -/
lemma prodComparison₃_comp_liftFstFst {X Y Z : F} :
    prodComparison₃ Φ X Y Z ≫ prod.lift (prod.fst ≫ prod.fst) prod.snd =
      Φ.map (prod.lift (prod.fst ≫ prod.fst) prod.snd) ≫ prodComparison Φ X Z := by
  refine prod.hom_ext ?_ ?_ <;> simp [prodComparison₃, ← Functor.map_comp]

/-- Keeping the second and third factors, read through the iterated product comparison. -/
lemma prodComparison₃_comp_liftFstSnd {X Y Z : F} :
    prodComparison₃ Φ X Y Z ≫ prod.lift (prod.fst ≫ prod.snd) prod.snd =
      Φ.map (prod.lift (prod.fst ≫ prod.snd) prod.snd) ≫ prodComparison Φ Y Z := by
  refine prod.hom_ext ?_ ?_ <;> simp [prodComparison₃, ← Functor.map_comp]

omit [PreservesFiniteProducts Φ] in
/-- Keeping only the first factor, read through the iterated product comparison. -/
lemma prodComparison₃_comp_fstFst {X Y Z : F} :
    prodComparison₃ Φ X Y Z ≫ (prod.fst ≫ prod.fst) =
      Φ.map (prod.fst ≫ prod.fst) ≫ 𝟙 (Φ.obj X) := by
  simp [prodComparison₃, ← Functor.map_comp]

/-- Keeping the first and second factors, read through the iterated product comparison. -/
lemma prodComparison₃'_comp_liftFstFst {X Y Z : F} :
    prodComparison₃' Φ X Y Z ≫ prod.lift prod.fst (prod.snd ≫ prod.fst) =
      Φ.map (prod.lift prod.fst (prod.snd ≫ prod.fst)) ≫ prodComparison Φ X Y := by
  refine prod.hom_ext ?_ ?_ <;> simp [prodComparison₃', ← Functor.map_comp]

/-- Keeping the first and third factors, read through the iterated product comparison of the
other association. -/
lemma prodComparison₃'_comp_liftFstSnd {X Y Z : F} :
    prodComparison₃' Φ X Y Z ≫ prod.lift prod.fst (prod.snd ≫ prod.snd) =
      Φ.map (prod.lift prod.fst (prod.snd ≫ prod.snd)) ≫ prodComparison Φ X Z := by
  refine prod.hom_ext ?_ ?_ <;> simp [prodComparison₃', ← Functor.map_comp]

omit [PreservesFiniteProducts Φ] in
/-- Keeping only the second factor, read through the iterated product comparison of the other
association. -/
lemma prodComparison₃'_comp_sndFst {X Y Z : F} :
    prodComparison₃' Φ X Y Z ≫ (prod.snd ≫ prod.fst) =
      Φ.map (prod.snd ≫ prod.fst) ≫ 𝟙 (Φ.obj Y) := by
  simp [prodComparison₃', ← Functor.map_comp]

end Iterated

/-! ## The four bilinearity squares along a morphism of topoi -/

section InverseImage

universe w w' v u v' u'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [K.HasSheafCompose (forget AddCommGrpCat.{w'})]
  (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))

variable (O : Sheaf K RingCat.{w'})
  (F G : SheafOfModules.{w'} O) (N : SheafOfModules.{w} (inverseImageRingSheaf f O))

/-- The pairings of `f⁻¹F` and `f⁻¹G` with values in `N` are those of `F` and `G` with values in
`f_*N`, as morphisms of sheaves of sets. -/
def inverseImagePairingEquiv :
    (f.inverseImage.obj (moduleSheaf O F) ⨯ f.inverseImage.obj (moduleSheaf O G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) ≃
      (moduleSheaf O F ⨯ moduleSheaf O G ⟶
        moduleSheaf O ((directImageModules f O).obj N)) where
  toFun q := f.adj.homEquiv _ _
    ((PreservesLimitPair.iso f.inverseImage (moduleSheaf O F) (moduleSheaf O G)).hom ≫ q)
  invFun p := (PreservesLimitPair.iso f.inverseImage (moduleSheaf O F)
    (moduleSheaf O G)).inv ≫ (f.adj.homEquiv _ _).symm p
  left_inv _ := by
    simp only [Equiv.symm_apply_apply]
    exact Iso.inv_hom_id_assoc _ _
  right_inv _ := by
    simp only [Iso.hom_inv_id_assoc]
    exact Equiv.apply_symm_apply _ _

/-- `inverseImagePairingEquiv` sends a pairing `q` of the inverse images to the adjunct of its
precomposition with the product comparison of `f⁻¹`. -/
@[simp]
lemma inverseImagePairingEquiv_apply
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    inverseImagePairingEquiv f O F G N q =
      f.adj.homEquiv _ _
        (prodComparison f.inverseImage (moduleSheaf O F) (moduleSheaf O G) ≫ q) := rfl

/-- A pairing of `f⁻¹F` and `f⁻¹G` is additive in the first argument if and only if the pairing of
`F` and `G` is. -/
lemma inverseImage_addLeftSquare_iff
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    addLeftSquare (inverseImageRingSheaf f O) q ↔
      addLeftSquare O (inverseImagePairingEquiv f O F G N q) := by
  rw [addLeftSquare, addLeftSquare, inverseImagePairingEquiv_apply]
  exact square_transport_iff f.adj
    (prodComparison₃ f.inverseImage (moduleSheaf O F) (moduleSheaf O F) (moduleSheaf O G))
    _ _ _ _ _ _ (prod.map (moduleAddHom O F) (𝟙 (moduleSheaf O G)))
    (prod.lift (prod.fst ≫ prod.fst) prod.snd) (prod.lift (prod.fst ≫ prod.snd) prod.snd)
    (moduleAddHom (inverseImageRingSheaf f O) N)
    (moduleAddHom O ((directImageModules f O).obj N))
    (moduleAdd_map_aux' K f.pushforward (inverseImageRingSheaf f O) N).symm
    (comp_assoc_eq q (prodComparison₃_comp_prodMap _ _
      (moduleAdd_map_aux' J f.inverseImage O F).symm))
    (comp_assoc_eq q prodComparison₃_comp_liftFstFst)
    (comp_assoc_eq q prodComparison₃_comp_liftFstSnd)

/-- A pairing of `f⁻¹F` and `f⁻¹G` is additive in the second argument if and only if the pairing of
`F` and `G` is. -/
lemma inverseImage_addRightSquare_iff
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    addRightSquare (inverseImageRingSheaf f O) q ↔
      addRightSquare O (inverseImagePairingEquiv f O F G N q) := by
  rw [addRightSquare, addRightSquare, inverseImagePairingEquiv_apply]
  exact square_transport_iff f.adj
    (prodComparison₃' f.inverseImage (moduleSheaf O F) (moduleSheaf O G) (moduleSheaf O G))
    _ _ _ _ _ _ (prod.map (𝟙 (moduleSheaf O F)) (moduleAddHom O G))
    (prod.lift prod.fst (prod.snd ≫ prod.fst)) (prod.lift prod.fst (prod.snd ≫ prod.snd))
    (moduleAddHom (inverseImageRingSheaf f O) N)
    (moduleAddHom O ((directImageModules f O).obj N))
    (moduleAdd_map_aux' K f.pushforward (inverseImageRingSheaf f O) N).symm
    (comp_assoc_eq q (prodComparison₃'_comp_prodMap _ _
      (moduleAdd_map_aux' J f.inverseImage O G).symm))
    (comp_assoc_eq q prodComparison₃'_comp_liftFstFst)
    (comp_assoc_eq q prodComparison₃'_comp_liftFstSnd)

/-- The scalar action on the direct image is the scalar action over the direct-image ring,
precomposed with the unit `O ⟶ f_*f⁻¹O` on the scalar factor. -/
lemma moduleSMulHom_directImage :
    moduleSMulHom O ((directImageModules f O).obj N) =
      prod.map (f.adj.homEquiv (Sheaf.ringSheaf O)
            (Sheaf.ringSheaf (inverseImageRingSheaf f O))
            (𝟙 (Sheaf.ringSheaf (inverseImageRingSheaf f O))))
          (𝟙 (moduleSheaf O ((directImageModules f O).obj N))) ≫
        moduleSMulHom (pushforwardRingSheaf f (inverseImageRingSheaf f O))
          ((pushforwardModuleFunctor f (inverseImageRingSheaf f O)).obj N) := by
  rw [homEquiv_id_eq_ringUnit]
  exact moduleSMulHom_restrictScalars (ringUnit f O) _

/-- A pairing of `f⁻¹F` and `f⁻¹G` is linear in the first argument if and only if the pairing of `F`
and `G` is. -/
lemma inverseImage_smulLeftSquare_iff
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    smulLeftSquare (inverseImageRingSheaf f O) q ↔
      smulLeftSquare O (inverseImagePairingEquiv f O F G N q) := by
  rw [smulLeftSquare, smulLeftSquare, inverseImagePairingEquiv_apply]
  exact square_transport_iff_of_comp f.adj
    (prodComparison₃ f.inverseImage (Sheaf.ringSheaf O) (moduleSheaf O F) (moduleSheaf O G))
    _ _ _ _ _ _ (prod.map (moduleSMulHom O F) (𝟙 (moduleSheaf O G)))
    (prod.fst ≫ prod.fst) (prod.lift (prod.fst ≫ prod.snd) prod.snd)
    (moduleSMulHom (inverseImageRingSheaf f O) N)
    (moduleSMulHom (pushforwardRingSheaf f (inverseImageRingSheaf f O))
      ((pushforwardModuleFunctor f (inverseImageRingSheaf f O)).obj N))
    (moduleSMulHom O ((directImageModules f O).obj N))
    (moduleSMul_map_aux' K f.pushforward (inverseImageRingSheaf f O) N).symm
    (moduleSMulHom_directImage f O N)
    (comp_assoc_eq q (prodComparison₃_comp_prodMap _ _
      (moduleSMul_map_aux' J f.inverseImage O F).symm))
    prodComparison₃_comp_fstFst
    (comp_assoc_eq q prodComparison₃_comp_liftFstSnd)

/-- A pairing of `f⁻¹F` and `f⁻¹G` is linear in the second argument if and only if the pairing of
`F` and `G` is. -/
lemma inverseImage_smulRightSquare_iff
    (q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
      moduleSheaf (inverseImageRingSheaf f O) N) :
    smulRightSquare (inverseImageRingSheaf f O) q ↔
      smulRightSquare O (inverseImagePairingEquiv f O F G N q) := by
  rw [smulRightSquare, smulRightSquare, inverseImagePairingEquiv_apply]
  exact square_transport_iff_of_comp f.adj
    (prodComparison₃' f.inverseImage (moduleSheaf O F) (Sheaf.ringSheaf O) (moduleSheaf O G))
    _ _ _ _ _ _ (prod.map (𝟙 (moduleSheaf O F)) (moduleSMulHom O G))
    (prod.snd ≫ prod.fst) (prod.lift prod.fst (prod.snd ≫ prod.snd))
    (moduleSMulHom (inverseImageRingSheaf f O) N)
    (moduleSMulHom (pushforwardRingSheaf f (inverseImageRingSheaf f O))
      ((pushforwardModuleFunctor f (inverseImageRingSheaf f O)).obj N))
    (moduleSMulHom O ((directImageModules f O).obj N))
    (moduleSMul_map_aux' K f.pushforward (inverseImageRingSheaf f O) N).symm
    (moduleSMulHom_directImage f O N)
    (comp_assoc_eq q (prodComparison₃'_comp_prodMap _ _
      (moduleSMul_map_aux' J f.inverseImage O G).symm))
    prodComparison₃'_comp_sndFst
    (comp_assoc_eq q prodComparison₃'_comp_liftFstSnd)

/-- The bilinear pairings of the inverse images are the bilinear pairings into the direct image. -/
def inverseImageBilinearEquiv :
    { q : moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj F) ⨯
        moduleSheaf (inverseImageRingSheaf f O) ((inverseImageModules f O).obj G) ⟶
          moduleSheaf (inverseImageRingSheaf f O) N //
      IsBilinearPairing (inverseImageRingSheaf f O) q } ≃
      { p : moduleSheaf O F ⨯ moduleSheaf O G ⟶
          moduleSheaf O ((directImageModules f O).obj N) // IsBilinearPairing O p } :=
  Equiv.subtypeEquiv (inverseImagePairingEquiv f O F G N) fun q ↦ by
    rw [isBilinearPairing_iff_squares, isBilinearPairing_iff_squares,
      inverseImage_addLeftSquare_iff, inverseImage_addRightSquare_iff,
      inverseImage_smulLeftSquare_iff, inverseImage_smulRightSquare_iff]
    exact Iff.rfl

end InverseImage

end DCAG.SheafOfModules

end
