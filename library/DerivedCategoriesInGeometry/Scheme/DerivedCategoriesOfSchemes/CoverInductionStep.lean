/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/CoverInductionStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Two out of three along a comparison of Mayer–Vietoris triangles

Let `F`, `P`, `G` be triangulated functors, `τ : F ⟶ P ⋙ G` a natural transformation compatible with
the shifts and `ψ : P(T) ⟶ T'` a morphism of triangles.  The morphisms `F(Tᵢ) ⟶ G(P(Tᵢ)) ⟶ G(T'ᵢ)`
form a morphism of triangles `F(T) ⟶ G(T')`.  When `T` and `T'` are distinguished, the first of them
is invertible if the other two are.  When the middle vertices are biproducts and `ψ` is diagonal
there, the second is invertible if it is so on each summand.  For the derived base change map
([Stacks, Tag 0DJ9]) `F = Rf_* ⋙ Lg^*`, `P = L(g')^*` and `G = Rf'_*`.

## Main definitions

* `DCAG.Cohomology.BaseChangeCover.comparisonLadder`: the morphism of triangles `F(T) ⟶ G(T')`.
* `DCAG.Cohomology.BaseChangeCover.coverMiddleMap`: the morphism `P(A ⊞ B) ⟶ A' ⊞ B'` with given
  components `P(A) ⟶ A'` and `P(B) ⟶ B'`.

## Main results

* `DCAG.Cohomology.BaseChangeCover.isIso_comp_app_obj₁`: two out of three along the ladder.
* `DCAG.Cohomology.BaseChangeCover.boundary_square_comp`: the boundary square of the ladder.
* `DCAG.Cohomology.BaseChangeCover.isIso_comp_app_coverMiddleMap`: invertibility at a biproduct
  follows from invertibility on both summands.

## References

* [Stacks Project, Tag 0DJ9](https://stacks.math.columbia.edu/tag/0DJ9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open CategoryTheory.Pretriangulated

namespace DCAG.Cohomology.BaseChangeCover

/-! ### The ladder of a shift-compatible comparison -/

section Ladder

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D]

section Square

variable {F : C ⥤ D} {P : C ⥤ C'} {G : C' ⥤ D}

/-- **One square of the ladder**: a naturality square of `τ : F ⟶ P ⋙ G` glued to the image under
`G` of a commuting square. -/
theorem map_comp_app_comp_map (τ : F ⟶ P ⋙ G) {X Y : C} (u : X ⟶ Y)
    {X' Y' : C'} (u' : X' ⟶ Y') (a : P.obj X ⟶ X') (b : P.obj Y ⟶ Y')
    (h : P.map u ≫ b = a ≫ u') :
    F.map u ≫ τ.app Y ≫ G.map b = (τ.app X ≫ G.map a) ≫ G.map u' := by
  have hn : F.map u ≫ τ.app Y = τ.app X ≫ G.map (P.map u) := τ.naturality u
  rw [← assoc, hn, assoc, ← G.map_comp, h, G.map_comp, assoc]

end Square

variable [HasShift C ℤ] [HasShift C' ℤ] [HasShift D ℤ]
variable {F : C ⥤ D} {P : C ⥤ C'} {G : C' ⥤ D} [F.CommShift ℤ] [P.CommShift ℤ] [G.CommShift ℤ]

/-- The boundary square of a natural transformation compatible with the shifts. -/
private theorem commShift_boundary_square {F₁ F₂ : C ⥤ D} [F₁.CommShift ℤ] [F₂.CommShift ℤ]
    (τ : F₁ ⟶ F₂) [NatTrans.CommShift τ ℤ] {Z W : C} (c : Z ⟶ W⟦(1 : ℤ)⟧) :
    (F₁.map c ≫ (F₁.commShiftIso (1 : ℤ)).hom.app W) ≫ (τ.app W)⟦(1 : ℤ)⟧' =
      τ.app Z ≫ F₂.map c ≫ (F₂.commShiftIso (1 : ℤ)).hom.app W := by
  rw [assoc, NatTrans.shift_app_comm τ (1 : ℤ) W, ← assoc, τ.naturality c, assoc]

/-- The image under `G` of a morphism of triangles `ψ : P(T) ⟶ T'`, as a morphism out of
`(P ⋙ G)(T)`. -/
private def pushTriangleMorphism {T : Triangle C} {T' : Triangle C'}
    (ψ : P.mapTriangle.obj T ⟶ T') :
    (P ⋙ G).mapTriangle.obj T ⟶ G.mapTriangle.obj T' :=
  (Functor.mapTriangleCompIso P G).hom.app T ≫ G.mapTriangle.map ψ

/-- The first component of the image under `G` of a morphism of triangles. -/
private theorem pushTriangleMorphism_hom₁ {T : Triangle C} {T' : Triangle C'}
    (ψ : P.mapTriangle.obj T ⟶ T') :
    (pushTriangleMorphism (G := G) ψ).hom₁ = G.map ψ.hom₁ := by
  simp only [pushTriangleMorphism, Functor.comp_obj, triangleCategory_comp,
    TriangleMorphism.comp_hom₁, Functor.mapTriangleCompIso_hom_app_hom₁,
    Functor.mapTriangle_map_hom₁]
  exact Category.id_comp _

/-- The third component of the image under `G` of a morphism of triangles. -/
private theorem pushTriangleMorphism_hom₃ {T : Triangle C} {T' : Triangle C'}
    (ψ : P.mapTriangle.obj T ⟶ T') :
    (pushTriangleMorphism (G := G) ψ).hom₃ = G.map ψ.hom₃ := by
  simp only [pushTriangleMorphism, Functor.comp_obj, triangleCategory_comp,
    TriangleMorphism.comp_hom₃, Functor.mapTriangleCompIso_hom_app_hom₃,
    Functor.mapTriangle_map_hom₃]
  exact Category.id_comp _

/-- **The boundary square of the ladder** commutes when `τ` is compatible with the shifts. -/
theorem boundary_square_comp (τ : F ⟶ P ⋙ G) [NatTrans.CommShift τ ℤ]
    {T : Triangle C} {T' : Triangle C'} (ψ : P.mapTriangle.obj T ⟶ T') :
    (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (τ.app T.obj₁ ≫ G.map ψ.hom₁)⟦(1 : ℤ)⟧' =
      (τ.app T.obj₃ ≫ G.map ψ.hom₃) ≫
        (G.map T'.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T'.obj₁) := by
  have hm0 := (pushTriangleMorphism (G := G) ψ).comm₃
  rw [pushTriangleMorphism_hom₁, pushTriangleMorphism_hom₃] at hm0
  have hm : ((P ⋙ G).map T.mor₃ ≫ ((P ⋙ G).commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
      (G.map ψ.hom₁)⟦(1 : ℤ)⟧' =
      G.map ψ.hom₃ ≫ (G.map T'.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T'.obj₁) := hm0
  have hb := commShift_boundary_square τ T.mor₃
  rw [(shiftFunctor D (1 : ℤ)).map_comp, ← assoc, hb, assoc, hm]
  exact (assoc _ _ _).symm

/-- **The ladder of a comparison twisted by a morphism of triangles.** For `τ : F ⟶ P ⋙ G` and
a morphism of triangles `ψ : P(T) ⟶ T'`, the morphisms `τ.app T.objᵢ ≫ G.map ψ.homᵢ` form a
morphism of triangles, provided that the boundary square commutes. -/
def comparisonLadder (τ : F ⟶ P ⋙ G)
    {T : Triangle C} {T' : Triangle C'} (ψ : P.mapTriangle.obj T ⟶ T')
    (hbd : (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (τ.app T.obj₁ ≫ G.map ψ.hom₁)⟦(1 : ℤ)⟧' =
      (τ.app T.obj₃ ≫ G.map ψ.hom₃) ≫
        (G.map T'.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T'.obj₁)) :
    F.mapTriangle.obj T ⟶ G.mapTriangle.obj T' :=
  Triangle.homMk _ _ (τ.app T.obj₁ ≫ G.map ψ.hom₁) (τ.app T.obj₂ ≫ G.map ψ.hom₂)
    (τ.app T.obj₃ ≫ G.map ψ.hom₃)
    (map_comp_app_comp_map τ T.mor₁ T'.mor₁ ψ.hom₁ ψ.hom₂ ψ.comm₁)
    (map_comp_app_comp_map τ T.mor₂ T'.mor₂ ψ.hom₂ ψ.hom₃ ψ.comm₂) hbd

section Pretriangulated

variable [HasZeroObject C] [HasZeroObject C'] [HasZeroObject D]
  [Preadditive C] [Preadditive C'] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C' n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated C'] [Pretriangulated D]

/-- **Two out of three along the twisted ladder, at the first vertex.** If the comparison
twisted by `ψ` is invertible at the second and the third vertex, then it is invertible at the
first. -/
theorem isIso_comp_app_obj₁ [F.IsTriangulated] [G.IsTriangulated]
    (τ : F ⟶ P ⋙ G) {T : Triangle C} {T' : Triangle C'}
    (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C') (ψ : P.mapTriangle.obj T ⟶ T')
    (hbd : (F.map T.mor₃ ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₁) ≫
        (τ.app T.obj₁ ≫ G.map ψ.hom₁)⟦(1 : ℤ)⟧' =
      (τ.app T.obj₃ ≫ G.map ψ.hom₃) ≫
        (G.map T'.mor₃ ≫ (G.commShiftIso (1 : ℤ)).hom.app T'.obj₁))
    (h₂ : IsIso (τ.app T.obj₂ ≫ G.map ψ.hom₂))
    (h₃ : IsIso (τ.app T.obj₃ ≫ G.map ψ.hom₃)) :
    IsIso (τ.app T.obj₁ ≫ G.map ψ.hom₁) :=
  Pretriangulated.isIso₁_of_isIso₂₃ (comparisonLadder τ ψ hbd)
    (F.map_distinguished T hT) (G.map_distinguished T' hT') h₂ h₃

end Pretriangulated

end Ladder

/-! ### Biproducts under an additive functor -/

/-- An additive functor sends the decomposition of the identity of `A ⊞ B` to a decomposition of an
identity. -/
private theorem map_biprod_total {E E' : Type*} [Category* E] [Category* E']
    [Preadditive E] [Preadditive E'] (H : E ⥤ E') [H.Additive] (A B : E)
    [HasBinaryBiproduct A B] :
    H.map (biprod.fst : A ⊞ B ⟶ A) ≫ H.map (biprod.inl : A ⟶ A ⊞ B) +
      H.map (biprod.snd : A ⊞ B ⟶ B) ≫ H.map (biprod.inr : B ⟶ A ⊞ B) =
      𝟙 (H.obj (A ⊞ B)) := by
  rw [← H.map_comp, ← H.map_comp, ← H.map_add, biprod.total, H.map_id]

/-- A morphism that is diagonal for two decompositions of the identity is invertible if both
diagonal entries are. -/
private theorem isIso_of_diagonal {E : Type*} [Category* E] [Preadditive E]
    {X Y X₁ X₂ Y₁ Y₂ : E} (p₁ : X ⟶ X₁) (i₁ : X₁ ⟶ X) (p₂ : X ⟶ X₂) (i₂ : X₂ ⟶ X)
    (q₁ : Y ⟶ Y₁) (j₁ : Y₁ ⟶ Y) (q₂ : Y ⟶ Y₂) (j₂ : Y₂ ⟶ Y)
    (hX : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 X) (hY : q₁ ≫ j₁ + q₂ ≫ j₂ = 𝟙 Y)
    (m : X ⟶ Y) (a : X₁ ⟶ Y₁) (b : X₂ ⟶ Y₂) [IsIso a] [IsIso b]
    (hi₁ : i₁ ≫ m = a ≫ j₁) (hi₂ : i₂ ≫ m = b ≫ j₂)
    (hp₁ : m ≫ q₁ = p₁ ≫ a) (hp₂ : m ≫ q₂ = p₂ ≫ b) :
    IsIso m := by
  refine ⟨⟨q₁ ≫ inv a ≫ i₁ + q₂ ≫ inv b ≫ i₂, ?_, ?_⟩⟩
  · rw [Preadditive.comp_add, ← assoc m, ← assoc m, hp₁, hp₂]
    simpa using hX
  · simp only [Preadditive.add_comp, assoc, hi₁, hi₂]
    simpa using hY

/-! ### The middle vertex of a Mayer–Vietoris triangle -/

section CoverSquares

variable {C C' : Type*} [Category* C] [Category* C'] [Preadditive C] [Preadditive C']
  (P : C ⥤ C') [P.Additive]

variable {A B : C} [HasBinaryBiproduct A B] {A' B' : C'} [HasBinaryBiproduct A' B']

/-- **The middle component of a morphism of Mayer–Vietoris triangles**: the morphism
`P(A ⊞ B) ⟶ A' ⊞ B'` with components `P(A) ⟶ A'` and `P(B) ⟶ B'`. -/
def coverMiddleMap (bU : P.obj A ⟶ A') (bV : P.obj B ⟶ B') :
    P.obj (A ⊞ B) ⟶ A' ⊞ B' :=
  biprod.lift (P.map biprod.fst ≫ bU) (P.map biprod.snd ≫ bV)

variable (bU : P.obj A ⟶ A') (bV : P.obj B ⟶ B')

omit [P.Additive] in
/-- The first projection of the middle component. -/
theorem coverMiddleMap_comp_fst :
    coverMiddleMap P bU bV ≫ biprod.fst = P.map biprod.fst ≫ bU :=
  biprod.lift_fst _ _

omit [P.Additive] in
/-- The second projection of the middle component. -/
theorem coverMiddleMap_comp_snd :
    coverMiddleMap P bU bV ≫ biprod.snd = P.map biprod.snd ≫ bV :=
  biprod.lift_snd _ _

/-- The middle component restricted to the first summand. -/
theorem map_inl_comp_coverMiddleMap :
    P.map (biprod.inl : A ⟶ A ⊞ B) ≫ coverMiddleMap P bU bV = bU ≫ biprod.inl := by
  refine biprod.hom_ext _ _ ?_ ?_ <;>
    simp [coverMiddleMap_comp_fst, coverMiddleMap_comp_snd, ← P.map_comp_assoc]

/-- The middle component restricted to the second summand. -/
theorem map_inr_comp_coverMiddleMap :
    P.map (biprod.inr : B ⟶ A ⊞ B) ≫ coverMiddleMap P bU bV = bV ≫ biprod.inr := by
  refine biprod.hom_ext _ _ ?_ ?_ <;>
    simp [coverMiddleMap_comp_fst, coverMiddleMap_comp_snd, ← P.map_comp_assoc]

omit [P.Additive] in
/-- **The first square of a morphism of Mayer–Vietoris triangles**: it commutes if it does so on
each summand of the middle vertex. -/
theorem map_biprod_lift_comp_coverMiddleMap {L : C} {L' : C'} (r₁ : L ⟶ A) (r₂ : L ⟶ B)
    (r₁' : L' ⟶ A') (r₂' : L' ⟶ B') (Ψ : P.obj L ⟶ L')
    (hr₁ : P.map r₁ ≫ bU = Ψ ≫ r₁') (hr₂ : P.map r₂ ≫ bV = Ψ ≫ r₂') :
    P.map (biprod.lift r₁ r₂) ≫ coverMiddleMap P bU bV = Ψ ≫ biprod.lift r₁' r₂' := by
  refine biprod.hom_ext _ _ ?_ ?_ <;>
    simp [coverMiddleMap_comp_fst, coverMiddleMap_comp_snd, ← P.map_comp_assoc, hr₁, hr₂]

section Middle

variable {D : Type*} [Category* D] [Preadditive D] {F : C ⥤ D} {G : C' ⥤ D}
  [F.Additive] [G.Additive]

/-- **Invertibility at the middle vertex**: for a natural transformation `τ : F ⟶ P ⋙ G` of additive
functors, `τ.app (A ⊞ B) ≫ G.map (coverMiddleMap P bU bV)` is invertible if `τ.app A ≫ G.map bU` and
`τ.app B ≫ G.map bV` are. -/
theorem isIso_comp_app_coverMiddleMap (τ : F ⟶ P ⋙ G)
    (hU : IsIso (τ.app A ≫ G.map bU)) (hV : IsIso (τ.app B ≫ G.map bV)) :
    IsIso (τ.app (A ⊞ B) ≫ G.map (coverMiddleMap P bU bV)) := by
  have hnl : F.map (biprod.inl : A ⟶ A ⊞ B) ≫ τ.app (A ⊞ B) =
      τ.app A ≫ G.map (P.map (biprod.inl : A ⟶ A ⊞ B)) := τ.naturality _
  have hnr : F.map (biprod.inr : B ⟶ A ⊞ B) ≫ τ.app (A ⊞ B) =
      τ.app B ≫ G.map (P.map (biprod.inr : B ⟶ A ⊞ B)) := τ.naturality _
  have hnf : F.map (biprod.fst : A ⊞ B ⟶ A) ≫ τ.app A =
      τ.app (A ⊞ B) ≫ G.map (P.map (biprod.fst : A ⊞ B ⟶ A)) := τ.naturality _
  have hns : F.map (biprod.snd : A ⊞ B ⟶ B) ≫ τ.app B =
      τ.app (A ⊞ B) ≫ G.map (P.map (biprod.snd : A ⊞ B ⟶ B)) := τ.naturality _
  refine isIso_of_diagonal (F.map biprod.fst) (F.map biprod.inl)
    (F.map biprod.snd) (F.map biprod.inr) (G.map biprod.fst) (G.map biprod.inl)
    (G.map biprod.snd) (G.map biprod.inr) (map_biprod_total F A B)
    (map_biprod_total G A' B') _ (τ.app A ≫ G.map bU) (τ.app B ≫ G.map bV) ?_ ?_ ?_ ?_
  · rw [← assoc, hnl, assoc, ← G.map_comp, map_inl_comp_coverMiddleMap, G.map_comp, ← assoc]
  · rw [← assoc, hnr, assoc, ← G.map_comp, map_inr_comp_coverMiddleMap, G.map_comp, ← assoc]
  · rw [assoc, ← G.map_comp, coverMiddleMap_comp_fst, G.map_comp, ← assoc, ← hnf, assoc]
  · rw [assoc, ← G.map_comp, coverMiddleMap_comp_snd, G.map_comp, ← assoc, ← hns, assoc]

end Middle

end CoverSquares

end DCAG.Cohomology.BaseChangeCover

end
