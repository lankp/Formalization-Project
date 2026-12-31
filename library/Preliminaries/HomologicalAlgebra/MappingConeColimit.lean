/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexHomotopy
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Preliminaries.Categories.Limits.FunctorCategory.ShortExactColimit
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso

/-!
# The colimit of a system of mapping cones

Let `β : K ⟶ L` be a morphism of diagrams of cochain complexes in an abelian category with exact
colimits.  Suppose that `K` has the colimit `K'`, that `L ⟶ L'` is a cocone whose comparison
`colim L ⟶ L'` is a quasi-isomorphism, and that `φ : K' ⟶ L'` is compatible with `β` up to a
compatible system of homotopies.  Then the colimit of the mapping cones of the components of `β` is
quasi-isomorphic to the mapping cone of `φ`.  It is the colimit of the short exact sequences
`0 ⟶ Lⱼ ⟶ cone(βⱼ) ⟶ Kⱼ[1] ⟶ 0`.

## Main definitions

* `CochainComplex.mappingConeFunctor`: the diagram of the mapping cones.

## Main results

* `CochainComplex.shortExact_triangleRotateShortComplex`: the sequence
  `0 ⟶ L ⟶ cone(φ) ⟶ K[1] ⟶ 0` is short exact.
* `CochainComplex.quasiIso_of_isColimit_mappingConeFunctor`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex

open HomComplex

variable {A : Type*} [Category* A] [Abelian A] {J : Type*} [Category* J]

/-- The sequence `0 ⟶ L ⟶ cone(φ) ⟶ K[1] ⟶ 0` of cochain complexes is short exact. -/
theorem shortExact_triangleRotateShortComplex {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    (mappingCone.triangleRotateShortComplex φ).ShortExact :=
  shortExact_of_degreewise_shortExact _ fun n ↦
    (mappingCone.triangleRotateShortComplexSplitting φ n).shortExact

variable {K L : J ⥤ CochainComplex A ℤ} (β : K ⟶ L)

/-- The diagram of the mapping cones of the components of a morphism of diagrams. -/
@[simps]
noncomputable def mappingConeFunctor : J ⥤ CochainComplex A ℤ where
  obj j := mappingCone (β.app j)
  map f := mappingCone.map _ _ (K.map f) (L.map f) (β.naturality f).symm
  map_id j := by simp [mappingCone.map_id]
  map_comp f g := by simp [mappingCone.map_comp _ _ _ _ _ (β.naturality f).symm]

variable {K' L' : CochainComplex A ℤ} (a : ∀ j, K.obj j ⟶ K') (c : ∀ j, L.obj j ⟶ L') {φ : K' ⟶ L'}
  (k : ∀ j, Homotopy (β.app j ≫ c j) (a j ≫ φ))

/-- The morphisms `cone(βⱼ) ⟶ cone(φ)` induced by a compatible system of homotopies are compatible
with the transition morphisms. -/
theorem mappingCone_map_comp_mapOfHomotopy {j j' : J} (f : j ⟶ j')
    (ha : K.map f ≫ a j' = a j) (hc : L.map f ≫ c j' = c j)
    (hk : ∀ p q, (K.map f).f p ≫ (k j').hom p q = (k j).hom p q) :
    mappingCone.map _ _ (K.map f) (L.map f) (β.naturality f).symm ≫
        mappingCone.mapOfHomotopy (k j') =
      mappingCone.mapOfHomotopy (k j) := by
  ext n
  rw [mappingCone.ext_from_iff _ (n + 1) n rfl]
  constructor
  · simp [mappingCone.map, mappingCone.mapOfHomotopy, Cochain.equivHomotopy, Cochain.ofHomotopy,
      ← ha, reassoc_of% hk]
  · simp [mappingCone.map, mappingCone.mapOfHomotopy, ← hc]

/-- The inclusions `Lⱼ ⟶ cone(βⱼ)`, as a morphism of diagrams. -/
@[simps]
noncomputable def mappingConeFunctorInr : L ⟶ mappingConeFunctor β where
  app j := mappingCone.inr (β.app j)
  naturality _ _ f := ((mappingCone.triangleMap _ _ (K.map f) (L.map f)
    (β.naturality f).symm).comm₂).symm

/-- The projections `cone(βⱼ) ⟶ Kⱼ[1]`, as a morphism of diagrams. -/
@[simps]
noncomputable def mappingConeFunctorδ :
    mappingConeFunctor β ⟶ K ⋙ CategoryTheory.shiftFunctor (CochainComplex A ℤ) (1 : ℤ) where
  app j := (mappingCone.triangle (β.app j)).mor₃
  naturality _ _ f := ((mappingCone.triangleMap _ _ (K.map f) (L.map f)
    (β.naturality f).symm).comm₃).symm

/-- The first square of the morphism of short exact sequences: compatibility with the inclusions. -/
private theorem inr_comp_eq {cL : Cocone L} (hL : IsColimit cL) {Z X : CochainComplex A ℤ}
    {ι : ∀ j, mappingCone (β.app j) ⟶ Z} (f : cL.pt ⟶ Z)
    (hf : ∀ j, cL.ι.app j ≫ f = mappingCone.inr (β.app j) ≫ ι j) {u : cL.pt ⟶ L'}
    {a : ∀ j, K.obj j ⟶ X} {φ : X ⟶ L'}
    (k : ∀ j, Homotopy (β.app j ≫ cL.ι.app j ≫ u) (a j ≫ φ)) (v : Z ⟶ mappingCone φ)
    (hv : ∀ j, ι j ≫ v = mappingCone.mapOfHomotopy (k j)) :
    u ≫ mappingCone.inr φ = f ≫ v :=
  hL.hom_ext fun j ↦ by
    rw [reassoc_of% hf j, hv, mappingCone.triangleMapOfHomotopy_comm₂, Category.assoc]

/-- The second square: compatibility with the projections to the shifts. -/
private theorem comp_triangle_mor₃_eq {cC : Cocone (mappingConeFunctor β)} (hC : IsColimit cC)
    {X : CochainComplex A ℤ} {a : ∀ j, K.obj j ⟶ X} (g : cC.pt ⟶ X⟦(1 : ℤ)⟧)
    (hg : ∀ j, (show mappingCone (β.app j) ⟶ cC.pt from cC.ι.app j) ≫ g =
      (mappingCone.triangle (β.app j)).mor₃ ≫ (a j)⟦(1 : ℤ)⟧')
    {c : ∀ j, L.obj j ⟶ L'} {φ : X ⟶ L'} (k : ∀ j, Homotopy (β.app j ≫ c j) (a j ≫ φ))
    (v : cC.pt ⟶ mappingCone φ) (hv : ∀ j, cC.ι.app j ≫ v = mappingCone.mapOfHomotopy (k j)) :
    v ≫ (show mappingCone φ ⟶ X⟦(1 : ℤ)⟧ from (mappingCone.triangle φ).mor₃) = g :=
  hC.hom_ext fun j ↦
    (Category.assoc (cC.ι.app j) v _).symm.trans ((congrArg (· ≫ _) (hv j)).trans
      ((mappingCone.triangleMapOfHomotopy_comm₃ (k j)).trans (hg j).symm))

/-- **The colimit of the mapping cones is the mapping cone of the limit morphism, up to
quasi-isomorphism.**  Let `K' = colim K` and let `colim L ⟶ L'` be a quasi-isomorphism.  If
`φ : K' ⟶ L'` is compatible with `β : K ⟶ L` up to a compatible system of homotopies, then the
induced morphism `colim cone(βⱼ) ⟶ cone(φ)` is a quasi-isomorphism: it is the middle term of a
morphism from the colimit of the short exact sequences `0 ⟶ Lⱼ ⟶ cone(βⱼ) ⟶ Kⱼ[1] ⟶ 0` to
`0 ⟶ L' ⟶ cone(φ) ⟶ K'[1] ⟶ 0`. -/
theorem quasiIso_of_isColimit_mappingConeFunctor [HasColimitsOfShape J A]
    [HasExactColimitsOfShape J (CochainComplex A ℤ)]
    {cK : Cocone K} (hK : IsColimit cK) {cL : Cocone L} (hL : IsColimit cL)
    {cC : Cocone (mappingConeFunctor β)} (hC : IsColimit cC) (u : cL.pt ⟶ L') [QuasiIso u]
    {φ : cK.pt ⟶ L'} (k : ∀ j, Homotopy (β.app j ≫ cL.ι.app j ≫ u) (cK.ι.app j ≫ φ))
    (v : cC.pt ⟶ mappingCone φ) (hv : ∀ j, cC.ι.app j ≫ v = mappingCone.mapOfHomotopy (k j)) :
    QuasiIso v := by
  let S : ShortComplex (J ⥤ CochainComplex A ℤ) :=
    .mk (mappingConeFunctorInr β) (mappingConeFunctorδ β) (by
      ext1; ext1 j; exact mappingCone.inr_triangleδ (β.app j))
  let f : cL.pt ⟶ cC.pt := hL.desc ((Cocone.precompose (mappingConeFunctorInr β)).obj cC)
  let g : cC.pt ⟶ cK.pt⟦(1 : ℤ)⟧ := hC.desc ((Cocone.precompose (mappingConeFunctorδ β)).obj
    ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (1 : ℤ)).mapCocone cK))
  let ι (j : J) : mappingCone (β.app j) ⟶ cC.pt := cC.ι.app j
  have hv' (j : J) : ι j ≫ v = mappingCone.mapOfHomotopy (k j) := hv j
  have hf (j : J) : cL.ι.app j ≫ f = mappingCone.inr (β.app j) ≫ ι j := hL.fac _ j
  have hg (j : J) : ι j ≫ g =
      (mappingCone.triangle (β.app j)).mor₃ ≫ (cK.ι.app j)⟦(1 : ℤ)⟧' := hC.fac _ j
  have hS := colim.shortExact_mapShortComplex (S := S)
    (fun j ↦ shortExact_triangleRotateShortComplex (β.app j)) hL hC
    (isColimitOfPreserves (CategoryTheory.shiftFunctor (CochainComplex A ℤ) (1 : ℤ)) hK) f g hf hg
  have h₁₂ : u ≫ mappingCone.inr φ = f ≫ v := inr_comp_eq β hL f hf k v hv
  have h₂₃ := comp_triangle_mor₃_eq β hC g hg k v hv
  let ψ : colim.mapShortComplex S hL cC
      ((CategoryTheory.shiftFunctor (CochainComplex A ℤ) (1 : ℤ)).mapCocone cK) f g hf hg ⟶
        mappingCone.triangleRotateShortComplex φ :=
    { τ₁ := u
      τ₂ := v
      τ₃ := 𝟙 _
      comm₁₂ := h₁₂
      comm₂₃ := h₂₃.trans (Category.comp_id g).symm }
  have : QuasiIso ψ.τ₁ := ‹QuasiIso u›
  have : QuasiIso ψ.τ₃ := inferInstanceAs (QuasiIso (𝟙 _))
  exact DCAG.TotalComplexQuasiIso.quasiIso_τ₂ ψ hS
    (shortExact_triangleRotateShortComplex φ)

end CochainComplex
