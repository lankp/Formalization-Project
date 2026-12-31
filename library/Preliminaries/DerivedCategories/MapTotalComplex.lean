/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MapTotalComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.TotalComplex
public import Preliminaries.Tags.StacksAttribute

/-!
# Additive functors and the total complex of a double complex

Let `G : C ⥤ D` be an additive functor and `K` a double complex in `C`. If the total complexes
exist, then there is a morphism `Tot(G(K)) ⟶ G(Tot(K))`.

## Main definitions

* `HomologicalComplex₂.TotalMap.mapBicomplex`: the double complex `G(K)`.
* `HomologicalComplex₂.TotalMap.totalMap`: the morphism `Tot(G(K)) ⟶ G(Tot(K))`.
* `HomologicalComplex₂.TotalMap.totalIso`: this morphism as an isomorphism, if `G` preserves the
  coproducts that define the terms of the total complex.
* `HomologicalComplex₂.TotalMap.totalIsoOfIsIso`: the same, if the morphism is an isomorphism in
  each degree.

## Main results

* `HomologicalComplex₂.TotalMap.isIso_totalMapf_of_isColimit`,
  `HomologicalComplex₂.TotalMap.isIso_totalMapf`: the morphism is an isomorphism in degree `n` if
  `G` preserves the coproduct that defines the term of the total complex in degree `n`.
* `HomologicalComplex₂.TotalMap.totalMap_naturality`,
  `HomologicalComplex₂.TotalMap.totalIso_naturality`: naturality in the double complex.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex₂.TotalMap

universe v v' u u' i₁ i₂ i₁₂

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
  [Preadditive C] [Preadditive D]
  {I₁ : Type i₁} {I₂ : Type i₂} {I₁₂ : Type i₁₂}
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂} {c₁₂ : ComplexShape I₁₂}
  [TotalComplexShape c₁ c₂ c₁₂] [DecidableEq I₁₂]
  (G : C ⥤ D) [G.Additive] (K : HomologicalComplex₂ C c₁ c₂)

/-- The double complex `G(K)`. -/
abbrev mapBicomplex : HomologicalComplex₂ D c₁ c₂ :=
  ((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K

variable [K.HasTotal c₁₂]
  [HomologicalComplex₂.HasTotal
    (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj K) c₁₂]

/-- The morphism `Tot(G(K))ⁿ ⟶ G(Tot(K)ⁿ)` that is `G` of the inclusion on each summand. -/
def totalMapf (n : I₁₂) :
    ((mapBicomplex G K).total c₁₂).X n ⟶ G.obj ((K.total c₁₂).X n) :=
  (mapBicomplex G K).totalDesc (fun i₁ i₂ h ↦ G.map (K.ιTotal c₁₂ i₁ i₂ n h))

/-- On the summand of bidegree `(i₁, i₂)` the morphism `totalMapf` is `G` of the inclusion. -/
@[reassoc]
lemma ι_totalMapf (n : I₁₂) (i₁ : I₁) (i₂ : I₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    (mapBicomplex G K).ιTotal c₁₂ i₁ i₂ n h ≫ totalMapf G K n =
      G.map (K.ιTotal c₁₂ i₁ i₂ n h) := by
  simp [totalMapf]

/-- The lemma `ι_totalMapf` for the inclusions `ιTotalOrZero`. -/
lemma ιOrZero_totalMapf (n : I₁₂) (i₁ : I₁) (i₂ : I₂) :
    (mapBicomplex G K).ιTotalOrZero c₁₂ i₁ i₂ n ≫ totalMapf G K n =
      G.map (K.ιTotalOrZero c₁₂ i₁ i₂ n) := by
  by_cases h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n
  · rw [HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq _ _ _ _ _ h, ι_totalMapf]
  · rw [HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.ιTotalOrZero_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]

/-- The morphism `totalMapf` commutes with the first differential. -/
lemma d₁_totalMapf (i₁ : I₁) (i₂ : I₂) (n : I₁₂) :
    (mapBicomplex G K).d₁ c₁₂ i₁ i₂ n ≫ totalMapf G K n = G.map (K.d₁ c₁₂ i₁ i₂ n) := by
  by_cases h : c₁.Rel i₁ (c₁.next i₁)
  · rw [HomologicalComplex₂.d₁_eq' _ _ h, HomologicalComplex₂.d₁_eq' _ _ h,
      Units.smul_def, Units.smul_def, G.map_zsmul, Linear.smul_comp]
    congr 1
    simp only [Category.assoc, ιOrZero_totalMapf, G.map_comp, Functor.mapHomologicalComplex_obj_d,
      Functor.mapHomologicalComplex_map_f]
  · rw [HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]

/-- The morphism `totalMapf` commutes with the second differential. -/
lemma d₂_totalMapf (i₁ : I₁) (i₂ : I₂) (n : I₁₂) :
    (mapBicomplex G K).d₂ c₁₂ i₁ i₂ n ≫ totalMapf G K n = G.map (K.d₂ c₁₂ i₁ i₂ n) := by
  by_cases h : c₂.Rel i₂ (c₂.next i₂)
  · rw [HomologicalComplex₂.d₂_eq' _ _ _ h, HomologicalComplex₂.d₂_eq' _ _ _ h,
      Units.smul_def, Units.smul_def, G.map_zsmul, Linear.smul_comp]
    congr 1
    have hd : ((mapBicomplex G K).X i₁).d i₂ (c₂.next i₂) =
        G.map ((K.X i₁).d i₂ (c₂.next i₂)) := rfl
    rw [Category.assoc, ιOrZero_totalMapf, G.map_comp, hd]
  · rw [HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h,
      HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ h, zero_comp, G.map_zero]

/-- The morphism `totalMapf` commutes with the differentials of the total complexes. -/
lemma d_totalMapf (n n' : I₁₂) :
    ((mapBicomplex G K).total c₁₂).d n n' ≫ totalMapf G K n' =
      totalMapf G K n ≫ G.map ((K.total c₁₂).d n n') := by
  refine HomologicalComplex₂.total.hom_ext c₁₂ (fun i₁ i₂ h ↦ ?_)
  rw [← Category.assoc, ← Category.assoc, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, Preadditive.add_comp, d₁_totalMapf,
    d₂_totalMapf, ι_totalMapf, ← G.map_comp, HomologicalComplex₂.total_d, Preadditive.comp_add,
    HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂, G.map_add]

/-- The morphism of complexes `Tot(G(K)) ⟶ G(Tot(K))`. -/
def totalMap :
    (mapBicomplex G K).total c₁₂ ⟶ (G.mapHomologicalComplex c₁₂).obj (K.total c₁₂) where
  f n := totalMapf G K n
  comm' n n' _ := by
    rw [Functor.mapHomologicalComplex_obj_d]
    exact (d_totalMapf G K n n').symm

/-- If the images under `G` of the inclusions of the summands in `Tot(K)ⁿ` form a coproduct, then
the morphism `Tot(G(K))ⁿ ⟶ G(Tot(K)ⁿ)` is an isomorphism. -/
lemma isIso_totalMapf_of_isColimit (n : I₁₂)
    (hc : IsColimit (Cofan.mk (G.obj ((K.total c₁₂).X n))
      (fun i : ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n}) ↦
        G.map (K.ιTotal c₁₂ i.1.1 i.1.2 n i.2)))) :
    IsIso (totalMapf (c₁₂ := c₁₂) G K n) := by
  refine ⟨Cofan.IsColimit.desc hc fun i ↦ (mapBicomplex G K).ιTotal c₁₂ i.1.1 i.1.2 n i.2,
    ?_, ?_⟩
  · refine HomologicalComplex₂.total.hom_ext c₁₂ (fun i₁ i₂ h ↦ ?_)
    rw [Category.comp_id, ι_totalMapf_assoc]
    exact Cofan.IsColimit.fac hc _ ⟨(i₁, i₂), h⟩
  · refine Cofan.IsColimit.hom_ext hc _ _ (fun i ↦ ?_)
    rw [Cofan.IsColimit.fac_assoc]
    exact (ι_totalMapf G K n _ _ i.2).trans (Category.comp_id _).symm

/-- If `G` preserves the coproducts indexed by the bidegrees of total degree `n`, then the morphism
`Tot(G(K))ⁿ ⟶ G(Tot(K)ⁿ)` is an isomorphism. -/
lemma isIso_totalMapf (n : I₁₂)
    [PreservesColimitsOfShape (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G] :
    IsIso (totalMapf (c₁₂ := c₁₂) G K n) :=
  isIso_totalMapf_of_isColimit G K n
    (Cofan.isColimitMapCoconeEquiv G _ _
      (isColimitOfPreserves G
        (K.toGradedObject.isColimitCofanMapObj (ComplexShape.π c₁ c₂ c₁₂) n)))

/-- The isomorphism `Tot(G(K)) ≅ G(Tot(K))` given by `totalMap`, if this is an isomorphism in each
degree. -/
def totalIsoOfIsIso (h : ∀ n, IsIso (totalMapf (c₁₂ := c₁₂) G K n)) :
    (mapBicomplex G K).total c₁₂ ≅ (G.mapHomologicalComplex c₁₂).obj (K.total c₁₂) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ @asIso _ _ _ _ (totalMapf (c₁₂ := c₁₂) G K n) (h n))
    (fun n n' _ ↦ (totalMap G K).comm n n')

/-- The isomorphism `Tot(G(K)) ≅ G(Tot(K))` for an additive functor that preserves the coproducts of
the terms of each total degree. -/
def totalIso
    [∀ n : I₁₂, PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G] :
    (mapBicomplex G K).total c₁₂ ≅ (G.mapHomologicalComplex c₁₂).obj (K.total c₁₂) :=
  totalIsoOfIsIso G K (fun n ↦ isIso_totalMapf G K n)

/-- The forward direction of `totalIso` is `totalMap`. -/
theorem totalIso_hom_eq_totalMap
    [∀ n : I₁₂, PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G] :
    (totalIso (c₁₂ := c₁₂) G K).hom = totalMap G K := rfl

/-- A summand inclusion followed by the map induced by a morphism of bicomplexes
`φ : G(K) ⟶ G'(L)` and then by `totalMapf` is `φ` followed by `G'` applied to the inclusion. -/
private lemma ιTotal_total_map_totalMapf {G' : C ⥤ D} [G'.Additive]
    {K₁ L : HomologicalComplex₂ C c₁ c₂} [L.HasTotal c₁₂] [(mapBicomplex G K₁).HasTotal c₁₂]
    [(mapBicomplex G' L).HasTotal c₁₂]
    (φ : mapBicomplex G K₁ ⟶ mapBicomplex G' L) (n : I₁₂) (i₁ : I₁) (i₂ : I₂)
    (h : ComplexShape.π c₁ c₂ c₁₂ (i₁, i₂) = n) :
    (mapBicomplex G K₁).ιTotal c₁₂ i₁ i₂ n h ≫
      (HomologicalComplex₂.total.map φ c₁₂).f n ≫ totalMapf G' L n =
    (φ.f i₁).f i₂ ≫ G'.map (L.ιTotal c₁₂ i₁ i₂ n h) := by
  rw [← Category.assoc, HomologicalComplex₂.ιTotal_map, Category.assoc, ι_totalMapf]

/-- The comparison morphism is natural in the bicomplex. -/
theorem totalMap_naturality
    {L : HomologicalComplex₂ C c₁ c₂} [L.HasTotal c₁₂]
    [HomologicalComplex₂.HasTotal
      (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).obj L) c₁₂]
    (f : K ⟶ L) :
    HomologicalComplex₂.total.map
        (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map f) c₁₂ ≫
      totalMap G L = totalMap G K ≫
        (G.mapHomologicalComplex c₁₂).map (HomologicalComplex₂.total.map f c₁₂) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply HomologicalComplex₂.total.hom_ext c₁₂
  intro i₁ i₂ h
  refine (ιTotal_total_map_totalMapf G _ n i₁ i₂ h).trans ?_
  refine Eq.trans ?_ (ι_totalMapf_assoc G K n i₁ i₂ h _).symm
  simp only [Functor.mapHomologicalComplex_map_f, ← G.map_comp, HomologicalComplex₂.ιTotal_map]

/-- The totalization comparison isomorphism is natural in the bicomplex. -/
lemma totalIso_naturality
    [∀ n : I₁₂, PreservesColimitsOfShape
      (Discrete ↥(ComplexShape.π c₁ c₂ c₁₂ ⁻¹' {n})) G]
    {L : HomologicalComplex₂ C c₁ c₂} [L.HasTotal c₁₂]
    [(mapBicomplex G L).HasTotal c₁₂] (f : K ⟶ L) :
    (totalIso G K).hom ≫ (G.mapHomologicalComplex c₁₂).map
        (HomologicalComplex₂.total.map f c₁₂) =
      HomologicalComplex₂.total.map
        (((G.mapHomologicalComplex c₂).mapHomologicalComplex c₁).map f) c₁₂ ≫
          (totalIso G L).hom :=
  (totalMap_naturality G K f).symm

end HomologicalComplex₂.TotalMap
