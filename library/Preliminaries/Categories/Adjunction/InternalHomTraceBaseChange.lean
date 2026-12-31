/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/InternalHomTraceBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.InternalHomTrace
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.RelativeCupProductBaseChange

/-!
# The trace map and base change

Let `Lf ⊣ Rf : T ⥤ S` and `Lf' ⊣ Rf' : T' ⥤ S'` be adjunctions and let `Lg : S ⥤ S'` and
`Lg' : T ⥤ T'` form a commutative square with `Lf` and `Lf'`. Let the four categories have tensor
products and internal Homs, with compatible comparisons of the tensor products. Let `ε : Rf Z ⟶ K`,
`α : Lg' Z ⟶ Z'` and `ε' : Rf' Z' ⟶ Lg K` be such that the base change map at `Z` followed by
`Rf' α` and `ε'` is `Lg ε`. Then `Lg` of the trace map `Rf H(M, Z) ⟶ H(Rf M, K)` corresponds to the
trace map `Rf' H(Lg' M, Z') ⟶ H(Rf' Lg' M, Lg K)` through the base change maps and the pullback maps
of internal Homs.

## Main definitions

* `CategoryTheory.InternalHomTrace.internalHomPrecompIso`: the isomorphism `H(Q, -) ≅ H(P, -)` of an
  isomorphism `P ≅ Q`

## Main results

* `CategoryTheory.InternalHomTrace.pushforwardTrace_baseChange`: the trace map is compatible with
  base change
* `CategoryTheory.InternalHomTrace.bijective_comp_of_isIso_map`: composition with a morphism that a
  right adjoint inverts is bijective on the morphisms out of the image of the left adjoint

## References

* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
-/

@[expose] public noncomputable section

namespace CategoryTheory.InternalHomTrace

open Opposite DCAG.Cohomology.RelativeCupProductOnRingedTopoi
open scoped CategoryTheory.Prod

section Precomp

variable {S' : Type*} [Category S'] (TS' : S' ⥤ S' ⥤ S') (HS' : S'ᵒᵖ ⥤ S' ⥤ S')
  (adjS' : ∀ P : S', TS'.flip.obj P ⊣ HS'.obj (op P))

/-- Precomposition on internal Homs along an isomorphism, `H(Q, -) ≅ H(P, -)` for `P ≅ Q`: the
conjugate of `- ⊗ P ≅ - ⊗ Q`. -/
def internalHomPrecompIso {P Q : S'} (b : P ≅ Q) :
    HS'.obj (op Q) ≅ HS'.obj (op P) :=
  conjugateIsoEquiv (adjS' Q) (adjS' P)
    (NatIso.ofComponents (fun N ↦ (TS'.obj N).mapIso b) fun u ↦ by simp)

/-- The adjunct of a map followed by `internalHomPrecompIso` is the adjunct of the map,
precomposed with `N ⊗ b`. -/
theorem homEquiv_symm_comp_internalHomPrecompIso {P Q : S'} (b : P ≅ Q) {N W : S'}
    (x : N ⟶ (HS'.obj (op Q)).obj W) :
    ((adjS' P).homEquiv N W).symm (x ≫ (internalHomPrecompIso TS' HS' adjS' b).hom.app W) =
      (TS'.obj N).map b.hom ≫ ((adjS' Q).homEquiv N W).symm x := by
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
    Category.assoc, internalHomPrecompIso, conjugateIsoEquiv_apply_hom, conjugateEquiv_counit]
  simp only [Functor.flip_obj_obj, Functor.flip_obj_map, NatIso.ofComponents_hom_app,
    Functor.mapIso_hom]
  rw [NatTrans.naturality_assoc]

end Precomp

section Square

variable {S T S' T' : Type*} [Category S] [Category T] [Category S'] [Category T']
  {Lf : S ⥤ T} {Rf : T ⥤ S} {Lf' : S' ⥤ T'} {Rf' : T' ⥤ S'}
  {Lg : S ⥤ S'} {Lg' : T ⥤ T'} {Lc : S ⥤ T'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  (TS : S ⥤ S ⥤ S) (TT : T ⥤ T ⥤ T) (TS' : S' ⥤ S' ⥤ S') (TT' : T' ⥤ T' ⥤ T')
  (αf : Functor.uncurry.obj TS ⋙ Lf ⟶ Lf.prod Lf ⋙ Functor.uncurry.obj TT)
  (αf' : Functor.uncurry.obj TS' ⋙ Lf' ⟶ Lf'.prod Lf' ⋙ Functor.uncurry.obj TT')
  (μg : Functor.uncurry.obj TS ⋙ Lg ≅ Lg.prod Lg ⋙ Functor.uncurry.obj TS')
  (μg' : Functor.uncurry.obj TT ⋙ Lg' ≅ Lg'.prod Lg' ⋙ Functor.uncurry.obj TT')
  (HS : Sᵒᵖ ⥤ S ⥤ S) (HT : Tᵒᵖ ⥤ T ⥤ T) (HS' : S'ᵒᵖ ⥤ S' ⥤ S') (HT' : T'ᵒᵖ ⥤ T' ⥤ T')
  (adjS : ∀ P : S, TS.flip.obj P ⊣ HS.obj (op P))
  (adjT : ∀ P : T, TT.flip.obj P ⊣ HT.obj (op P))
  (adjS' : ∀ P : S', TS'.flip.obj P ⊣ HS'.obj (op P))
  (adjT' : ∀ P : T', TT'.flip.obj P ⊣ HT'.obj (op P))

/-- The transpose of the pullback map of internal Homs. -/
private theorem map_pullbackHomMap_comp_counit (M Z : T) :
    (TT'.map (PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z)).app
        (Lg'.obj M) ≫ (adjT' (Lg'.obj M)).counit.app (Lg'.obj Z) =
      μg'.inv.app ((HT.obj (op M)).obj Z, M) ≫ Lg'.map ((adjT M).counit.app Z) := by
  have e := ((adjT' (Lg'.obj M)).homEquiv_counit (X := Lg'.obj ((HT.obj (op M)).obj Z))
    (Y := Lg'.obj Z) (g := PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z))
  rw [← Functor.flip_obj_map, ← e]
  unfold PullbackInternalHom.pullbackHomMap
  exact Equiv.symm_apply_apply _ _

/-- The transpose of the trace map, evaluated. -/
private theorem map_pushforwardTrace_comp_counit (M Z : T) {K : S} (ε : Rf.obj Z ⟶ K) :
    (TS.map (pushforwardTrace adjf TT TS αf HT HS adjT adjS M ε)).app (Rf.obj M) ≫
      (adjS (Rf.obj M)).counit.app K =
      adjunctionCupProduct adjf (Functor.uncurry.obj TS) (Functor.uncurry.obj TT) αf
        ((HT.obj (op M)).obj Z) M ≫ Rf.map ((adjT M).counit.app Z) ≫ ε := by
  have e := homEquiv_symm_comp_pushforwardTrace adjf TT TS αf HT HS adjT adjS M ε
    (𝟙 (Rf.obj ((HT.obj (op M)).obj Z)))
  rw [Category.id_comp, Adjunction.homEquiv_counit] at e
  simpa using e

/-- The cup product under base change, solved for the inverse of `μ_g`. -/
private theorem adjunctionCupProduct_baseChange (M Z : T)
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef
      (Functor.uncurry.obj TS) (Functor.uncurry.obj TS') (Functor.uncurry.obj TT)
      (Functor.uncurry.obj TT') αf αf' μg.hom μg'.hom
      (Rf.obj ((HT.obj (op M)).obj Z)) (Rf.obj M)) :
    (TS'.map (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef
        ((HT.obj (op M)).obj Z))).app (Lg.obj (Rf.obj M)) ≫
      (TS'.obj (Rf'.obj (Lg'.obj ((HT.obj (op M)).obj Z)))).map
        (DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef M) ≫
      adjunctionCupProduct adjf' (Functor.uncurry.obj TS') (Functor.uncurry.obj TT') αf'
        (Lg'.obj ((HT.obj (op M)).obj Z)) (Lg'.obj M) =
      μg.inv.app (Rf.obj ((HT.obj (op M)).obj Z), Rf.obj M) ≫
        Lg.map (adjunctionCupProduct adjf (Functor.uncurry.obj TS) (Functor.uncurry.obj TT) αf
          ((HT.obj (op M)).obj Z) M) ≫
        DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef
          ((TT.obj ((HT.obj (op M)).obj Z)).obj M) ≫
        Rf'.map (μg'.hom.app ((HT.obj (op M)).obj Z, M)) := by
  have h0H9A := adjunctionCupProduct_baseChange_square adjf adjf' eg ef
    (Functor.uncurry.obj TS) (Functor.uncurry.obj TS') (Functor.uncurry.obj TT)
    (Functor.uncurry.obj TT') αf αf' μg.hom μg'.hom ((HT.obj (op M)).obj Z) M hsq
  simp only [Functor.uncurry_obj_map, Functor.uncurry_obj_obj, Category.assoc] at h0H9A
  rw [← cancel_epi (μg.hom.app (Rf.obj ((HT.obj (op M)).obj Z), Rf.obj M)),
    Iso.hom_inv_id_app_assoc]
  exact h0H9A

/-- The cup product with the pullback map of internal Homs followed by `H(Lg' M, α)` and the
evaluation. -/
private theorem map_comp_adjunctionCupProduct_comp_counit (M Z : T) {Z' : T'}
    (α : Lg'.obj Z ⟶ Z') :
    (TS'.map (Rf'.map (PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z ≫
        (HT'.obj (op (Lg'.obj M))).map α))).app (Rf'.obj (Lg'.obj M)) ≫
      adjunctionCupProduct adjf' (Functor.uncurry.obj TS') (Functor.uncurry.obj TT') αf'
        ((HT'.obj (op (Lg'.obj M))).obj Z') (Lg'.obj M) ≫
      Rf'.map ((adjT' (Lg'.obj M)).counit.app Z') =
    adjunctionCupProduct adjf' (Functor.uncurry.obj TS') (Functor.uncurry.obj TT') αf'
        (Lg'.obj ((HT.obj (op M)).obj Z)) (Lg'.obj M) ≫
      Rf'.map (μg'.inv.app ((HT.obj (op M)).obj Z, M) ≫ Lg'.map ((adjT M).counit.app Z) ≫ α) := by
  have hcup := adjunctionCupProduct_natural adjf' (Functor.uncurry.obj TS')
    (Functor.uncurry.obj TT') αf'
    (PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z ≫
      (HT'.obj (op (Lg'.obj M))).map α) (𝟙 (Lg'.obj M))
  simp only [Functor.uncurry_obj_map, Functor.uncurry_obj_obj, CategoryTheory.Functor.map_id,
    Category.comp_id] at hcup
  have hev := (adjT' (Lg'.obj M)).counit.naturality α
  simp only [Functor.comp_map, Functor.flip_obj_map, Functor.id_map] at hev
  have hρ' := map_pullbackHomMap_comp_counit TT TT' μg' HT HT' adjT adjT' M Z
  have hX : Rf'.map ((TT'.map (PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z ≫
        (HT'.obj (op (Lg'.obj M))).map α)).app (Lg'.obj M)) ≫
      Rf'.map ((adjT' (Lg'.obj M)).counit.app Z') =
      Rf'.map (μg'.inv.app ((HT.obj (op M)).obj Z, M) ≫ Lg'.map ((adjT M).counit.app Z) ≫ α) := by
    rw [← Functor.map_comp]
    congr 1
    rw [Functor.map_comp TT', NatTrans.comp_app, Category.assoc, hev, reassoc_of% hρ']
  rw [reassoc_of% hcup, hX]

/-- Suppose that the base change map at `Z` followed by `Rf' α` and `ε'` is `Lg ε`. The composite of
the base change map at `H(M, Z)`, of `Rf'` of the pullback map of internal Homs, of
`Rf' H(Lg' M, α)`, of the trace map of `ε'` and of the composition with the base change map at `M`
is `Lg` of the trace map of `ε` followed by the pullback map of internal Homs along `Lg`. -/
theorem pushforwardTrace_baseChange (M Z : T) {K : S} {Z' : T'} (ε : Rf.obj Z ⟶ K)
    (α : Lg'.obj Z ⟶ Z') (ε' : Rf'.obj Z' ⟶ Lg.obj K)
    (hL : DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef Z ≫ Rf'.map α ≫ ε' = Lg.map ε)
    (b : Lg.obj (Rf.obj M) ≅ Rf'.obj (Lg'.obj M))
    (hb : b.hom = DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef M)
    (hsq : DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef
      (Functor.uncurry.obj TS) (Functor.uncurry.obj TS') (Functor.uncurry.obj TT)
      (Functor.uncurry.obj TT') αf αf' μg.hom μg'.hom
      (Rf.obj ((HT.obj (op M)).obj Z)) (Rf.obj M)) :
    DCAG.CategoryTheory.BaseChange.map adjf adjf' eg ef ((HT.obj (op M)).obj Z) ≫
        Rf'.map (PullbackInternalHom.pullbackHomMap TT TT' μg' HT HT' adjT adjT' M Z) ≫
        Rf'.map ((HT'.obj (op (Lg'.obj M))).map α) ≫
        pushforwardTrace adjf' TT' TS' αf' HT' HS' adjT' adjS' (Lg'.obj M) ε' ≫
        (internalHomPrecompIso TS' HS' adjS' b).hom.app (Lg.obj K) =
      Lg.map (pushforwardTrace adjf TT TS αf HT HS adjT adjS M ε) ≫
        PullbackInternalHom.pullbackHomMap TS TS' μg HS HS' adjS adjS' (Rf.obj M) K := by
  have hρ : ((adjS' (Lg.obj (Rf.obj M))).homEquiv _ _).symm
      (PullbackInternalHom.pullbackHomMap TS TS' μg HS HS' adjS adjS' (Rf.obj M) K) =
      μg.inv.app ((HS.obj (op (Rf.obj M))).obj K, Rf.obj M) ≫
        Lg.map ((adjS (Rf.obj M)).counit.app K) := Equiv.symm_apply_apply _ _
  have htr := map_pushforwardTrace_comp_counit adjf TS TT αf HS HT adjS adjT M Z ε
  have h0 := adjunctionCupProduct_baseChange adjf adjf' eg ef TS TT TS' TT' αf αf' μg μg' HT
    M Z hsq
  have hnat := DCAG.CategoryTheory.BaseChange.map_naturality adjf adjf' eg ef
    ((adjT M).counit.app Z)
  have hR := μg.inv.naturality
    (X := ((HT.obj (op M)).obj Z |> Rf.obj, Rf.obj M))
    (Y := ((HS.obj (op (Rf.obj M))).obj K, Rf.obj M))
    (pushforwardTrace adjf TT TS αf HT HS adjT adjS M ε ×ₘ 𝟙 (Rf.obj M))
  simp only [Functor.comp_obj, Functor.prod_obj, Functor.uncurry_obj_obj, Functor.comp_map,
    Functor.prod_map, Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    at hR
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.flip_obj_obj] at hnat
  have hX := map_comp_adjunctionCupProduct_comp_counit adjf' TT TS' TT' αf' μg' HT HT' adjT adjT'
    M Z α
  rw [← Functor.map_comp_assoc]
  apply ((adjS' (Lg.obj (Rf.obj M))).homEquiv _ _).symm.injective
  simp only [← Category.assoc]
  rw [homEquiv_symm_comp_internalHomPrecompIso, homEquiv_symm_comp_pushforwardTrace,
    Adjunction.homEquiv_naturality_left_symm, hρ, Functor.flip_obj_map, reassoc_of% hR,
    ← Functor.map_comp, htr]
  rw [Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc,
    reassoc_of% hX, hb, reassoc_of% h0, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app_assoc, Functor.map_comp, Functor.map_comp, Functor.map_comp Lg, ← hL,
    reassoc_of% hnat]
  simp only [Category.assoc]

end Square


section Adjunction

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {R : D ⥤ C}

/-- Postcomposition with a morphism inverted by a right adjoint is bijective on morphisms out of
the image of the left adjoint. -/
theorem bijective_comp_of_isIso_map (adj : F ⊣ R) {A B : D} (φ : A ⟶ B) (hφ : IsIso (R.map φ))
    (N : C) : Function.Bijective fun u : F.obj N ⟶ A ↦ u ≫ φ := by
  have key : (fun u : F.obj N ⟶ A ↦ u ≫ φ) =
      (adj.homEquiv N B).symm ∘ (fun v : N ⟶ R.obj A ↦ v ≫ R.map φ) ∘ adj.homEquiv N A := by
    funext u
    simp only [Function.comp_apply, ← Adjunction.homEquiv_naturality_right, Equiv.symm_apply_apply]
  rw [key]
  exact (adj.homEquiv N B).symm.bijective.comp
    ((asIso (R.map φ)).homToEquiv.bijective.comp (adj.homEquiv N A).bijective)

end Adjunction

end CategoryTheory.InternalHomTrace

end
