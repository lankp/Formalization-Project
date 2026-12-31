/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FactorizationToRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.FlatRelations
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackFactorizationSheaf

/-!
# The relation of a factorization

A factorization of `n` sections through a free module of rank `l`, with coefficients `aᵢ`,
generators `tₖ` and matrix `B`, determines the relation between the sections `∑ₖ Bₖᵢ • tₖ` with
coefficients `aᵢ`.

## Main definitions

* `DCAG.Sheaves.RelationSheaf.factorizationToRelation`: this morphism from the sheaf of
  factorizations to the sheaf of relations.

## Main results

* `DCAG.Sheaves.ToposPullback.factorizationSheafComparison_comp_factorizationToRelation`: the
  morphism commutes with inverse images.

## References

* [Stacks Project, Tag 08FC](https://stacks.math.columbia.edu/tag/08FC)
* [Stacks Project, Tag 05VD](https://stacks.math.columbia.edu/tag/05VD)
* [Stacks Project, Tag 03D2](https://stacks.math.columbia.edu/tag/03D2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Sheaf

universe w v u

namespace DCAG.Sheaves.RelationSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget RingCat.{w})] [J.HasSheafCompose (forget AddCommGrpCat.{w})]
  (R : Sheaf J RingCat.{w}) (M : SheafOfModules.{w} R) (n l : ℕ)

/-- The morphism of ambient products underlying `factorizationToRelation`: a factorization is
sent to the pair consisting of its coefficients and of the elements `∑ₖ Bₖᵢ • tₖ` it exhibits. -/
def factorizationToRelationAmbient :
    factorizationAmbient R M n l ⟶ relationAmbient R M n :=
  Limits.prod.lift (Limits.Pi.lift (factorizationCoeff R M n l))
    (Limits.Pi.lift (factorizationElt R M n l))

/-- The `i`-th coefficient of the relation a factorization factors is the `i`-th coefficient of
the factorization. -/
lemma factorizationToRelationAmbient_comp_relationCoeff (i : Fin n) :
    factorizationToRelationAmbient R M n l ≫ relationCoeff R M n i =
      factorizationCoeff R M n l i := by
  simp [factorizationToRelationAmbient, relationCoeff]

/-- The `i`-th element of the relation a factorization factors is `∑ₖ Bₖᵢ • tₖ`. -/
lemma factorizationToRelationAmbient_comp_relationElt (i : Fin n) :
    factorizationToRelationAmbient R M n l ≫ relationElt R M n i =
      factorizationElt R M n l i := by
  simp [factorizationToRelationAmbient, relationElt]

/-- The `i`-th summand of the relation of a factorization, on the sections of the sheaf of
factorizations. -/
private lemma factorizationIota_comp_toRelationAmbient_comp_smul (i : Fin n) :
    (factorizationIota R M n l ≫ factorizationToRelationAmbient R M n l) ≫
        (relationCoeff R M n i • relationElt R M n i) =
      (factorizationIota R M n l ≫ factorizationCoeff R M n l i) •
        ∑ k : Fin l, (factorizationIota R M n l ≫ factorizationMatrix R M n l k i) •
          (factorizationIota R M n l ≫ factorizationGen R M n l k) := by
  rw [comp_hom_smul, Category.assoc, Category.assoc,
    factorizationToRelationAmbient_comp_relationCoeff,
    factorizationToRelationAmbient_comp_relationElt]
  refine congrArg (fun x : factorizationSheaf R M n l ⟶ moduleSheaf R M =>
    (factorizationIota R M n l ≫ factorizationCoeff R M n l i) • x) ?_
  refine (comp_hom_sum Finset.univ (factorizationIota R M n l)
    (fun k : Fin l => factorizationMatrix R M n l k i • factorizationGen R M n l k)).trans ?_
  exact Finset.sum_congr rfl fun k _ => comp_hom_smul _ _ _

variable (hc : ∀ (X : Cᵒᵖ) (x y : (sectionsFunctor J X).obj (ringSheaf R)), x * y = y * x)

include hc in
/-- The sections of a factorization satisfy its relation. -/
theorem factorizationIota_comp_toRelationAmbient_comp_relationContract :
    (factorizationIota R M n l ≫ factorizationToRelationAmbient R M n l) ≫
        relationContract R M n = 0 := by
  refine (comp_hom_sum Finset.univ (factorizationIota R M n l ≫
    factorizationToRelationAmbient R M n l)
    (fun i : Fin n => relationCoeff R M n i • relationElt R M n i)).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
    factorizationIota_comp_toRelationAmbient_comp_smul R M n l i) ?_
  refine Eq.trans (DCAG.SheafOfModules.sum_sum_mul_smul (hom_mul_comm hc)
    (fun k i => factorizationIota R M n l ≫ factorizationMatrix R M n l k i)
    (fun i => factorizationIota R M n l ≫ factorizationCoeff R M n l i)
    (fun k => factorizationIota R M n l ≫ factorizationGen R M n l k)).symm ?_
  refine Finset.sum_eq_zero fun k _ => ?_
  have hrow : ∑ i : Fin n, (factorizationIota R M n l ≫ factorizationMatrix R M n l k i) *
      (factorizationIota R M n l ≫ factorizationCoeff R M n l i) = 0 := by
    refine Eq.trans ?_ (factorizationIota_comp_factorizationRow R M n l k)
    refine Eq.trans ?_ (comp_hom_ringSum Finset.univ (factorizationIota R M n l)
      (fun i : Fin n => factorizationMatrix R M n l k i * factorizationCoeff R M n l i)).symm
    exact Finset.sum_congr rfl fun i _ => (comp_hom_mul _ _ _).symm
  rw [hrow, zero_smul]

include hc in
/-- Reading a finite-free factorization as the relation it factors, as a morphism of sheaves of
sets. -/
def factorizationToRelation : factorizationSheaf R M n l ⟶ relationSheaf R M n :=
  relationLift R M n (factorizationIota R M n l ≫ factorizationToRelationAmbient R M n l)
    (factorizationIota_comp_toRelationAmbient_comp_relationContract R M n l hc)

/-- The generalized element of `Rⁿ ⨯ Mⁿ` underlying the relation a factorization factors. -/
lemma factorizationToRelation_comp_relationIota :
    factorizationToRelation R M n l hc ≫ relationIota R M n =
      factorizationIota R M n l ≫ factorizationToRelationAmbient R M n l :=
  relationLift_comp_relationIota R M n _ _

end DCAG.Sheaves.RelationSheaf

/-! ## The inverse image of the factorization-to-relation morphism -/

namespace DCAG.Sheaves.ToposPullback

open DCAG.Sheaves.RelationSheaf

universe ww ww' vv uu vv' uu'

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  (J : GrothendieckTopology C) {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww'})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww'})]
  (Φ : Sheaf K (Type ww') ⥤ Sheaf J (Type ww)) [PreservesFiniteProducts Φ]
  (R : Sheaf K RingCat.{ww'}) (M : SheafOfModules.{ww'} R) (n l : ℕ)

/-- The two ambient comparisons intertwine the two factorization-to-relation morphisms of ambient
products. -/
theorem inv_comp_map_toRelationAmbient :
    (factorizationAmbientComparison J Φ R M n l).inv ≫
        Φ.map (factorizationToRelationAmbient R M n l) =
      factorizationToRelationAmbient (pullbackRingSheaf J Φ R)
          (pullbackModuleObj J Φ R M) n l ≫
        (relationAmbientComparison J Φ R M n).inv := by
  refine hom_ext_map_relationAmbient J Φ R M n (fun i => ?_) (fun i => ?_)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (relationAmbientComparison_inv_comp_map_relationCoeff J Φ R M n i))).symm)
    refine (congrArg (_ ≫ ·) ((Φ.map_comp _ _).symm.trans (congrArg Φ.map
      (factorizationToRelationAmbient_comp_relationCoeff R M n l i)))).trans ?_
    exact (factorizationAmbientComparison_inv_comp_map_factorizationCoeff J Φ R M n l i).trans
      (factorizationToRelationAmbient_comp_relationCoeff (pullbackRingSheaf J Φ R)
        (pullbackModuleObj J Φ R M) n l i).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (relationAmbientComparison_inv_comp_map_relationElt J Φ R M n i))).symm)
    refine (congrArg (_ ≫ ·) ((Φ.map_comp _ _).symm.trans (congrArg Φ.map
      (factorizationToRelationAmbient_comp_relationElt R M n l i)))).trans ?_
    exact (inverseImageModuleElt_factorizationElt J Φ R M n l i).trans
      (factorizationToRelationAmbient_comp_relationElt (pullbackRingSheaf J Φ R)
        (pullbackModuleObj J Φ R M) n l i).symm

/-- The `hom` form of `inv_comp_map_toRelationAmbient`. -/
theorem hom_comp_toRelationAmbient :
    (factorizationAmbientComparison J Φ R M n l).hom ≫
        factorizationToRelationAmbient (pullbackRingSheaf J Φ R)
          (pullbackModuleObj J Φ R M) n l =
      Φ.map (factorizationToRelationAmbient R M n l) ≫
        (relationAmbientComparison J Φ R M n).hom := by
  have h := (Iso.inv_comp_eq _).1 (inv_comp_map_toRelationAmbient J Φ R M n l)
  exact ((Iso.eq_comp_inv (relationAmbientComparison J Φ R M n)).1
    (h.trans (Category.assoc _ _ _).symm)).symm

variable (hc : ∀ (Y : Dᵒᵖ) (x y : (sectionsFunctor K Y).obj (ringSheaf R)), x * y = y * x)

include hc in
/-- The inverse image of the factorization-to-relation morphism is the factorization-to-relation
morphism of the inverse images. -/
theorem factorizationSheafComparison_comp_factorizationToRelation
    [PreservesFiniteLimits Φ] :
    factorizationSheafComparison J Φ R M n l ≫
        factorizationToRelation (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n l
          (pullback_sections_mul_comm J Φ hc) =
      Φ.map (factorizationToRelation R M n l hc) ≫
        (relationSheafIsoPullback J Φ R M n).inv := by
  refine (cancel_mono (relationIota (pullbackRingSheaf J Φ R) (pullbackModuleObj J Φ R M) n)).1 ?_
  have h₁ := congrArg (factorizationSheafComparison J Φ R M n l ≫ ·)
    (factorizationToRelation_comp_relationIota (pullbackRingSheaf J Φ R)
      (pullbackModuleObj J Φ R M) n l (pullback_sections_mul_comm J Φ hc))
  have h₂ := congrArg (· ≫ factorizationToRelationAmbient (pullbackRingSheaf J Φ R)
    (pullbackModuleObj J Φ R M) n l)
    (factorizationSheafComparison_comp_factorizationIota J Φ R M n l)
  have h₃ := congrArg (Φ.map (factorizationIota R M n l) ≫ ·)
    (hom_comp_toRelationAmbient J Φ R M n l)
  have h₄ : Φ.map (factorizationIota R M n l) ≫ Φ.map (factorizationToRelationAmbient R M n l) =
      Φ.map (factorizationToRelation R M n l hc) ≫ Φ.map (relationIota R M n) := by
    rw [← Φ.map_comp, ← Φ.map_comp, factorizationToRelation_comp_relationIota]
  have h₅ := congrArg (Φ.map (factorizationToRelation R M n l hc) ≫ ·)
    (relationSheafIsoPullback_inv_comp_relationIota J Φ R M n)
  refine (Category.assoc _ _ _).trans (h₁.trans ((Category.assoc _ _ _).symm.trans (h₂.trans ?_)))
  refine (Category.assoc _ _ _).trans (h₃.trans ((Category.assoc _ _ _).symm.trans ?_))
  refine (congrArg (· ≫ (relationAmbientComparison J Φ R M n).hom) h₄).trans ?_
  exact (Category.assoc _ _ _).trans (h₅.symm.trans (Category.assoc _ _ _).symm)

end DCAG.Sheaves.ToposPullback

end
