/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TopDegreeBaseChange/CoproductsFromFiltered.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.Filtered
public import SchemeTheory.LimitsOfSchemes.EilenbergWatts

/-!
# Coproducts as filtered colimits of finite coproducts

A functor that preserves finite coproducts and filtered colimits preserves all coproducts, since a
coproduct is the filtered colimit of its finite subcoproducts.

## Main results

* `preservesColimitsOfShape_discrete`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01FF
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits CoproductsFromFiniteFiltered

namespace DCAG.CoproductsFromFiltered

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : C ⥤ D) {α : Type w} (f : α → C)

section Diagram

variable [HasFiniteCoproducts C]

/-- The inclusion of a summand in the coproduct over a finite subset. -/
noncomputable abbrev subι (s : Finset (Discrete α)) (x : ↥s) :
    f (x : Discrete α).as ⟶ (liftToFinsetObj (Discrete.functor f)).obj s :=
  Sigma.ι (fun y : ↥s ↦ (Discrete.functor f).obj y) x

/-- The morphism from the coproduct over a finite subset to the whole coproduct. -/
noncomputable abbrev totalι [HasCoproduct f] (s : Finset (Discrete α)) :
    (liftToFinsetObj (Discrete.functor f)).obj s ⟶ ∐ f :=
  (finiteSubcoproductsCocone f).ι.app s

/-- The inclusions of a summand are compatible with the enlargement of the finite subset. -/
theorem subι_comp_liftToFinsetObj_map {s s' : Finset (Discrete α)} (h : s ⟶ s') (x : ↥s) :
    subι f s x ≫ (liftToFinsetObj (Discrete.functor f)).map h =
      subι f s' ⟨x.1, h.down.down x.2⟩ := by
  simp [liftToFinsetObj, subι]

/-- The inclusion of a summand in a finite subcoproduct, followed by the morphism to the coproduct,
is the inclusion of the summand. -/
theorem subι_comp_totalι [HasCoproduct f] (s : Finset (Discrete α)) (x : ↥s) :
    subι f s x ≫ totalι f s = Sigma.ι f (x : Discrete α).as := by
  simp only [finiteSubcoproductsCocone_ι_app, subι, totalι]
  exact Sigma.ι_comp_desc _ _

/-- The same statement for a subset with one element. -/
theorem subι_singleton_comp_totalι [HasCoproduct f] (i : α) :
    subι f {Discrete.mk i} ⟨Discrete.mk i, Finset.mem_singleton_self _⟩ ≫
        totalι f {Discrete.mk i} = Sigma.ι f i :=
  subι_comp_totalι f {Discrete.mk i} ⟨Discrete.mk i, Finset.mem_singleton_self _⟩

end Diagram

section Finite

variable [HasFiniteCoproducts C] [PreservesFiniteCoproducts F]

/-- The image of a finite subcoproduct is the coproduct of the images of the summands. -/
noncomputable def isColimitMapFiniteSubcofan (s : Finset (Discrete α)) :
    IsColimit (F.mapCocone (Cofan.mk (∐ fun x : ↥s ↦ (Discrete.functor f).obj x)
      (Sigma.ι fun x : ↥s ↦ (Discrete.functor f).obj x))) :=
  isColimitOfPreserves F (coproductIsCoproduct _)

/-- Two morphisms from the image of a finite subcoproduct are equal if they agree on the summands.
-/
theorem hom_ext_map_finite {s : Finset (Discrete α)} {W : D}
    {a b : F.obj ((liftToFinsetObj (Discrete.functor f)).obj s) ⟶ W}
    (h : ∀ x : ↥s, F.map (subι f s x) ≫ a = F.map (subι f s x) ≫ b) : a = b :=
  (isColimitMapFiniteSubcofan F f s).hom_ext fun x ↦ h x.as

/-- The morphism from the image of a finite subcoproduct given by a cocone. -/
noncomputable def descApp (t : Cocone (Discrete.functor f ⋙ F)) (s : Finset (Discrete α)) :
    F.obj ((liftToFinsetObj (Discrete.functor f)).obj s) ⟶ t.pt :=
  (isColimitMapFiniteSubcofan F f s).desc
    (Cocone.mk t.pt (Discrete.natTrans fun x ↦ t.ι.app (x.as : Discrete α)))

/-- The restriction of this morphism to a summand is the member of the cocone. -/
theorem map_subι_descApp (t : Cocone (Discrete.functor f ⋙ F))
    {s : Finset (Discrete α)} (x : ↥s) :
    F.map (subι f s x) ≫ descApp F f t s = t.ι.app (x : Discrete α) :=
  (isColimitMapFiniteSubcofan F f s).fac _ ⟨x⟩

/-- These morphisms are compatible with the enlargement of the finite subset. -/
theorem map_liftToFinsetObj_map_descApp (t : Cocone (Discrete.functor f ⋙ F))
    {s s' : Finset (Discrete α)} (h : s ⟶ s') :
    F.map ((liftToFinsetObj (Discrete.functor f)).map h) ≫ descApp F f t s' =
      descApp F f t s := by
  refine hom_ext_map_finite F f fun x ↦ ?_
  rw [← Category.assoc, ← F.map_comp, subι_comp_liftToFinsetObj_map, map_subι_descApp,
    map_subι_descApp]

/-- The cocone on the images of the finite subcoproducts given by a cocone on the images of the
summands. -/
noncomputable def descCocone (t : Cocone (Discrete.functor f ⋙ F)) :
    Cocone (liftToFinsetObj (Discrete.functor f) ⋙ F) where
  pt := t.pt
  ι :=
    { app := descApp F f t
      naturality := fun _ _ h ↦
        (map_liftToFinsetObj_map_descApp F f t h).trans (Category.comp_id _).symm }

/-- The members of this cocone. -/
@[simp]
theorem descCocone_ι_app (t : Cocone (Discrete.functor f ⋙ F)) (s : Finset (Discrete α)) :
    (descCocone F f t).ι.app s = descApp F f t s :=
  rfl

end Finite

section Filtered

variable [HasFiniteCoproducts C] [PreservesFiniteCoproducts F] [HasCoproduct f]
  [HasColimitsOfShape (Finset (Discrete α)) C]
  [PreservesColimitsOfShape (Finset (Discrete α)) F]

/-- The image of the coproduct is the colimit of the images of the finite subcoproducts. -/
noncomputable def isColimitMapFinsetCocone :
    IsColimit (F.mapCocone (finiteSubcoproductsCocone f)) :=
  isColimitOfPreserves F (isColimitFiniteSubproductsCocone f)

/-- The morphism from the image of the coproduct given by a cocone on the images of the summands. -/
noncomputable def descTotal (t : Cocone (Discrete.functor f ⋙ F)) : F.obj (∐ f) ⟶ t.pt :=
  (isColimitMapFinsetCocone F f).desc (descCocone F f t)

/-- The restriction of this morphism to a finite subcoproduct. -/
theorem map_totalι_descTotal (t : Cocone (Discrete.functor f ⋙ F)) (s : Finset (Discrete α)) :
    F.map (totalι f s) ≫ descTotal F f t = descApp F f t s :=
  (isColimitMapFinsetCocone F f).fac _ s

/-- The restriction of this morphism to a summand is the member of the cocone. -/
theorem map_sigmaι_descTotal (t : Cocone (Discrete.functor f ⋙ F)) (i : α) :
    F.map (Sigma.ι f i) ≫ descTotal F f t = t.ι.app ⟨i⟩ := by
  rw [← subι_singleton_comp_totalι f i, F.map_comp, Category.assoc, map_totalι_descTotal,
    map_subι_descApp]

/-- The image of the coproduct is the coproduct of the images of the summands. -/
noncomputable def isColimitMapCofan : IsColimit (F.mapCocone (Cofan.mk (∐ f) (Sigma.ι f))) where
  desc t := descTotal F f t
  fac t j := map_sigmaι_descTotal F f t j.as
  uniq t m hm := by
    refine (isColimitMapFinsetCocone F f).uniq (descCocone F f t) m fun s ↦ ?_
    change F.map (totalι f s) ≫ m = descApp F f t s
    refine hom_ext_map_finite F f fun x ↦ ?_
    rw [← Category.assoc, ← F.map_comp, subι_comp_totalι, map_subι_descApp]
    exact hm _

/-- The functor preserves the coproduct of the given family. -/
theorem preservesColimit_discreteFunctor : PreservesColimit (Discrete.functor f) F :=
  preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct f) (isColimitMapCofan F f)

end Filtered

/-- A functor that preserves finite coproducts and the colimits over the finite subsets of `α`
preserves coproducts indexed by `α`. -/
theorem preservesColimitsOfShape_discrete [HasFiniteCoproducts C] [HasCoproducts.{w} C]
    [HasColimitsOfShape (Finset (Discrete α)) C] [PreservesFiniteCoproducts F]
    [PreservesColimitsOfShape (Finset (Discrete α)) F] :
    PreservesColimitsOfShape (Discrete α) F := by
  refine ⟨fun {K} ↦ ?_⟩
  have : PreservesColimit (Discrete.functor (K.obj ∘ Discrete.mk)) F :=
    preservesColimit_discreteFunctor F _
  exact preservesColimit_of_iso_diagram F (Discrete.natIsoFunctor (F := K)).symm

end DCAG.CoproductsFromFiltered
