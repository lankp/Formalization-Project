/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GeometricPointFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import SchemeTheory.EtaleCohomology.NeighborhoodsStalksPoints.Basic
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Preliminaries.SetTheory.FiniteType

/-!
# Stalks on the small étale site

## Main definitions

* `AlgebraicGeometry.geometricPointFiber`: the functor of lifts of a geometric point.
* `AlgebraicGeometry.etaleStalk`: the stalk of a presheaf at a geometric point.

## Main results

* `AlgebraicGeometry.isCofiltered_geometricPointFiber_elements`: étale neighbourhoods form a
  cofiltered category.
* `AlgebraicGeometry.geometricPointFiber_initiallySmall`: this category has a small initial
  subcategory.

## References

* [Stacks Project, Tag 040R](https://stacks.math.columbia.edu/tag/040R)
* [Stacks Project, Tag 04FM](https://stacks.math.columbia.edu/tag/04FM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (s : GeometricPoint S)

/-- The morphisms of the small étale site of `S` are morphisms over `S`. -/
theorem SmallEtale.toScheme_map_comp {U V : SmallEtale B S hS} (f : U ⟶ V) :
    (SmallEtale.toScheme B S hS).map f ≫ B.inclusion.map V.obj.hom =
      B.inclusion.map U.obj.hom := by
  change B.inclusion.map ((SmallEtale.inclusion B S hS).map f).left ≫
    B.inclusion.map V.obj.hom = B.inclusion.map U.obj.hom
  simpa only [SmallEtale.inclusion, ObjectProperty.ι_obj, ← Functor.map_comp] using
    congrArg B.inclusion.map (Over.w ((SmallEtale.inclusion B S hS).map f))

/-- The functor `U ↦ Hom_S(s, U)` from the small étale site of `S` to sets, for a geometric point
`s`. Its elements are the étale neighbourhoods of `s`. -/
@[implicit_reducible, stacks 04FM "the functor `u : U ↦ |U_s̄|`"]
def geometricPointFiber : SmallEtale B S hS ⥤ Type u where
  obj U := {p : s.source ⟶ (SmallEtale.toScheme B S hS).obj U //
    p ≫ B.inclusion.map U.obj.hom = s.hom}
  map {U V} f := ↾ (fun p ↦ ⟨p.1 ≫ (SmallEtale.toScheme B S hS).map f, by
    rw [Category.assoc, SmallEtale.toScheme_map_comp, p.2]⟩)
  map_id U := by ext; simp
  map_comp f g := by ext; simp

/-- The functor from the étale neighbourhoods in the chosen site to all étale neighbourhoods. -/
private def neighborhoodInclusion : (geometricPointFiber B S hS s).Elements ⥤
    (Scheme.pointSmallEtale s.hom).fiber.Elements where
  obj U := .mk (obj := MorphismProperty.Over.mk _ (B.inclusion.map U.obj.obj.hom) U.obj.property)
    (Over.homMk U.val.1 U.val.2)
  map {U V} f := Functor.Elements.homMk
    (MorphismProperty.Over.homMk ((SmallEtale.toScheme B S hS).map f.hom)
      (SmallEtale.toScheme_map_comp B S hS f.hom) (by trivial))
    (Over.OverMorphism.ext (congrArg Subtype.val f.map_val))

private instance : (neighborhoodInclusion B S hS s).Faithful where
  map_injective h := Functor.Elements.hom_ext <| ObjectProperty.hom_ext _ <|
    Over.OverMorphism.ext <| ObjectProperty.hom_ext _ <| congrArg (fun k ↦ k.hom.left) h

private instance : (neighborhoodInclusion B S hS s).Full where
  map_surjective f :=
    ⟨Functor.Elements.homMk (ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk f.hom.left)
      (ObjectProperty.hom_ext _ f.hom.w))) (Subtype.ext (congrArg (fun k ↦ k.left) f.map_val)),
      Functor.Elements.hom_ext (MorphismProperty.Over.Hom.ext rfl)⟩

/-- Every étale neighbourhood has a refinement by an affine one in the chosen site. -/
private theorem exists_neighborhood_refinement
    (U : (Scheme.pointSmallEtale s.hom).fiber.Elements) :
    ∃ V, IsAffine ((SmallEtale.toScheme B S hS).obj V.1) ∧
      Nonempty ((neighborhoodInclusion B S hS s).obj V ⟶ U) := by
  let p : s.source ⟶ U.obj.left := U.val.left
  obtain ⟨R, j, hj, y, hy⟩ : ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ U.obj.left)
      (_ : IsOpenImmersion j) (y : s.source ⟶ Spec R), y ≫ j = U.val.left := by
    obtain ⟨R, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (x := p.base (default : s.source)) (U := ⊤) (by simp)
    refine ⟨R, j, inferInstance, _, IsOpenImmersion.lift_fac j p ?_⟩
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  have hjf : Etale (j ≫ U.obj.hom) := inferInstance
  have hR : B.Contains (Spec R) :=
    (Scheme.size_le_of_locallyOfFiniteType (j ≫ U.obj.hom)).trans_lt hS
  let V : SmallEtale B S hS :=
    ⟨Over.mk (ObjectProperty.homMk (j ≫ U.obj.hom) : B.obj (Spec R) hR ⟶ B.obj S hS), hjf⟩
  have hyS : y ≫ (j ≫ U.obj.hom) = s.hom := by
    rw [← Category.assoc, hy]
    exact Over.w U.val
  refine ⟨.mk (obj := V) ⟨y, hyS⟩, inferInstanceAs (IsAffine (Spec R)),
    ⟨Functor.Elements.homMk (MorphismProperty.Over.homMk j rfl (by trivial))
      (Over.OverMorphism.ext hy)⟩⟩

/-- The category of étale neighbourhoods of a geometric point is cofiltered. -/
instance isCofiltered_geometricPointFiber_elements :
    IsCofiltered (geometricPointFiber B S hS s).Elements :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (neighborhoodInclusion B S hS s)
    (fun U ↦ (exists_neighborhood_refinement B S hS s U).imp fun _ h ↦ h.2)

/-- The category of étale neighbourhoods of a geometric point has a small initial subcategory. -/
@[stacks 040R "small neighborhood basis"]
instance geometricPointFiber_initiallySmall :
    InitiallySmall.{u} (geometricPointFiber B S hS s).Elements := by
  let G := neighborhoodInclusion B S hS s
  obtain ⟨T, hT, h⟩ := InitiallySmall.exists_small_weakly_initial_set.{u}
    (Scheme.pointSmallEtale s.hom).fiber.Elements
  choose V _hVaff hV using fun t : T ↦ exists_neighborhood_refinement B S hS s t.1
  have : Small.{u} T := hT
  apply initiallySmall_of_small_weakly_initial_set (Set.range V)
  intro U
  obtain ⟨t, ht, ⟨f⟩⟩ := h (G.obj U)
  exact ⟨V ⟨t, ht⟩, Set.mem_range_self _, ⟨G.preimage ((hV ⟨t, ht⟩).some ≫ f)⟩⟩

/-- Colimits over the étale neighbourhoods of a geometric point exist in a category with small
colimits. -/
instance hasColimitsOfShape_geometricPointFiber {A : Type v} [Category.{w} A]
    [HasColimitsOfSize.{u, u} A] :
    HasColimitsOfShape (geometricPointFiber B S hS s).Elementsᵒᵖ A :=
  hasColimitsOfShape_of_finallySmall _ _

/-- A morphism of étale neighbourhoods is a morphism of `S`-schemes that respects the lifts of the
geometric point. -/
def etaleNeighborhoodHom
    (U V : (geometricPointFiber B S hS s).Elements)
    (f : (SmallEtale.toScheme B S hS).obj U.1 ⟶
      (SmallEtale.toScheme B S hS).obj V.1)
    (hf : f ≫ B.inclusion.map V.1.obj.hom = B.inclusion.map U.1.obj.hom)
    (hp : U.2.1 ≫ f = V.2.1) : U ⟶ V :=
  ⟨ObjectProperty.homMk (Over.homMk (ObjectProperty.homMk f) (ObjectProperty.hom_ext _ hf)),
    Subtype.ext hp⟩

/-- Morphisms of étale neighbourhoods are equal if the morphisms of schemes are. -/
lemma etaleNeighborhoodHom_ext
    {B : BigEtaleSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {s : GeometricPoint S}
    {U V : (geometricPointFiber B S hS s).Elements} {f g : U ⟶ V}
    (h : (SmallEtale.toScheme B S hS).map f.1 = (SmallEtale.toScheme B S hS).map g.1) :
    f = g := by
  apply Functor.Elements.hom_ext
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  apply ObjectProperty.hom_ext
  exact h

/-- Let `j : Spec R ⟶ S` be an open immersion, `f : Y ⟶ S` a morphism and `p : Spec K ⟶ Y` a point
of `Y` over a point of `Spec R`. Then `p` factors through an affine open `Spec C` of `Y` whose image
is in that of `Spec R`. -/
theorem Scheme.exists_affine_factorization {S Y : Scheme.{u}} {R : CommRingCat.{u}} {K : Type u}
    [Field K] (j : Spec R ⟶ S) [IsOpenImmersion j] (f : Y ⟶ S) (p : Spec (.of K) ⟶ Y)
    (p₀ : Spec (.of K) ⟶ Spec R) (hp : p₀ ≫ j = p ≫ f) :
    ∃ (C : CommRingCat.{u}) (i : Spec C ⟶ Y) (_ : IsOpenImmersion i) (g : Spec C ⟶ Spec R)
      (q : Spec (.of K) ⟶ Spec C), g ≫ j = i ≫ f ∧ q ≫ i = p ∧ q ≫ g = p₀ := by
  have hx : p default ∈ f ⁻¹ᵁ j.opensRange :=
    ⟨p₀ default, congrArg (fun q : Spec (.of K) ⟶ S ↦ q default) hp⟩
  obtain ⟨C, i, hi, hxC, hC⟩ := Scheme.exists_affine_mem_range_and_range_subset hx
  let g : Spec C ⟶ Spec R := IsOpenImmersion.lift j (i ≫ f) (by
    rintro _ ⟨z, rfl⟩
    exact hC ⟨z, rfl⟩)
  let q : Spec (.of K) ⟶ Spec C := IsOpenImmersion.lift i p (by
    rintro _ ⟨z, rfl⟩
    obtain rfl : z = default := Subsingleton.elim _ _
    exact hxC)
  have hg : g ≫ j = i ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hq : q ≫ i = p := IsOpenImmersion.lift_fac _ _ _
  refine ⟨C, i, hi, g, q, hg, hq, (cancel_mono j).1 ?_⟩
  rw [Category.assoc, hg, ← Category.assoc, hq, hp]

/-- The stalk of a presheaf on the small étale site at a geometric point: the colimit of its values
on étale neighbourhoods. -/
@[stacks 040R]
def etaleStalk {A : Type v} [Category.{w} A] (F : (SmallEtale B S hS)ᵒᵖ ⥤ A)
    [HasColimit ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙ F)] : A :=
  colimit ((Functor.Elements.π (geometricPointFiber B S hS s)).op ⋙ F)

end AlgebraicGeometry
