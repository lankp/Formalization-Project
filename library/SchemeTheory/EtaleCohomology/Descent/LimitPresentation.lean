/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/LimitPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic

/-!
# Integral morphisms as limits of finite morphisms

## Main definitions

* `DCAG.EtaleCohomology.IntegralLimitPresentation`: a presentation of a morphism as a directed limit
  of finite morphisms.
* `DCAG.EtaleCohomology.integralLimitPresentation`: the presentation of an integral morphism to an
  affine scheme.

## References

* [Stacks Project, Tag 09YZ](https://stacks.math.columbia.edu/tag/09YZ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

/-- A presentation of a morphism `X ⟶ S` as the limit of a directed system of finite morphisms `X i
⟶ S`. -/
structure IntegralLimitPresentation {X S : Scheme.{u}} (f : X ⟶ S) where
  /-- The directed preorder indexing the inverse system. -/
  indexType : Type u
  /-- The order on the index type. -/
  [indexPreorder : Preorder indexType]
  /-- The index type is nonempty. -/
  [indexNonempty : Nonempty indexType]
  /-- The index type is directed. -/
  [indexDirected : IsDirected indexType (· ≤ ·)]
  /-- The inverse system of schemes. -/
  diagram : indexTypeᵒᵖ ⥤ Scheme.{u}
  /-- The compatible structure morphisms from the stages to the base. -/
  structureMap : diagram ⟶ (Functor.const indexTypeᵒᵖ).obj S
  /-- The cone from the source scheme to the inverse system. -/
  limitCone : (Functor.const indexTypeᵒᵖ).obj X ⟶ diagram
  /-- Every map from the source through a stage induces the original morphism to the base. -/
  compatible : ∀ i, f = limitCone.app i ≫ structureMap.app i
  /-- The displayed cone exhibits the source as the limit of the inverse system. -/
  isLimit : IsLimit (Cone.mk X limitCone)
  /-- Every stage is finite over the base. -/
  stageFinite : ∀ i, IsFinite (structureMap.app i)

namespace IntegralLimitPresentation

/-- Presentations respect isomorphisms of the source and of the target. -/
def ofIso {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    (p : IntegralLimitPresentation f') (e : X ≅ X') (d : S ≅ S')
    (h : f ≫ d.hom = e.hom ≫ f') : IntegralLimitPresentation f :=
  letI := p.indexPreorder
  letI := p.indexNonempty
  letI := p.indexDirected
  { indexType := p.indexType
    diagram := p.diagram
    structureMap :=
      { app := fun i ↦ p.structureMap.app i ≫ d.inv
        naturality := fun i j g ↦ by simp }
    limitCone :=
      { app := fun i ↦ e.hom ≫ p.limitCone.app i
        naturality := fun i j g ↦ by
          have hn : p.limitCone.app j = p.limitCone.app i ≫ p.diagram.map g := by
            simpa using p.limitCone.naturality g
          simpa using e.hom ≫= hn }
    compatible := fun i ↦ by
      calc f = (f ≫ d.hom) ≫ d.inv := by simp
        _ = (e.hom ≫ f') ≫ d.inv := by rw [h]
        _ = (e.hom ≫ p.limitCone.app i ≫ p.structureMap.app i) ≫ d.inv := by rw [← p.compatible i]
        _ = (e.hom ≫ p.limitCone.app i) ≫ p.structureMap.app i ≫ d.inv := by
            simp [Category.assoc]
    isLimit :=
      p.isLimit.ofIsoLimit (Cone.ext e.symm (fun j ↦ by simp))
    stageFinite := fun i ↦ by
      have := p.stageFinite i
      infer_instance }

end IntegralLimitPresentation

section Affine

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The system of the `A`-subalgebras of `B` that finite subsets generate. -/
def finsetSubalgebraDiagram : Finset B ⥤ CommRingCat.{u} where
  obj s := CommRingCat.of (Algebra.adjoin A (s : Set B))
  map {s t} h := CommRingCat.ofHom
    (Subalgebra.inclusion (Algebra.adjoin_mono (Finset.coe_subset.mpr (leOfHom h)))).toRingHom
  map_id s := by ext x; rfl
  map_comp f g := by ext x; rfl

/-- The inclusions of the subalgebras that finite subsets generate, as a cocone. -/
def finsetSubalgebraCocone : Cocone (finsetSubalgebraDiagram A B) where
  pt := CommRingCat.of B
  ι :=
    { app := fun s ↦ CommRingCat.ofHom (Algebra.adjoin A (s : Set B)).val.toRingHom
      naturality := fun s t h ↦ by ext x; rfl }

variable {A B}

/-- The map of a cocone from the subalgebra that a finite subset generates. -/
def finsetCoconeLeg (T : Cocone (finsetSubalgebraDiagram A B)) (s : Finset B) :
    Algebra.adjoin A (s : Set B) →+* T.pt :=
  (T.ι.app s).hom

/-- The maps of a cocone respect inclusions of subalgebras. -/
lemma finsetCoconeLeg_comp_inclusion (T : Cocone (finsetSubalgebraDiagram A B)) {s t : Finset B}
    (h : s ≤ t) (x : Algebra.adjoin A (s : Set B)) :
    finsetCoconeLeg T t (Subalgebra.inclusion
        (Algebra.adjoin_mono (Finset.coe_subset.mpr h)) x) = finsetCoconeLeg T s x :=
  congrArg (fun φ : (finsetSubalgebraDiagram A B).obj s ⟶ T.pt ↦ φ.hom x)
    (T.ι.naturality (homOfLE h))

/-- The maps of a cocone from two subalgebras agree at a common element. -/
lemma finsetCoconeLeg_agree (T : Cocone (finsetSubalgebraDiagram A B))
    (s t : Finset B) (x : B) (hs : x ∈ Algebra.adjoin A (s : Set B))
    (ht : x ∈ Algebra.adjoin A (t : Set B)) :
    finsetCoconeLeg T s ⟨x, hs⟩ = finsetCoconeLeg T t ⟨x, ht⟩ := by
  classical
  have hsu : s ≤ s ∪ t := Finset.subset_union_left
  have htu : t ≤ s ∪ t := Finset.subset_union_right
  rw [← finsetCoconeLeg_comp_inclusion T hsu ⟨x, hs⟩,
    ← finsetCoconeLeg_comp_inclusion T htu ⟨x, ht⟩]
  rfl

/-- The ring homomorphism from `B` that a cocone defines. -/
def finsetCoconeDesc (T : Cocone (finsetSubalgebraDiagram A B)) : B →+* T.pt where
  toFun b := finsetCoconeLeg T {b} ⟨b, Algebra.subset_adjoin (by simp)⟩
  map_one' := map_one (finsetCoconeLeg T {1})
  map_zero' := map_zero (finsetCoconeLeg T {0})
  map_mul' a b := by
    classical
    have ha : a ∈ Algebra.adjoin A (({a, b} : Finset B) : Set B) := Algebra.subset_adjoin (by simp)
    have hb : b ∈ Algebra.adjoin A (({a, b} : Finset B) : Set B) := Algebra.subset_adjoin (by simp)
    exact ((finsetCoconeLeg_agree T _ _ _ _ (mul_mem ha hb)).trans
      (map_mul (finsetCoconeLeg T {a, b}) ⟨a, ha⟩ ⟨b, hb⟩)).trans
        (congrArg₂ (· * ·) (finsetCoconeLeg_agree T _ _ _ _ _) (finsetCoconeLeg_agree T _ _ _ _ _))
  map_add' a b := by
    classical
    have ha : a ∈ Algebra.adjoin A (({a, b} : Finset B) : Set B) := Algebra.subset_adjoin (by simp)
    have hb : b ∈ Algebra.adjoin A (({a, b} : Finset B) : Set B) := Algebra.subset_adjoin (by simp)
    exact ((finsetCoconeLeg_agree T _ _ _ _ (add_mem ha hb)).trans
      (map_add (finsetCoconeLeg T {a, b}) ⟨a, ha⟩ ⟨b, hb⟩)).trans
        (congrArg₂ (· + ·) (finsetCoconeLeg_agree T _ _ _ _ _) (finsetCoconeLeg_agree T _ _ _ _ _))

/-- The homomorphism `finsetCoconeDesc` is the map of the cocone on each subalgebra. -/
lemma finsetCoconeDesc_apply_coe (T : Cocone (finsetSubalgebraDiagram A B)) (s : Finset B)
    (x : Algebra.adjoin A (s : Set B)) :
    finsetCoconeDesc T (x : B) = finsetCoconeLeg T s x :=
  finsetCoconeLeg_agree T _ s (x : B) _ x.2

/-- The homomorphism `finsetCoconeDesc` is unique. -/
lemma finsetCoconeDesc_unique (T : Cocone (finsetSubalgebraDiagram A B))
    (m : (finsetSubalgebraCocone A B).pt ⟶ T.pt)
    (hm : ∀ s, (finsetSubalgebraCocone A B).ι.app s ≫ m = T.ι.app s) (b : B) :
    m.hom b = finsetCoconeDesc T b := by
  have hx : b ∈ Algebra.adjoin A (({b} : Finset B) : Set B) :=
    Algebra.subset_adjoin (by simp)
  rw [finsetCoconeDesc_apply_coe T ({b} : Finset B) ⟨b, hx⟩]
  exact congrArg
    (fun φ : (finsetSubalgebraDiagram A B).obj ({b} : Finset B) ⟶ T.pt ↦ φ.hom ⟨b, hx⟩)
    (hm ({b} : Finset B))

/-- An algebra is the colimit of the subalgebras that finite subsets generate. -/
def finsetSubalgebraIsColimit : IsColimit (finsetSubalgebraCocone A B) where
  desc T := CommRingCat.ofHom (finsetCoconeDesc T)
  fac T s := by
    ext x
    exact finsetCoconeDesc_apply_coe T s x
  uniq T m hm := by
    ext b
    exact finsetCoconeDesc_unique T m hm b

variable (A B)

/-- The morphisms from the spectra of the subalgebras to `Spec A`. -/
noncomputable def finsetSubalgebraSpecStructureMap :
    (finsetSubalgebraDiagram A B).op ⋙ Scheme.Spec ⟶
      (Functor.const (Finset B)ᵒᵖ).obj (Spec (CommRingCat.of A)) where
  app s := Spec.map (CommRingCat.ofHom
    (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B))))
  naturality s t h := by
    have key : CommRingCat.ofHom
          (algebraMap A (Algebra.adjoin A ((t.unop : Finset B) : Set B))) ≫
        (finsetSubalgebraDiagram A B).map h.unop =
      CommRingCat.ofHom (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B))) := by
      ext a; rfl
    change Spec.map ((finsetSubalgebraDiagram A B).map h.unop) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap A (Algebra.adjoin A ((t.unop : Finset B) : Set B)))) =
      Spec.map (CommRingCat.ofHom
        (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B)))) ≫ 𝟙 _
    rw [Category.comp_id]
    exact (Spec.map_comp _ _).symm.trans (congrArg Spec.map key)

/-- The spectrum of an integral `A`-algebra is the limit of the spectra of its finitely generated
subalgebras, which are finite over `A`. -/
noncomputable def integralLimitPresentationSpec [Algebra.IsIntegral A B] :
    IntegralLimitPresentation (Spec.map (CommRingCat.ofHom (algebraMap A B))) where
  indexType := Finset B
  diagram := (finsetSubalgebraDiagram A B).op ⋙ Scheme.Spec
  structureMap := finsetSubalgebraSpecStructureMap A B
  limitCone := (Scheme.Spec.mapCone (finsetSubalgebraCocone A B).op).π
  compatible s := by
    have key : CommRingCat.ofHom
          (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B))) ≫
        (finsetSubalgebraCocone A B).ι.app s.unop =
      CommRingCat.ofHom (algebraMap A B) := by
      ext a; rfl
    change Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map ((finsetSubalgebraCocone A B).ι.app s.unop) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B))))
    exact (congrArg Spec.map key).symm.trans (Spec.map_comp _ _)
  isLimit := isLimitOfPreserves Scheme.Spec (finsetSubalgebraIsColimit (A := A) (B := B)).op
  stageFinite s := by
    refine (AlgebraicGeometry.IsFinite.SpecMap_iff (CommRingCat.ofHom
      (algebraMap A (Algebra.adjoin A ((s.unop : Finset B) : Set B))))).mpr ?_
    exact RingHom.finite_algebraMap.mpr
      (DCAG.RingTheory.IntegralApproximation.moduleFinite_adjoin_finset _)

end Affine

/-- An integral morphism to an affine scheme is a directed limit of finite morphisms. -/
noncomputable def integralLimitPresentation {X S : Scheme.{u}} (f : X ⟶ S)
    [IsIntegralHom f] [IsAffine S] : IntegralLimitPresentation f := by
  haveI : IsAffine X := isAffine_of_isAffineHom f
  letI : Algebra Γ(S, ⊤) Γ(X, ⊤) := RingHom.toAlgebra (Scheme.Hom.appTop f).hom
  haveI : Algebra.IsIntegral Γ(S, ⊤) Γ(X, ⊤) :=
    algebraMap_isIntegral_iff.mp
      ((@HasAffineProperty.iff_of_isAffine _ _ IsIntegralHom.hasAffineProperty _ _ f
        inferInstance).mp inferInstance).2
  have hmap : CommRingCat.ofHom (algebraMap Γ(S, ⊤) Γ(X, ⊤)) = Scheme.Hom.appTop f := rfl
  refine (hmap ▸ integralLimitPresentationSpec Γ(S, ⊤) Γ(X, ⊤)).ofIso X.isoSpec S.isoSpec ?_
  exact (Scheme.isoSpec_hom_naturality f).symm

end DCAG.EtaleCohomology
