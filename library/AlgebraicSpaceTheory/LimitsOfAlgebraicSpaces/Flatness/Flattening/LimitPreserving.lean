/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/LimitPreserving.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# Limit-preserving presheaves on the big fppf site

## Main definitions

* `AlgebraicGeometry.LimitPreserving`: a presheaf of sets that sends cofiltered limits of affine
  schemes to filtered colimits.
* `AlgebraicGeometry.sectionFiber`: the presheaf of lifts of a section of the target.
* `AlgebraicGeometry.RelativelyLimitPreserving`: a transformation all of whose presheaves of lifts
  are limit preserving.

## References

* [Stacks Project, Tag 049J](https://stacks.math.columbia.edu/tag/049J)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w w' z

namespace AlgebraicGeometry

/-- A presheaf of sets on `C` is limit preserving if it sends each cone in `C` whose image under
`toScheme` is a cofiltered limit of affine schemes with affine limit to a colimit of sets. -/
@[stacks 049J "part (1)", sga "3 XI 3.2" "definition of (*)"]
abbrev LimitPreserving {C : Type z} [Category C]
    (toScheme : C ⥤ Scheme.{u}) (F : Cᵒᵖ ⥤ Type v) : Prop :=
  ∀ (I : Type (max w w')) [Category.{w'} I] [IsCofiltered I] (D : I ⥤ C) (c : Cone D),
    IsLimit (toScheme.mapCone c) → (∀ i, IsAffine (toScheme.obj (D.obj i))) →
      IsAffine (toScheme.obj c.pt) → Nonempty (IsColimit (F.mapCocone c.op))

/-- Two sections of a limit-preserving presheaf at a stage that agree at the limit agree at a later
stage. -/
theorem eventually_eq_of_limitPreserving
    {C : Type z} [Category C] (toScheme : C ⥤ Scheme.{u})
    (F : Cᵒᵖ ⥤ Type v)
    (hF : LimitPreserving.{u, v, w, w', z} toScheme F)
    {I : Type (max w w')} [Category.{w'} I] [IsCofiltered I]
    (D : I ⥤ C) (c : Cone D) (hc : IsLimit (toScheme.mapCone c))
    (hD : ∀ i, IsAffine (toScheme.obj (D.obj i)))
    (hC : IsAffine (toScheme.obj c.pt)) (i : I)
    (x y : F.obj (Opposite.op (D.obj i)))
    (hxy : F.map (c.π.app i).op x = F.map (c.π.app i).op y) :
    ∃ (j : I) (f : j ⟶ i), F.map (D.map f).op x = F.map (D.map f).op y := by
  obtain ⟨h⟩ := hF I D c hc hD hC
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' h x y).mp hxy
  exact ⟨j.unop, f.unop, hf⟩

/-- A presheaf sends a cofiltered cone to a colimit if each section at the vertex comes from a
stage, and two sections at a stage that agree at the vertex agree at a later stage. -/
theorem isColimit_mapCocone_of_exists_of_eventually_eq
    {C : Type z} [Category C] {I : Type w} [Category.{w'} I] [IsCofiltered I]
    (F : Cᵒᵖ ⥤ Type v) (D : I ⥤ C) (c : Cone D)
    (hsurj : ∀ x : F.obj (Opposite.op c.pt),
      ∃ (i : I) (y : F.obj (Opposite.op (D.obj i))), F.map (c.π.app i).op y = x)
    (hinj : ∀ (i : I) (x y : F.obj (Opposite.op (D.obj i))),
      F.map (c.π.app i).op x = F.map (c.π.app i).op y →
      ∃ (j : I) (f : j ⟶ i), F.map (D.map f).op x = F.map (D.map f).op y) :
    Nonempty (IsColimit (F.mapCocone c.op)) := by
  refine ⟨Types.FilteredColimit.isColimitOf' (D.op ⋙ F) (F.mapCocone c.op) ?_ ?_⟩
  · intro x
    obtain ⟨i, y, hy⟩ := hsurj x
    exact ⟨Opposite.op i, y, hy.symm⟩
  · intro i x y hxy
    obtain ⟨j, f, hf⟩ := hinj i.unop x y hxy
    exact ⟨Opposite.op j, f.op, hf⟩

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The presheaf of lifts through `a` of a section `y` over `X`, on schemes over `X`. -/
@[implicit_reducible]
def sectionFiber
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}
    (a : F ⟶ G) (X : BigFppfOver B S hS)
    (y : G.obj (Opposite.op X)) : (Over X)ᵒᵖ ⥤ Type v where
  obj Y := {x : F.obj (Opposite.op Y.unop.left) //
    a.app (Opposite.op Y.unop.left) x = G.map Y.unop.hom.op y}
  map {Y Z} f := TypeCat.ofHom (fun x ↦ ⟨F.map f.unop.left.op x.1, by
    rw [NatTrans.naturality_apply a f.unop.left.op x.1, x.2, ← Functor.map_comp_apply, ← op_comp,
      Over.w f.unop]⟩)
  map_id _ := by ext x; simp
  map_comp _ _ := by ext x; simp

/-- A transformation is relatively limit preserving if the presheaf of lifts of each section of its
target is limit preserving. -/
@[stacks 049J "part (2)"]
abbrev RelativelyLimitPreserving
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}
    (a : F ⟶ G) : Prop :=
  ∀ (X : BigFppfOver B S hS) (y : G.obj (Opposite.op X)),
    LimitPreserving.{u, v, w, w', u + 1, u}
      (Over.forget X ⋙ BigFppfOver.toScheme B S hS)
      (sectionFiber B S hS a X y)

end AlgebraicGeometry
