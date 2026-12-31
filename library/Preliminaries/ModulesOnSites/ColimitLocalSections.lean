/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ColimitLocalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# Local sections of a filtered colimit of sheaves of modules

Let `M` be the colimit of a filtered diagram `D` of sheaves of modules on a site. Every section of
`M` is locally the image of a section of some `D k`.

## Main definitions

* `SheafOfModules.jointImageSieve`: the morphisms along which a section comes from some `D k`.
* `SheafOfModules.jointImageSubmodule`: the submodule of the sections that locally come from some `D
  k`.

## Main results

* `SheafOfModules.mem_jointImageSieve_of_isColimit`: for a filtered colimit, the sieve of every
  section is a covering.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v₁ u₁ v u

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

section JointImage

variable {K : Type w} [Category.{v} K] {D : K ⥤ SheafOfModules.{u} R} {M : SheafOfModules.{u} R}
  (φ : D ⟶ (Functor.const K).obj M)

/-- The sieve of the morphisms `g : V ⟶ X` along which the restriction of a section `x` of `M` over
`X` is the image of a section of some `D k`. -/
def jointImageSieve {X : C} (x : M.val.obj (op X)) : Sieve X where
  arrows V g := ∃ (k : K) (y : (D.obj k).val.obj (op V)),
    (φ.app k).val.app (op V) y = M.val.map g.op x
  downward_closed := by
    rintro V W g ⟨k, y, hy⟩ h
    exact ⟨k, (D.obj k).val.map h.op y,
      (PresheafOfModules.naturality_apply (φ.app k).val h.op y).trans
        ((congrArg (M.val.map h.op) hy).trans (M.val.map_comp_apply g.op h.op x).symm)⟩

/-- The image of a section of `D k` is that of its image in `D l`, for a morphism `k ⟶ l`. -/
private lemma jointImage_app_map {k l : K} (a : k ⟶ l) (X : Cᵒᵖ) (y : (D.obj k).val.obj X) :
    (φ.app l).val.app X ((D.map a).val.app X y) = (φ.app k).val.app X y := by
  have h : D.map a ≫ φ.app l = φ.app k := (φ.naturality a).trans (Category.comp_id _)
  exact congrArg (fun g : D.obj k ⟶ M ↦ g.val.app X y) h

/-- The sieve of a restricted section is the pullback of the sieve. -/
private lemma pullback_jointImageSieve {X V : C} (g : V ⟶ X) (x : M.val.obj (op X)) :
    (jointImageSieve φ x).pullback g = jointImageSieve φ (M.val.restrictₛₗ g.op x) := by
  ext W h
  change (∃ k y, _ = M.val.map (h ≫ g).op x) ↔ (∃ k y, _ = M.val.map h.op (M.val.map g.op x))
  rw [op_comp, PresheafOfModules.map_comp_apply]
  exact Iff.rfl

variable [IsFiltered K]

/-- Two sections that are locally images of sections of members have a sum that is. -/
private lemma jointImageSieve_add_mem {X : C} {x x' : M.val.obj (op X)}
    (hx : jointImageSieve φ x ∈ J X) (hx' : jointImageSieve φ x' ∈ J X) :
    jointImageSieve φ (x + x') ∈ J X := by
  refine J.superset_covering ?_ (J.intersection_covering hx hx')
  rintro V g ⟨⟨k, y, hy⟩, ⟨k', y', hy'⟩⟩
  refine ⟨IsFiltered.max k k', (D.map (IsFiltered.leftToMax k k')).val.app _ y +
    (D.map (IsFiltered.rightToMax k k')).val.app _ y', ?_⟩
  rw [map_add, jointImage_app_map, jointImage_app_map, hy, hy']
  exact (map_add (M.val.map g.op).hom x x').symm

/-- The submodule of the sections of `M` that are locally images of sections of some `D k`. -/
def jointImageSubmodule : M.Submodule where
  obj X :=
    { carrier := {x | jointImageSieve φ x ∈ J X.unop}
      add_mem' := by exact jointImageSieve_add_mem φ
      zero_mem' := by
        refine J.superset_covering (fun V g _ => ?_) (J.top_mem _)
        obtain ⟨k⟩ : Nonempty K := IsFiltered.nonempty
        exact ⟨k, 0, (map_zero _).trans (map_zero (M.val.map g.op).hom).symm⟩
      smul_mem' := by
        intro r x hx
        refine J.superset_covering ?_ hx
        rintro V g ⟨k, y, hy⟩
        refine ⟨k, R.obj.map g.op r • y, ?_⟩
        rw [map_smul, hy]
        exact (PresheafOfModules.map_smul _ _ _ _).symm }
  map {X Y} f x hx := by
    change jointImageSieve φ (M.val.restrictₛₗ f x) ∈ J Y.unop
    exact pullback_jointImageSieve φ f.unop x ▸ J.pullback_stable f.unop hx
  isSheaf {X} x hx := by
    refine J.transitive hx _ fun V g hg => ?_
    rw [pullback_jointImageSieve]
    exact hg

/-- The factorization of `φ k` through `jointImageSubmodule φ`. -/
noncomputable def toJointImage (k : K) : D.obj k ⟶ (jointImageSubmodule φ).toSheafOfModules :=
  ⟨{ app := fun U => ModuleCat.ofHom (LinearMap.codRestrict _ ((φ.app k).val.app U).hom
        (fun z => J.superset_covering (fun V g _ =>
          ⟨k, (D.obj k).val.map g.op z, PresheafOfModules.naturality_apply _ _ _⟩)
          (J.top_mem _)))
     naturality := fun {U V} f => by
       ext z
       exact Subtype.ext (PresheafOfModules.naturality_apply (φ.app k).val f z) }⟩

/-- A section of a filtered colimit of sheaves of modules is locally the image of a section of a
member. -/
theorem mem_jointImageSieve_of_isColimit (hc : IsColimit (Cocone.mk M φ)) {X : C}
    (x : M.val.obj (op X)) : jointImageSieve φ x ∈ J X := by
  let N := jointImageSubmodule φ
  let c : Cocone D :=
    { pt := N.toSheafOfModules
      ι :=
        { app := fun k => toJointImage φ k
          naturality := fun k k' g => by
            apply SheafOfModules.hom_ext
            refine PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
            refine Subtype.ext ?_
            change (φ.app k').val.app U ((D.map g).val.app U z) = (φ.app k).val.app U z
            rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app,
              ← SheafOfModules.comp_val, φ.naturality]
            rfl } }
  have h : hc.desc c ≫ N.ι = 𝟙 M :=
    hc.hom_ext fun k => (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ N.ι) (hc.fac c k)).trans (Category.comp_id _).symm)
  have hx : x = (N.ι.val.app (op X)) ((hc.desc c).val.app (op X) x) :=
    (congrArg (fun ψ : M ⟶ M => ψ.val.app (op X) x) h).symm
  rw [hx]
  exact ((hc.desc c).val.app (op X) x).2

end JointImage

end SheafOfModules

end
