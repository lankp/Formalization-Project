/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InvertibleLocalSummand.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison

/-!
# Coordinates of an invertible sheaf of modules

Let `L` be an invertible sheaf of modules on a ringed site with inverse `N`.

## Main definitions

* `DCAG.SheafOfModules.coev`, `DCAG.SheafOfModules.proj`: the morphisms from `L` to a finite power
  of the structure sheaf and back of finitely many sections of `L` and `N` over an object.

## Main results

* `DCAG.SheafOfModules.coev_proj_app`: the composite is multiplication by the sum of the pairings of
  the sections.
* `DCAG.SheafOfModules.isLocallySurjective_of_universal`: a morphism to a sheaf of modules with the
  universal property of sheafification is locally surjective.

## References

* [Stacks Project, Tag 0B8N](https://stacks.math.columbia.edu/tag/0B8N)
* [Stacks Project, Tag 0B8K](https://stacks.math.columbia.edu/tag/0B8K)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/
@[expose] public section

open CategoryTheory Limits Opposite MonoidalCategory
open DCAG (ringPresheaf)

open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
  {K : PresheafOfModules.{w} R.obj} {A : SheafOfModules.{w} R}

/-- The sieve of arrows along which a section `s` of `A` restricts into the image of `ψ`. -/
def imgSieve (ψ : K ⟶ A.val) {X : Cᵒᵖ} (s : A.val.obj X) : Sieve X.unop where
  arrows V i := ∃ t : K.obj (op V), ψ.app (op V) t = A.val.map i.op s
  downward_closed := by
    rintro V W i ⟨t, ht⟩ j
    exact ⟨K.map j.op t, by
      rw [PresheafOfModules.naturality_apply, ht, op_comp,
        PresheafOfModules.map_comp_apply]⟩

/-- Pulling back `imgSieve ψ s` along `f` gives the image sieve of the restriction of `s`
along `f`. -/
lemma imgSieve_pullback (ψ : K ⟶ A.val) {X Y : Cᵒᵖ} (f : X ⟶ Y) (s : A.val.obj X) :
    (imgSieve ψ s).pullback f.unop = imgSieve ψ (X := Y) (A.val.map f s) := by
  ext W j
  change (∃ _, _) ↔ (∃ _, _)
  rw [← PresheafOfModules.map_comp_apply]
  exact Iff.rfl

/-- The sections of `A` which locally lie in the image of `ψ`. -/
noncomputable def localImage (ψ : K ⟶ A.val) : A.Submodule where
  obj X :=
    { carrier := {s | imgSieve ψ s ∈ J X.unop}
      add_mem' := by
        intro s t hs ht
        refine J.superset_covering ?_ (J.intersection_covering hs ht)
        rintro V i ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact ⟨a + b, (map_add (ψ.app _).hom a b).trans
          ((congrArg₂ (· + ·) ha hb).trans (map_add (A.val.map i.op).hom s t).symm)⟩
      zero_mem' := by
        refine J.superset_covering ?_ (J.top_mem _)
        intro V i _
        exact ⟨0, (map_zero (ψ.app _).hom).trans (map_zero (A.val.map i.op).hom).symm⟩
      smul_mem' := by
        intro r s hs
        refine J.superset_covering ?_ hs
        rintro V i ⟨a, ha⟩
        refine ⟨(R.obj.map i.op) r • a, ?_⟩
        rw [(ψ.app (op V)).hom.map_smul, ha]
        exact (A.val.map_smul i.op r s).symm }
  map := fun {X Y} f s hs => by
    change imgSieve ψ (X := Y) (A.val.map f s) ∈ J Y.unop
    rw [← imgSieve_pullback ψ f]
    exact J.pullback_stable f.unop hs
  isSheaf := fun {X} s hs => by
    refine J.transitive hs _ fun V i hi => ?_
    change (imgSieve ψ s).pullback (i.op).unop ∈ J V
    rw [imgSieve_pullback ψ i.op]
    exact hi

/-- The factorization of `ψ` through the submodule of sections locally in its image. -/
noncomputable def toLocalImage (ψ : K ⟶ A.val) : K ⟶ (localImage ψ).toPresheafOfModules where
  app X := ModuleCat.ofHom (((ψ.app X).hom).codRestrict ((localImage ψ).obj X) fun t =>
    J.superset_covering (fun V i _ => ⟨K.map i.op t, PresheafOfModules.naturality_apply ψ i.op t⟩)
      (J.top_mem _))
  naturality {X Y} f := by
    ext x
    exact Subtype.ext (PresheafOfModules.naturality_apply ψ f x)

/-- `toLocalImage ψ` followed by the inclusion of the local image is `ψ`. -/
@[simp]
lemma toLocalImage_ι (ψ : K ⟶ A.val) :
    toLocalImage ψ ≫ (localImage ψ).ι.val = ψ := by
  ext X x
  rfl

/-- A morphism from a presheaf of modules to a sheaf of modules with the universal property of
sheafification is locally surjective. -/
theorem isLocallySurjective_of_universal (ψ : K ⟶ A.val)
    (h : ∀ S : SheafOfModules.{w} R, Function.Bijective fun g : A ⟶ S => ψ ≫ g.val) :
    PresheafOfModules.IsLocallySurjective J ψ := by
  obtain ⟨g, hg⟩ := (h (localImage ψ).toSheafOfModules).surjective (toLocalImage ψ)
  have hg' : ψ ≫ g.val = toLocalImage ψ := hg
  have h1 : g ≫ (localImage ψ).ι = 𝟙 A := by
    refine (h A).injective ?_
    change ψ ≫ g.val ≫ (localImage ψ).ι.val = ψ ≫ 𝟙 A.val
    rw [← Category.assoc, hg', Category.comp_id]
    exact toLocalImage_ι ψ
  refine ⟨fun {U} s => ?_⟩
  have h4 : ((localImage ψ).ι.val.app (op U)) (g.val.app (op U) s) = s :=
    congrArg (fun φ : A ⟶ A => φ.val.app (op U) s) h1
  have h3 : imgSieve ψ (((localImage ψ).ι.val.app (op U)) (g.val.app (op U) s)) ∈ J U :=
    (g.val.app (op U) s).2
  rw [h4] at h3
  exact h3

section Splitting

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {hO : Presheaf.IsSheaf J (ringPresheaf O)}

section Pairing

variable (Lp Np : PresheafOfModules.{w}
  (ringPresheaf O))

/-- Tensoring on the right with a global section `t`: `x ↦ x ⊗ t`. -/
noncomputable def coev (t : Np.sections) : Lp ⟶ Lp ⊗ Np :=
  (ρ_ Lp).inv ≫ Lp ◁ (PresheafOfModules.unitHomEquiv Np).symm t

/-- Contracting against a global section `s` of `Lp` through the pairing `ψ`. -/
noncomputable def contract
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (s : Lp.sections) : Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)) :=
  (λ_ Np).inv ≫ ((PresheafOfModules.unitHomEquiv Lp).symm s ▷ Np) ≫ ψ

/-- The projection `Lp ⊗ Np ⟶ Lp` built from a global section of `Lp` and the pairing. -/
noncomputable def proj
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (s : Lp.sections) : Lp ⊗ Np ⟶ Lp :=
  Lp ◁ contract Lp Np ψ s ≫ (ρ_ Lp).hom

/-- The morphism out of the unit attached to a global section `t` sends `1` to the value of
`t`. -/
lemma unitHomEquiv_symm_app_one (M : PresheafOfModules.{w}
  (ringPresheaf O))
    (t : M.sections) (W : Cᵒᵖ) :
    (M.unitHomEquiv.symm t).app W (1 : O.obj W) = t.eval W :=
  congrArg (fun z : M.sections ↦ z.eval W) (M.unitHomEquiv.apply_symm_apply t)

/-- On sections, `contract Lp Np ψ s` is `z ↦ ψ (s ⊗ₜ z)`. -/
lemma contract_app
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (s : Lp.sections) (W : Cᵒᵖ) (z : Np.obj W) :
    (contract Lp Np ψ s).app W z = ψ.app W (s.eval W ⊗ₜ z) := by
  rw [show (contract Lp Np ψ s).app W z
      = ψ.app W ((Lp.unitHomEquiv.symm s).app W (1 : O.obj W) ⊗ₜ z) from rfl,
    unitHomEquiv_symm_app_one]

/-- `coev Lp Np t` followed by `proj Lp Np ψ s` is multiplication by the pairing `c` of `s`
and `t`. -/
lemma coev_proj_app
    (ψ : Lp ⊗ Np ⟶ 𝟙_ (PresheafOfModules.{w}
      (ringPresheaf O)))
    (s : Lp.sections) (t : Np.sections) (W : Cᵒᵖ) (v : Lp.obj W)
    (c : O.obj W) (hc : ψ.app W (s.eval W ⊗ₜ t.eval W) = c) :
    (coev Lp Np t ≫ proj Lp Np ψ s).app W v = c • v := by
  have h1 : (coev Lp Np t ≫ proj Lp Np ψ s).app W v
      = (ρ_ (Lp.obj W)).hom (v ⊗ₜ (contract Lp Np ψ s).app W
          ((Np.unitHomEquiv.symm t).app W (1 : O.obj W))) := rfl
  rw [h1, unitHomEquiv_symm_app_one, contract_app, hc,
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply]

end Pairing

end Splitting

section Slice

variable {O : Cᵒᵖ ⥤ CommRingCat.{w}}
  {hO : Presheaf.IsSheaf J (ringPresheaf O)}

/-- Restriction of presheaves of modules to the slice site over an object `V`, as a monoidal
functor. -/
noncomputable abbrev sliceFunctor (V : C) :
    PresheafOfModules.{w} (ringPresheaf O) ⥤
      PresheafOfModules.{w} (ringPresheaf
        ((Over.forget V).op ⋙ O)) :=
  PresheafOfModules.pushforward₀OfCommRingCat.{w} (Over.forget V) O

end Slice

end DCAG.SheafOfModules

end
