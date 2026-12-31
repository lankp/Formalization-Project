/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/SmallEtaleGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Global functions form an fpqc sheaf

The presheaf `T ↦ Γ(T, 𝒪_T)` on the category of schemes is represented by the affine line, and
representable presheaves are fpqc sheaves.

## Main definitions

* `DCAG.Sites.affineLineOverInt`: the affine line over `Spec ℤ`.
* `DCAG.Sites.globalSectionsSheaf`: the fpqc sheaf of sets `T ↦ Γ(T, 𝒪_T)`.

## Main results

* `DCAG.Sites.isSheaf_ringCat_of_isSheaf_forget`: a presheaf of rings is a sheaf if its presheaf of
  sets is one.
* `DCAG.Sites.isSheafFor_op_comp`: the sheaf condition for one sieve and the restriction of a sheaf
  along a functor that preserves compatible families.
* `DCAG.Sites.isSheaf_fpqcTopology_globalSections`: global functions form an fpqc sheaf.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite

universe w v₁ v₂ u₁ u₂ u

namespace DCAG.Sites

section Concrete

variable {C : Type u₁} [Category.{v₁} C]

/-- A presheaf of rings is a sheaf if its presheaf of sets is a sheaf. -/
theorem isSheaf_ringCat_of_isSheaf_forget (J : GrothendieckTopology C)
    (P : Cᵒᵖ ⥤ RingCat.{w})
    (h : Presieve.IsSheaf J (P ⋙ CategoryTheory.forget RingCat)) :
    Presheaf.IsSheaf J P := by
  intro E X S hS x hx
  let y : ∀ ⦃Y : C⦄ (f : Y ⟶ X), S f → (E ⟶ P.obj (op Y)) := fun _ f hf ↦ x f hf
  have key : ∀ e : ToType E, ∃! t : ToType (P.obj (op X)),
      ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄ (hf : S f), P.map f.op t = y f hf e := fun e ↦
    h S hS (fun _ f hf ↦ y f hf e) fun _ _ _ g₁ g₂ f₁ f₂ h₁ h₂ hcomm ↦
      ConcreteCategory.congr_hom
        (show y f₁ h₁ ≫ P.map g₁.op = y f₂ h₂ ≫ P.map g₂.op from hx g₁ g₂ h₁ h₂ hcomm) e
  have hext : ∀ t₁ t₂ : ToType (P.obj (op X)),
      (∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄ (_ : S f), P.map f.op t₁ = P.map f.op t₂) → t₁ = t₂ :=
    fun _ _ ht ↦ (h S hS).isSeparatedFor.ext fun _ _ hf ↦ ht hf
  have hc := fun e ↦ (key e).exists.choose_spec
  refine ⟨RingCat.ofHom
    { toFun e := (key e).exists.choose
      map_one' := hext _ _ fun _ _ hf ↦ by rw [hc 1 hf]; simp
      map_mul' a b := hext _ _ fun _ _ hf ↦ by
        rw [hc (a * b) hf, map_mul, map_mul, hc a hf, hc b hf]
      map_zero' := hext _ _ fun _ _ hf ↦ by rw [hc 0 hf]; simp
      map_add' a b := hext _ _ fun _ _ hf ↦ by
        rw [hc (a + b) hf, map_add, map_add, hc a hf, hc b hf] }, ?_, ?_⟩
  · exact fun Y f hf ↦ ConcreteCategory.hom_ext _ _ fun e ↦ (key e).exists.choose_spec hf
  · exact fun t ht ↦ ConcreteCategory.hom_ext _ _ fun e ↦
      (key e).unique (fun _ f hf ↦ ConcreteCategory.congr_hom (ht f hf) e)
        (key e).exists.choose_spec

end Concrete

section Transport

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Let `G : C ⥤ D` be a functor such that every commutative square in `D` over the image of a
cospan of `C` factors through the image of a commutative square of `C`. Then `G` preserves
compatible families. -/
theorem compatiblePreserving_of_lift (K : GrothendieckTopology D) (G : C ⥤ D)
    (hlift : ∀ ⦃Y₁ Y₂ Z : C⦄ (g₁ : Y₁ ⟶ Z) (g₂ : Y₂ ⟶ Z) ⦃X : D⦄
      (f₁ : X ⟶ G.obj Y₁) (f₂ : X ⟶ G.obj Y₂), f₁ ≫ G.map g₁ = f₂ ≫ G.map g₂ →
      ∃ (W : C) (π₁ : W ⟶ Y₁) (π₂ : W ⟶ Y₂) (k : X ⟶ G.obj W),
        π₁ ≫ g₁ = π₂ ≫ g₂ ∧ k ≫ G.map π₁ = f₁ ∧ k ≫ G.map π₂ = f₂) :
    CompatiblePreserving.{w} K G := by
  constructor
  intro ℱ Z T x hx Y₁ Y₂ X f₁ f₂ g₁ g₂ hg₁ hg₂ e
  obtain ⟨W, π₁, π₂, k, hcomm, h₁, h₂⟩ := hlift g₁ g₂ f₁ f₂ e
  rw [← h₁, ← h₂]
  simp only [op_comp, ℱ.obj.map_comp, types_comp_apply]
  exact congrArg _ (hx π₁ π₂ hg₁ hg₂ hcomm)

/-- Let `G` preserve compatible families, and let `S` be a sieve whose image generates a covering
sieve. Then the restriction of a sheaf along `G` satisfies the sheaf condition for `S`. -/
theorem isSheafFor_op_comp {G : C ⥤ D} {K : GrothendieckTopology D}
    (hG : CompatiblePreserving.{w} K G) (ℱ : Sheaf K (Type w)) {X : C} (S : Sieve X)
    (hS : S.functorPushforward G ∈ K (G.obj X)) :
    Presieve.IsSheafFor (G.op ⋙ ℱ.obj) S.arrows := by
  intro x hx
  apply existsUnique_of_exists_of_unique
  · have H := (isSheaf_iff_isSheaf_of_type _ _).1 ℱ.2 _ hS
    exact ⟨H.amalgamate (x.functorPushforward G) (hx.functorPushforward hG),
      fun V f hf ↦ (H.isAmalgamation (hx.functorPushforward hG) (G.map f) _).trans
        (hG.apply_map _ hx hf)⟩
  · intro y₁ y₂ hy₁ hy₂
    apply (((isSheaf_iff_isSheaf_of_type _ _).1 ℱ.2).isSeparated _ hS).ext
    rintro Y _ ⟨Z, g, h, hg, rfl⟩
    simpa using! congrArg _ ((hy₁ g hg).trans (hy₂ g hg).symm)

end Transport

section GlobalFunctions

/-- The affine line over `Spec ℤ`. -/
noncomputable def affineLineOverInt : Scheme.{u} :=
  Spec (CommRingCat.of (MvPolynomial PUnit.{u + 1} (ULift.{u} ℤ)))

/-- The affine line over `Spec ℤ` represents the presheaf `T ↦ Γ(T, 𝒪_T)`. -/
noncomputable def globalSectionsIsoYoneda :
    Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat ≅ yoneda.obj affineLineOverInt.{u} :=
  (NatIso.ofComponents (fun T ↦ Equiv.toIso
    ((AffineSpace.toSpecMvPolyIntEquiv (X := T.unop) PUnit.{u + 1}).trans
      (Equiv.funUnique _ _))) (fun _ ↦ rfl)).symm

/-- The presheaf of sets `T ↦ Γ(T, 𝒪_T)` is an fpqc sheaf. -/
theorem isSheaf_fpqcTopology_globalSections :
    Presieve.IsSheaf Scheme.fpqcTopology.{u}
      (Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat) := by
  rw [← isSheaf_iff_isSheaf_of_type, Presheaf.isSheaf_of_iso_iff globalSectionsIsoYoneda,
    isSheaf_iff_isSheaf_of_type]
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

/-- The fpqc sheaf of sets `T ↦ Γ(T, 𝒪_T)`. -/
noncomputable def globalSectionsSheaf : Sheaf Scheme.fpqcTopology.{u} (Type u) :=
  ⟨Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat,
    (isSheaf_iff_isSheaf_of_type _ _).2 isSheaf_fpqcTopology_globalSections⟩

/-- The presheaf of `globalSectionsSheaf` is `T ↦ Γ(T, 𝒪_T)`. -/
@[simp]
theorem globalSectionsSheaf_obj :
    globalSectionsSheaf.{u}.obj = Scheme.Γ.{u} ⋙ CategoryTheory.forget CommRingCat := rfl

/-- The étale topology is coarser than the fpqc topology. -/
@[stacks 03O4 "étale topology", sga "4 VII 4.2" "étale ≤ fpqc"]
theorem etaleTopology_le_fpqcTopology :
    Scheme.etaleTopology.{u} ≤ Scheme.fpqcTopology.{u} :=
  Scheme.etaleTopology_le_proetaleTopology.trans Scheme.proetaleTopology_le_fpqcTopology

end GlobalFunctions

end DCAG.Sites
