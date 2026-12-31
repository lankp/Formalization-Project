/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/TypeSheafSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Subsheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sections of equalizers and coproducts of sheaves of sets

## Main definitions

* `DCAG.Sheaves.TypeSheaf.equalizerSectionsEquiv`: the sections of the equalizer of `f` and `g`
  are the sections on which `f` and `g` agree.

## Main results

* `DCAG.Sheaves.TypeSheaf.exists_covering_of_epi_sigmaDesc`: if morphisms `ψ i : A i ⟶ B` give an
  epimorphism from the coproduct, then each section of `B` is locally in the image of one `ψ i`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w w₂ t v u

namespace DCAG.Sheaves.TypeSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Equalizer

variable {A B : Sheaf J (Type w)} (f g : A ⟶ B) (X : Cᵒᵖ)

/-- The morphisms `f` and `g` agree on the sections of their equalizer. -/
theorem equalizer_ι_app_condition (y : (equalizer f g).obj.obj X) :
    f.hom.app X ((equalizer.ι f g).hom.app X y) =
      g.hom.app X ((equalizer.ι f g).hom.app X y) := by
  simpa using congr_arg (fun m : equalizer f g ⟶ B ↦ m.hom.app X y) (equalizer.condition f g)

/-- A section on which `f` and `g` agree is the image of a unique section of their equalizer. -/
theorem existsUnique_equalizer_ι_app_eq (y : A.obj.obj X)
    (hy : f.hom.app X y = g.hom.app X y) :
    ∃! z : (equalizer f g).obj.obj X, (equalizer.ι f g).hom.app X z = y :=
  Types.unique_of_type_equalizer _ _
    (isLimitOfHasEqualizerOfPreservesLimit
      (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj X) f g) y hy

/-- The sections over `X` of the equalizer of `f` and `g` are the sections of `A` over `X` on which
`f` and `g` agree. -/
def equalizerSectionsEquiv :
    (equalizer f g).obj.obj X ≃ { x : A.obj.obj X // f.hom.app X x = g.hom.app X x } :=
  Equiv.ofBijective (fun y ↦ ⟨(equalizer.ι f g).hom.app X y, equalizer_ι_app_condition f g X y⟩)
    ⟨fun y₁ _ h ↦ (existsUnique_equalizer_ι_app_eq f g X
        ((equalizer.ι f g).hom.app X y₁) (equalizer_ι_app_condition f g X y₁)).unique rfl
        (congr_arg Subtype.val h).symm,
      fun x ↦ ((existsUnique_equalizer_ι_app_eq f g X x.1 x.2).exists.imp
        fun _ hz ↦ Subtype.ext hz)⟩

/-- The section of `A` of a section of the equalizer is its image under the inclusion. -/
@[simp] theorem equalizerSectionsEquiv_apply_coe (y : (equalizer f g).obj.obj X) :
    ((equalizerSectionsEquiv f g X y : { x : A.obj.obj X // f.hom.app X x = g.hom.app X x }) :
      A.obj.obj X) = (equalizer.ι f g).hom.app X y :=
  rfl

/-- The image under the inclusion of the section of the equalizer of `x` is `x`. -/
@[simp] theorem equalizerSectionsEquiv_symm_apply
    (x : { x : A.obj.obj X // f.hom.app X x = g.hom.app X x }) :
    (equalizer.ι f g).hom.app X ((equalizerSectionsEquiv f g X).symm x) = (x : A.obj.obj X) :=
  congr_arg Subtype.val ((equalizerSectionsEquiv f g X).apply_symm_apply x)

/-- The bijection `equalizerSectionsEquiv` is natural in the object. -/
theorem equalizerSectionsEquiv_naturality {Y : Cᵒᵖ} (h : X ⟶ Y)
    (y : (equalizer f g).obj.obj X) :
    ((equalizerSectionsEquiv f g Y ((equalizer f g).obj.map h y) :
        { x : A.obj.obj Y // f.hom.app Y x = g.hom.app Y x }) : A.obj.obj Y) =
      A.obj.map h (equalizerSectionsEquiv f g X y : A.obj.obj X) := by
  simp

end Equalizer

section Coproduct

variable [HasSheafify J (Type t)] {ι : Type w₂}
  (A : ι → Sheaf J (Type t)) {B : Sheaf J (Type t)} [HasCoproduct A]
  (ψ : ∀ i, A i ⟶ B) [Epi (Sigma.desc ψ)]

/-- If morphisms `ψ i : A i ⟶ B` give an epimorphism from the coproduct, then the subsheaf that
their images generate is `B`. -/
theorem sheafify_iSup_range_eq_top :
    (⨆ i, Subfunctor.range (ψ i).hom).sheafify J = ⊤ := by
  have hle : ∀ i, Subfunctor.range (ψ i).hom ≤
      (⨆ i, Subfunctor.range (ψ i).hom).sheafify J := fun i ↦
    (le_iSup (fun i ↦ Subfunctor.range (ψ i).hom) i).trans (Subfunctor.le_sheafify _ _)
  let B' : Sheaf J (Type t) :=
    ⟨((⨆ i, Subfunctor.range (ψ i).hom).sheafify J).toFunctor,
      (isSheaf_iff_isSheaf_of_type J _).2 (Subfunctor.sheafify_isSheaf _
        ((isSheaf_iff_isSheaf_of_type J B.obj).1 B.property))⟩
  let m : B' ⟶ B := ⟨Subfunctor.ι _⟩
  let ψ' : ∀ i, A i ⟶ B' := fun i ↦ ⟨Subfunctor.lift (ψ i).hom (hle i)⟩
  have hfac : Sigma.desc ψ' ≫ m = Sigma.desc ψ := by
    refine Sigma.hom_ext _ _ fun i ↦ ?_
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact Sheaf.hom_ext (Subfunctor.lift_ι (ψ i).hom (hle i))
  have : Epi m := epi_of_epi_fac hfac
  have : Mono m := (sheafToPresheaf J (Type t)).mono_of_mono_map
    (by dsimp [m]; infer_instance)
  have : IsIso m := isIso_of_mono_of_epi m
  rw [Subfunctor.eq_top_iff_isIso]
  exact (sheafToPresheaf J (Type t)).map_isIso m

/-- If morphisms `ψ i : A i ⟶ B` give an epimorphism from the coproduct, then each section of `B`
is, on a covering, in the image of a `ψ i`. -/
@[sga "3 IV 4.4.3" "(i) ⇒ (iii)", sga "3 VIB 10.15" "partial"]
theorem exists_covering_of_epi_sigmaDesc (X : C) (b : B.obj.obj (op X)) :
    ∃ S : Sieve X, S ∈ J X ∧ ∀ ⦃V : C⦄ (g : V ⟶ X), S g →
      ∃ (i : ι) (a : (A i).obj.obj (op V)),
        (ψ i).hom.app (op V) a = B.obj.map g.op b := by
  refine ⟨(⨆ i, Subfunctor.range (ψ i).hom).sieveOfSection b, ?_, ?_⟩
  · change b ∈ ((⨆ i, Subfunctor.range (ψ i).hom).sheafify J).obj (op X)
    rw [sheafify_iSup_range_eq_top A ψ]
    trivial
  · intro V g hg
    simpa only [Subfunctor.sieveOfSection_apply, Subfunctor.iSup_obj,
      Set.mem_iUnion, Subfunctor.range_obj, Set.mem_range] using hg

end Coproduct

end DCAG.Sheaves.TypeSheaf
