/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Size/BoundedSizeObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.SetTheory.Cardinal.Order
public import Preliminaries.HomologicalAlgebra.Abelian.Basic

/-!
# Objects of bounded size in a Grothendieck abelian category

The size of an object is the cardinality of its set of subobjects.

## Main results

* `DCAG.Injectives.essentiallySmall_subobject_cardinality_le`: the objects of size at most a given
  cardinal form an essentially small class.
* `CategoryTheory.IsSeparator.exists_not_factors_comp`,
  `CategoryTheory.Abelian.epi_of_forall_exists_not_factors`: epimorphisms and the subobjects of
  their target.

## References

* [Stacks Project, Tag 079E](https://stacks.math.columbia.edu/tag/079E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Let `U` be a separator, `π : M ⟶ N` an epimorphism and `S` a proper subobject of `N`. There is a
morphism `f : U ⟶ M` such that `f ≫ π` does not factor through `S`. -/
theorem IsSeparator.exists_not_factors_comp {U M N : C} (hU : IsSeparator U) (π : M ⟶ N) [Epi π]
    {S : Subobject N} (hS : S ≠ ⊤) : ∃ f : U ⟶ M, ¬ S.Factors (f ≫ π) := by
  by_contra h
  push Not at h
  have : Epi S.arrow := ⟨fun f g hfg ↦ (cancel_epi π).1 <| hU.def _ _ fun t ↦ by
    rw [← Category.assoc, ← Category.assoc, ← S.factorThru_arrow _ (h t), Category.assoc, hfg,
      Category.assoc]⟩
  exact hS ((Subobject.isIso_arrow_iff_eq_top S).1 (isIso_of_mono_of_epi S.arrow))

/-- A morphism to `N` is an epimorphism if no proper subobject of `N` contains its image. -/
theorem Abelian.epi_of_forall_exists_not_factors {X N : C} (q : X ⟶ N)
    (h : ∀ S : Subobject N, S ≠ ⊤ → ∃ (W : C) (g : W ⟶ X), ¬ S.Factors (g ≫ q)) : Epi q := by
  have htop : imageSubobject q = ⊤ := by
    by_contra ht
    obtain ⟨W, g, hg⟩ := h _ ht
    exact hg (imageSubobject_factors_comp_self q g)
  have := (Subobject.isIso_arrow_iff_eq_top _).2 htop
  rw [← imageSubobject_arrow_comp q]
  infer_instance

end CategoryTheory

namespace DCAG.Injectives

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

/-- An object of size at most `κ` is a quotient of a coproduct of `κ` copies of a separator. -/
private theorem exists_epi_coproduct_out (U M : C) (hU : IsSeparator U)
    (κ : Cardinal.{w})
    (hM : Cardinal.lift.{w} (Cardinal.mk (Subobject M)) ≤
      Cardinal.lift.{max u v} κ) :
    ∃ (f : (∐ fun (_ : κ.out) ↦ U) ⟶ M), Epi f := by
  classical
  obtain ⟨e⟩ : Nonempty (Subobject M ↪ κ.out) := Cardinal.lift_mk_le'.mp (by simpa using hM)
  choose f hf using fun (S : Subobject M) (hS : S ≠ ⊤) ↦ hU.exists_not_factors_comp (𝟙 M) hS
  let φ (i : κ.out) : U ⟶ M :=
    if hS : Function.invFun e i = ⊤ then 0 else f _ hS
  refine ⟨Sigma.desc φ, Abelian.epi_of_forall_exists_not_factors _ fun S hS ↦
    ⟨_, Sigma.ι _ (e S), ?_⟩⟩
  have hφ : φ (e S) = f S hS := by
    simp only [φ, Function.leftInverse_invFun e.injective S, dite_eq_right hS]
  rw [Sigma.ι_comp_desc, hφ]
  simpa using hf S hS

/-- The objects of size at most `κ` form an essentially small class. -/
@[stacks 079E "part (2)"]
theorem essentiallySmall_subobject_cardinality_le (κ : Cardinal.{w}) :
    ObjectProperty.EssentiallySmall.{w}
      (fun M : C ↦ Cardinal.lift.{w} (Cardinal.mk (Subobject M)) ≤
        Cardinal.lift.{max u v} κ) := by
  classical
  let U : C := separator C
  let P : C := ∐ fun (_ : κ.out) ↦ U
  let Q : ObjectProperty C := fun X ↦
    ∃ S : Subobject P, cokernel S.arrow = X
  have hQ : ObjectProperty.Small.{w} Q := by
    apply small_of_surjective (f := fun S : Subobject P ↦
      (⟨cokernel S.arrow, ⟨S, rfl⟩⟩ : Subtype Q))
    rintro ⟨_, S, rfl⟩; exact ⟨S, rfl⟩
  have hle : (fun M : C ↦ Cardinal.lift.{w} (Cardinal.mk (Subobject M)) ≤
      Cardinal.lift.{max u v} κ) ≤ Q.isoClosure := by
    intro M hM
    obtain ⟨f, hf⟩ := exists_epi_coproduct_out U M (isSeparator_separator C) κ hM
    let S : Subobject P := kernelSubobject f
    let e : cokernel S.arrow ≅ M :=
      cokernel.mapIso (f := (kernelSubobject f).arrow) (kernel.ι f) (kernelSubobjectIso f)
        (Iso.refl _) (by simp) ≪≫ (Abelian.isoCokernelKernel f).symm
    exact ⟨_, ⟨S, rfl⟩, ⟨e.symm⟩⟩
  exact ObjectProperty.EssentiallySmall.of_le hle

end DCAG.Injectives
