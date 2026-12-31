/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/TypeSheafJointEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Jointly locally surjective families of morphisms of sheaves of sets

## Main results

* `DCAG.Sheaves.TypeSheaf.epi_sigmaDesc_of_forall_exists_covering`: if each section of `B` is
  locally in the image of one of the morphisms `ψ i : A i ⟶ B`, then `⨿ A ⟶ B` is an epimorphism.

## References

* [Stacks Project, Tag 00WM](https://stacks.math.columbia.edu/tag/00WM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w t v u

namespace DCAG.Sheaves.TypeSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J (Type t)]

/-- If each section of `B` is, on a covering, in the image of one of the morphisms `ψ i : A i ⟶ B`,
then `⨿ A ⟶ B` is an epimorphism. -/
@[sga "3 IV 4.4.3" "(iii) ⇒ (i)", sga "3 VIB 10.15" "partial", sga "3 VIIA 8.1.4" "partial"]
theorem epi_sigmaDesc_of_forall_exists_covering {ι : Type w} (A : ι → Sheaf J (Type t))
    [HasCoproduct A] {B : Sheaf J (Type t)} (ψ : ∀ i, A i ⟶ B)
    (h : ∀ (X : C) (b : B.obj.obj (op X)), ∃ S : Sieve X, S ∈ J X ∧
      ∀ ⦃V : C⦄ (g : V ⟶ X), S g → ∃ (i : ι) (a : (A i).obj.obj (op V)),
        (ψ i).hom.app (op V) a = B.obj.map g.op b) :
    Epi (Limits.Sigma.desc ψ) := by
  refine (Sheaf.isLocallySurjective_iff_epi (Limits.Sigma.desc ψ)).1 ⟨?_⟩
  intro U b
  obtain ⟨S, hS, hfac⟩ := h U b
  refine J.superset_covering ?_ hS
  intro V g hg
  obtain ⟨i, a, ha⟩ := hfac g hg
  refine ⟨(Limits.Sigma.ι A i).hom.app (op V) a, ?_⟩
  have hid : Limits.Sigma.ι A i ≫ Limits.Sigma.desc ψ = ψ i := Limits.Sigma.ι_comp_desc ψ i
  refine Eq.trans ?_ ha
  exact congrArg (fun m : A i ⟶ B ↦ (ConcreteCategory.hom (m.hom.app (op V))) a) hid

end DCAG.Sheaves.TypeSheaf
