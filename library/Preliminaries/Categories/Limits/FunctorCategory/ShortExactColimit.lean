/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Limits/FunctorCategory/ShortExactColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Short exact sequences of functors and their colimits

A short complex of functors `D ⥤ A` to an abelian category is exact if it is so at every object of
`D`. If colimits of shape `D` in `A` are exact, the colimit of a short exact sequence of functors is
short exact. -/

@[expose] public section

universe w' w v u

namespace CategoryTheory

open Limits

variable {D : Type w} [Category.{w'} D] {A : Type u} [Category.{v} A]

/-- The evaluation functors of a functor category jointly reflect isomorphisms. -/
lemma jointlyReflectIsomorphisms_evaluation :
    JointlyReflectIsomorphisms (fun d : D ↦ (evaluation D A).obj d) :=
  ⟨fun f h ↦ by
    have : ∀ d : D, IsIso (f.app d) := h
    exact NatIso.isIso_of_isIso_app f⟩

variable [Abelian A]

/-- A short complex of functors is exact if it is exact at every object. -/
lemma ShortComplex.exact_of_app (S : ShortComplex (D ⥤ A))
    (h : ∀ d : D, (S.map ((evaluation D A).obj d)).Exact) : S.Exact :=
  (jointlyReflectIsomorphisms_evaluation.exact_iff S).2 h

namespace Limits

variable [HasColimitsOfShape D A] [HasExactColimitsOfShape D A] {S : ShortComplex (D ⥤ A)}
  (hS : ∀ d : D, (S.map ((evaluation D A).obj d)).ShortExact)
  {c₁ : Cocone S.X₁} (hc₁ : IsColimit c₁) {c₂ : Cocone S.X₂} (hc₂ : IsColimit c₂)
  {c₃ : Cocone S.X₃} (hc₃ : IsColimit c₃) (f : c₁.pt ⟶ c₂.pt) (g : c₂.pt ⟶ c₃.pt)
  (hf : ∀ d : D, c₁.ι.app d ≫ f = S.f.app d ≫ c₂.ι.app d)
  (hg : ∀ d : D, c₂.ι.app d ≫ g = S.g.app d ≫ c₃.ι.app d)

include hS hc₂ hc₃ in
/-- If colimits of shape `D` in `A` are exact, the colimit of an objectwise short exact sequence of
functors `D ⥤ A` is short exact, for all colimit cocones. -/
lemma colim.shortExact_mapShortComplex :
    (colim.mapShortComplex S hc₁ c₂ c₃ f g hf hg).ShortExact := by
  have hmono : ∀ d : D, Mono (S.f.app d) := fun d ↦ (hS d).mono_f
  have : Mono S.f := NatTrans.mono_of_mono_app _
  have hepi : ∀ d : D, Epi (S.g.app d) := fun d ↦ (hS d).epi_g
  exact ShortComplex.ShortExact.mk'
    (colim.exact_mapShortComplex (ShortComplex.exact_of_app S fun d ↦ (hS d).exact)
      hc₁ hc₂ hc₃ f g hf hg)
    (colim.map_mono' S.f hc₁ hc₂ f hf) (colim.map_epi' S.g c₂ hc₃ g hg)

end Limits

end CategoryTheory
