/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallySurjectiveCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local surjectivity of a map from a coproduct

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_sigmaDesc_of_fac`: a family of maps `A i ⟶ F` of
  presheaves is jointly locally surjective if a jointly locally surjective family `B i ⟶ P`,
  followed by a locally surjective map `P ⟶ F`, factors through it.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace CategoryTheory.Presheaf

/-- Let `f i : A i ⟶ F` and `u i : B i ⟶ P` be families of maps of presheaves of types and let
`h : P ⟶ F` be locally surjective. If the family `u` is jointly locally surjective and each
`u i ≫ h` factors through `f i`, then the family `f` is jointly locally surjective. -/
theorem isLocallySurjective_sigmaDesc_of_fac {C : Type v} [Category.{w} C]
    (J : GrothendieckTopology C) {I : Type*} {A Bi : I → Cᵒᵖ ⥤ Type u} {P F : Cᵒᵖ ⥤ Type u}
    [HasCoproduct A] [HasCoproduct Bi]
    (f : ∀ i, A i ⟶ F) (u : ∀ i, Bi i ⟶ P) (v : ∀ i, Bi i ⟶ A i) (h : P ⟶ F)
    (hu : Presheaf.IsLocallySurjective J (Sigma.desc u))
    (hh : Presheaf.IsLocallySurjective J h)
    (hfac : ∀ i, v i ≫ f i = u i ≫ h) :
    Presheaf.IsLocallySurjective J (Sigma.desc f) := by
  have _ := hu
  have _ := hh
  have key : Limits.Sigma.map v ≫ Sigma.desc f = Sigma.desc u ≫ h := by
    refine Limits.Sigma.hom_ext _ _ fun i ↦ ?_
    rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_comp_desc,
      ← Category.assoc, Limits.Sigma.ι_comp_desc]
    exact hfac i
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J (f₃ := Sigma.desc u ≫ h) key

end CategoryTheory.Presheaf
