/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/LocallySurjectiveBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Local surjectivity of presheaves of types is stable under base change

## Main results

* `CategoryTheory.Presheaf.isLocallySurjective_of_isPullback`: a base change of a locally
  surjective map of presheaves of types is locally surjective.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-- A base change `p : W ⟶ G'` of a locally surjective map `f : F ⟶ G` of presheaves of types is
locally surjective. -/
theorem isLocallySurjective_of_isPullback {W F G' G : Cᵒᵖ ⥤ Type w}
    {p : W ⟶ G'} {q : W ⟶ F} {g : G' ⟶ G} {f : F ⟶ G} (h : IsPullback p q g f)
    [hf : IsLocallySurjective J f] :
    IsLocallySurjective J p where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (imageSieve_mem J f (g.app (op U) s))
    rintro V i ⟨t, ht⟩
    have hV := h.map ((evaluation Cᵒᵖ (Type w)).obj (op V))
    have hcomm : (g.app (op V)) (G'.map i.op s) = (f.app (op V)) t := by
      rw [NatTrans.naturality_apply g i.op s, ht]
    obtain ⟨x, hx, -⟩ := Types.exists_of_isPullback hV (G'.map i.op s) t hcomm
    exact ⟨x, hx⟩

end CategoryTheory.Presheaf
