/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/UliftYonedaCoproduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Subcanonical
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Disjoint coverings become coproducts of representable sheaves

## Main results

* `CategoryTheory.GrothendieckTopology.isColimitCofanMkUliftYoneda`: a covering by pairwise
  disjoint monomorphisms in a subcanonical site is a coproduct of representable sheaves with
  values in `Type (max v w)`. For values in `Type v` this is
  `CategoryTheory.GrothendieckTopology.isColimitCofanMkYoneda`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [J.Subcanonical]

/-- Let the topology `J` be subcanonical and let the pairwise disjoint monomorphisms `X i ⟶ c.pt`
generate a covering sieve. Then the sheaf with values in `Type (max v w)` that `c.pt` represents
is the coproduct of those that the `X i` represent. -/
@[sga "4 II 4.6.2" "special case"]
def isColimitCofanMkUliftYoneda {ι : Type*} (X : ι → C) {c : Cofan X}
    (hcov : Sieve.ofArrows X c.inj ∈ J c.pt) [∀ i, Mono (c.inj i)]
    (hempty : ∀ Y, IsInitial Y → ⊥ ∈ J Y)
    (hdisj : ∀ {i j} (_ : i ≠ j) {Y} (a : Y ⟶ X i) (b : Y ⟶ X j),
      a ≫ c.inj i = b ≫ c.inj j → Nonempty (IsInitial Y)) :
    IsColimit (Cofan.mk _ fun i ↦ J.uliftYoneda.{w}.map (c.inj i)) := by
  have hglue (s : Cofan fun i ↦ J.uliftYoneda.{w}.obj (X i)) :
      ∃! t : s.pt.obj.obj (op c.pt),
        ∀ i, s.pt.obj.map (c.inj i).op t = J.uliftYonedaEquiv (s.inj i) := by
    apply (Presieve.isSheafFor_arrows_iff _ _).1
      ((Presieve.isSheafFor_iff_generate _).2 (s.pt.property.isSheafFor _ hcov))
    intro i j Y a b hab
    obtain rfl | hij := eq_or_ne i j
    · rw [(cancel_mono _).mp hab]
    · obtain ⟨hY⟩ := hdisj hij a b hab
      let := Types.isTerminalEquivUnique _ (Sheaf.isTerminalOfBotCover s.pt _ (hempty Y hY))
      exact Subsingleton.elim _ _
  refine Cofan.IsColimit.mk _
    (fun s ↦ J.uliftYonedaEquiv.symm (hglue s).choose) ?_ ?_
  · intro s i
    apply J.uliftYonedaEquiv.injective
    change J.uliftYonedaEquiv (J.uliftYoneda.map (c.inj i) ≫
      J.uliftYonedaEquiv.symm (hglue s).choose) = _
    rw [← J.uliftYonedaEquiv_naturality, Equiv.apply_symm_apply]
    exact (hglue s).choose_spec.1 i
  · intro s m hm
    apply J.uliftYonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    refine (hglue s).choose_spec.2 _ fun i ↦ ?_
    rw [J.uliftYonedaEquiv_naturality]
    exact congrArg J.uliftYonedaEquiv (hm i)

end CategoryTheory.GrothendieckTopology
