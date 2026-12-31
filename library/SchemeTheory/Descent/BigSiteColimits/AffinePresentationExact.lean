/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/BigSiteColimits/AffinePresentationExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.IsSheafFor
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Surjectivity of a morphism of presheaves on sections

## Main results

* `CategoryTheory.Presheaf.injective_app_of_isSeparatedFor`: a locally injective morphism is
  injective on the sections over an object on which the source is separated.
* `CategoryTheory.Presheaf.exists_app_eq_of_isSheafFor_arrows`: a section that lifts on the members
  of a covering lifts if the source satisfies the sheaf condition for it.
* `CategoryTheory.Presheaf.surjective_app_of_forall_exists_isSheafFor_arrows`: a criterion for
  surjectivity on the sections over an object.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w' w u v r m

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C] {F G : Cᵒᵖ ⥤ Type w} (θ : F ⟶ G)

/-- A locally injective morphism of presheaves is injective on the sections over `Z` if the source
is separated for the covering sieves of `Z`. -/
theorem injective_app_of_isSeparatedFor (J : GrothendieckTopology C) (Z : C)
    (hloc : ∀ x y : F.obj (op Z), θ.app (op Z) x = θ.app (op Z) y →
      ∃ S : Sieve Z, S ∈ J Z ∧ ∀ ⦃V : C⦄ (f : V ⟶ Z), S f → F.map f.op x = F.map f.op y)
    (hsep : ∀ S : Sieve Z, S ∈ J Z → Presieve.IsSeparatedFor F (S : Presieve Z)) :
    Function.Injective (θ.app (op Z)) := fun x y hxy ↦ by
  obtain ⟨S, hS, h⟩ := hloc x y hxy
  exact (hsep S hS).ext fun {_} {f} hf ↦ h f hf

/-- Let `F` satisfy the sheaf condition for a covering of `W`, let `G` be separated for it, and let
`θ : F ⟶ G` be injective on the fibre products of the members. A section of `G` over `W` that lifts
to `F` on the members lifts to `F` over `W`. -/
theorem exists_app_eq_of_isSheafFor_arrows {W : C} {I : Type w'} {Y : I → C} (g : ∀ i, Y i ⟶ W)
    [(Presieve.ofArrows Y g).HasPairwisePullbacks]
    (hF : Presieve.IsSheafFor F (Presieve.ofArrows Y g))
    (hG : Presieve.IsSeparatedFor G (Presieve.ofArrows Y g))
    (hinj : ∀ i j, Function.Injective (θ.app (op (pullback (g i) (g j)))))
    {n : G.obj (op W)}
    (hn : ∀ i, ∃ s : F.obj (op (Y i)), θ.app (op (Y i)) s = G.map (g i).op n) :
    ∃ t : F.obj (op W), θ.app (op W) t = n := by
  choose s hs using hn
  rw [Presieve.isSheafFor_arrows_iff_pullbacks] at hF
  obtain ⟨t, ht, -⟩ := hF s fun i j ↦ hinj i j (by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hs, hs,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← op_comp, ← op_comp, pullback.condition])
  refine ⟨t, hG.ext fun {Z} {f} hf ↦ ?_⟩
  obtain ⟨i⟩ := hf
  rw [← NatTrans.naturality_apply, ht i, hs i]

/-- Let `θ : F ⟶ G` be locally injective. It is surjective on the sections over `W` if every section
of `G` over `W` lifts to `F` on the members of a covering for which `F` satisfies the sheaf
condition and `G` is separated, and `F` is separated on the fibre products of the members. -/
theorem surjective_app_of_forall_exists_isSheafFor_arrows (J : GrothendieckTopology C) {W : C}
    (hloc : ∀ (Z : C) (x y : F.obj (op Z)), θ.app (op Z) x = θ.app (op Z) y →
      ∃ S : Sieve Z, S ∈ J Z ∧ ∀ ⦃V : C⦄ (f : V ⟶ Z), S f → F.map f.op x = F.map f.op y)
    (h : ∀ n : G.obj (op W), ∃ (I : Type w') (Y : I → C) (g : ∀ i, Y i ⟶ W),
      ∃ _ : (Presieve.ofArrows Y g).HasPairwisePullbacks,
        Presieve.IsSheafFor F (Presieve.ofArrows Y g) ∧
          Presieve.IsSeparatedFor G (Presieve.ofArrows Y g) ∧
          (∀ (i j : I) (S : Sieve (pullback (g i) (g j))), S ∈ J (pullback (g i) (g j)) →
            Presieve.IsSeparatedFor F (S : Presieve (pullback (g i) (g j)))) ∧
          ∀ i, ∃ s : F.obj (op (Y i)), θ.app (op (Y i)) s = G.map (g i).op n) :
    Function.Surjective (θ.app (op W)) := fun n ↦ by
  obtain ⟨I, Y, g, hpb, hF, hG, hsep, hn⟩ := h n
  exact exists_app_eq_of_isSheafFor_arrows θ g hF hG
    (fun i j ↦ injective_app_of_isSeparatedFor θ J _ (hloc _) (hsep i j)) hn

end CategoryTheory.Presheaf
