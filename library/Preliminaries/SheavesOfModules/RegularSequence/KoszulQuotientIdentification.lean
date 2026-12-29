/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularSequence/KoszulQuotientIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulResolutionOfIdealSheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule

/-!
# The quotient computed by a Koszul complex is the quotient by the ideal sheaf

Let `X` be a ringed space, let `J ⊆ O_X` be a sheaf of ideals and let `f₁, …, f_r` be global
sections of `O_X` which generate `J`. The Koszul complex of the morphism `φ : (O_X)ʳ ⟶ O_X`
they define has degree-zero homology the cokernel of `φ`, whereas the quotient of the structure
sheaf by the ideal sheaf is the cokernel of the inclusion `J ↪ O_X`. This file identifies the
two:

`coker(φ) ≅ O_X/J`.

A morphism and the inclusion of its image have the same cokernel, and the hypothesis that the
`fᵢ` generate `J` says exactly that the image of `φ` is `J`. Rather than constructing the image,
the identification is obtained from the two vanishing statements which characterise it: the
composite `(O_X)ʳ ⟶ O_X ↠ O_X/J` is zero because each `fᵢ` is a section of `J`, and the
composite `J ↪ O_X ↠ coker(φ)` is zero because every section of `J` is, near every point of its
domain, an honest `O_X`-combination of the `fᵢ`. Each vanishing produces a map between the two
cokernels by the universal property, and the two maps are mutually inverse because the quotient
maps are epimorphisms.

## Implementation notes

The free sheaf of modules on `r` generators is `SheafOfModules.free (ULift (Fin r))`, a
sheafified coproduct of copies of the structure sheaf; a local section of it is only *locally* a
combination of the tautological generators, so nothing is computed by unfolding it. Every
statement about the morphism out of it is therefore reduced to the tautological generators,
either through the universal property of the coproduct (`SheafOfModules.isColimitFreeCofan`) or
through the inclusions `SheafOfModules.ιFree`, whose composites with the morphism are given by
`DCAG.SheafOfModules.ιFree_comp_freeHomEquiv_symm`.

The two cokernels live in the category of modules over the structure sheaf of rings, which has
two spellings: `(sheafCompose J (forget₂ CommRingCat RingCat)).obj X.sheaf`, used by the ideal
sheaf, and the reducible `toRingCat J X.sheaf`, used by the Koszul development. They are the
same sheaf of rings, but only the second has a presheaf which is syntactically a composite, and
instance synthesis distinguishes them. The work below is therefore done in the first spelling,
through `sectionsHom`, which is the Koszul morphism of
`DCAG.RegularSequence.koszulHomOfSections` written there; the two agree definitionally, which
is `sectionsHom_eq_koszulHomOfSections`.

The local form of generation is proved from the germwise description
`mem_generatedIdealOn_iff`: the germ of the section is a finite combination of the germs of the
`fᵢ`, the coefficients of that combination are germs of sections on a common neighbourhood, and
two sections with the same germ at a point agree on a smaller neighbourhood.

## References

* [Stacks Project, Tag 0622](https://stacks.math.columbia.edu/tag/0622)
* [Stacks Project, Tag 063D](https://stacks.math.columbia.edu/tag/063D)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.RingedSpace

universe u v₁ u₁

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

open DCAG.AlgebraicGeometry.QuasiRegular DCAG.RegularSequence DCAG.SheafOfModules

/-! ### Local generation -/

/-- **Finitely many germs at a point are simultaneously represented on one neighbourhood.** The
neighbourhood is obtained by intersecting one neighbourhood for each index, which is why the
indices are taken from a finite set rather than from the whole index type. -/
theorem exists_common_germ_presheaf {X : TopCat.{u}} (F : TopCat.Presheaf CommRingCat.{u} X)
    (x : X) {ι : Type*} (G : ι → F.stalk x) (t : Finset ι) :
    ∃ (U : Opens X) (hx : x ∈ U) (σ : ι → F.obj (op U)),
      ∀ i ∈ t, F.germ U x hx (σ i) = G i := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨⊤, trivial, fun _ => 0, by simp⟩
  | insert i t hi ih =>
    obtain ⟨U₁, hx₁, σ₁, hσ₁⟩ := ih
    obtain ⟨U₂, hx₂, s₂, hs₂⟩ := F.exists_germ_eq (G i)
    refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩,
      Function.update (fun k => F.map (homOfLE (inf_le_left (a := U₁) (b := U₂))).op (σ₁ k)) i
        (F.map (homOfLE (inf_le_right (a := U₁) (b := U₂))).op s₂), ?_⟩
    intro k hk
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self]
      exact (F.germ_res_apply _ x _ s₂).trans hs₂
    · rw [Function.update_of_ne hki]
      exact (F.germ_res_apply _ x _ (σ₁ k)).trans (hσ₁ k (by simpa [hki] using hk))

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
