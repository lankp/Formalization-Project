/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/Presheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace

/-!
# The quotient presheaf of a pre-relation

Let `Z` be a presheaf on the big fppf site of a scheme `S` and `j : R ⟶ U ×_Z U` a pre-relation over
`Z`.  The quotient presheaf sends `T` to the quotient of `U(T)` by the equivalence relation that the
pairs `(t(r), s(r))` with `r ∈ R(T)` generate.

## Main definitions

* `AlgebraicGeometry.Space.quotientPresheaf`: the coequalizer of the target and source maps.

## Main results

* `AlgebraicGeometry.Space.exists_quotientPresheaf_obj_equiv`: its sections.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043C, 044I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

variable {site : BigFppfSite.{u}} {S : Scheme.{u}} {hS : site.Contains S}
  {Z : (BigFppfOver site S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- **Stacks 044I.** The quotient presheaf of `U` by a pre-relation: the coequalizer of its target
and source maps. -/
@[stacks 044I "the presheaf"]
noncomputable def quotientPresheaf (j : PreRelation R U) :
    (BigFppfOver site S hS)ᵒᵖ ⥤ Type u :=
  coequalizer j.target.left j.source.left

/-- **Stacks 044I.** The sections of the quotient presheaf over `T` are the quotient of `U(T)` by
the relation of being the target and the source of one element of `R(T)`; the class of `x`
corresponds to the class of `x`. -/
@[stacks 044I "pointwise quotient"]
theorem exists_quotientPresheaf_obj_equiv (j : PreRelation R U) (T : BigFppfOver site S hS) :
    ∃ e : (quotientPresheaf j).obj (op T) ≃
        Quot (fun x y : U.left.obj (op T) ↦
          ∃ r : R.left.obj (op T),
            j.target.left.app (op T) r = x ∧
            j.source.left.app (op T) r = y),
      ∀ x, e ((coequalizer.π j.target.left j.source.left).app (op T) x) =
        Quot.mk _ x := by
  let E := (evaluation (BigFppfOver site S hS)ᵒᵖ (Type u)).obj (op T)
  let i : (quotientPresheaf j).obj (op T) ≅ Function.Coequalizer (E.map j.target.left)
    (E.map j.source.left) :=
    (PreservesCoequalizer.iso E j.target.left j.source.left).symm ≪≫ Types.coequalizerIso _ _
  have hi : E.map (coequalizer.π j.target.left j.source.left) ≫ i.hom =
      ↾(Function.Coequalizer.mk (E.map j.target.left) (E.map j.source.left)) :=
    (map_π_preserves_coequalizer_inv_assoc E _ _ _).trans (Types.coequalizerIso_π_comp_hom _ _)
  have h (x y : U.left.obj (op T)) :
      Function.Coequalizer.Rel (E.map j.target.left) (E.map j.source.left) x y ↔
        ∃ r : R.left.obj (op T), j.target.left.app (op T) r = x ∧ j.source.left.app (op T) r = y :=
    ⟨fun ⟨r⟩ ↦ ⟨r, rfl, rfl⟩, by rintro ⟨r, rfl, rfl⟩; exact .intro r⟩
  exact ⟨i.toEquiv.trans (Quot.congrRight h),
    fun x ↦ congrArg (Quot.congrRight h) (ConcreteCategory.congr_hom hi x)⟩

end AlgebraicGeometry.Space

end
