/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# The size of a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.size`: the size of a scheme.

## Main results

* `AlgebraicGeometry.Scheme.aleph0_le_size`, `AlgebraicGeometry.Scheme.mk_affineOpens_le_size`,
  `AlgebraicGeometry.Scheme.mk_sections_le_size`: the cardinals that the size bounds by definition.
* `AlgebraicGeometry.Scheme.mk_stalk_le_size`: the size bounds the cardinality of the stalks.

## References

* [Stacks Project, Section 000H](https://stacks.math.columbia.edu/tag/000H)
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Cardinal

namespace AlgebraicGeometry

/-- The size of a scheme `S` is the maximum of `ℵ₀`, the number of affine opens of `S`, and the
supremum of the cardinalities of the rings of sections over affine opens ([Stacks, Section 000H]).
-/
@[stacks 000H "the size of a scheme"]
noncomputable def Scheme.size (S : Scheme.{u}) : Cardinal.{u} :=
  max Cardinal.aleph0
    (max (Cardinal.mk S.affineOpens)
      (⨆ U : S.affineOpens, Cardinal.mk Γ(S, U.1)))

/-- The size of a scheme is infinite. -/
theorem Scheme.aleph0_le_size (S : Scheme.{u}) : ℵ₀ ≤ S.size :=
  le_max_left _ _

/-- The number of affine opens of a scheme is at most its size. -/
theorem Scheme.mk_affineOpens_le_size (S : Scheme.{u}) : #S.affineOpens ≤ S.size :=
  (le_max_left _ _).trans (le_max_right _ _)

/-- The cardinality of the ring of sections over an affine open is at most the size of the scheme.
-/
theorem Scheme.mk_sections_le_size (S : Scheme.{u}) (U : S.affineOpens) :
    #Γ(S, U.1) ≤ S.size :=
  (le_ciSup bddAbove_of_small U).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- The cardinality of a stalk is at most the size of the scheme. -/
theorem Scheme.mk_stalk_le_size (S : Scheme.{u}) (x : S) :
    Cardinal.mk (S.presheaf.stalk x) ≤ S.size := by
  let I : Type u := {V : S.affineOpens // x ∈ V.1}
  let g : (i : I) × S.presheaf.obj (Opposite.op i.1.1) → S.presheaf.stalk x :=
    fun i ↦ (ConcreteCategory.hom (S.presheaf.germ i.1.1 x i.1.2)) i.2
  have hg : Function.Surjective g := by
    intro r
    obtain ⟨V, hxV, hV, s, hs⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis S.isBasis_affineOpens S.presheaf x r
    exact ⟨⟨⟨⟨V, hV⟩, hxV⟩, s⟩, hs⟩
  calc
    Cardinal.mk (S.presheaf.stalk x) ≤
        Cardinal.mk ((i : I) × S.presheaf.obj (Opposite.op i.1.1)) :=
      Cardinal.mk_le_of_surjective hg
    _ = Cardinal.sum (fun i : I ↦ Cardinal.mk (S.presheaf.obj (Opposite.op i.1.1))) :=
      Cardinal.mk_sigma _
    _ ≤ Cardinal.mk I * ⨆ i : I, Cardinal.mk (S.presheaf.obj (Opposite.op i.1.1)) :=
      Cardinal.sum_le_mk_mul_iSup _
    _ ≤ S.size * S.size :=
      mul_le_mul' ((Cardinal.mk_subtype_le _).trans S.mk_affineOpens_le_size)
        (ciSup_le' fun i ↦ S.mk_sections_le_size i.1)
    _ = S.size := Cardinal.mul_eq_self S.aleph0_le_size

end AlgebraicGeometry
