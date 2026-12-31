/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteUnionRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; names of modules. It was
changed by Pat Lank in 2026.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchematicLocus

/-!
# Finite unions of representable open subspaces

The union of finitely many representable open subspaces of an algebraic space is a representable
open subspace.

## Main results

* `AlgebraicGeometry.Space.isRepresentable_sheafify_iSup_of_finite`,
  `AlgebraicGeometry.Space.isOpenSubspace_sheafify_iSup_of_finite`: the union of a finite family.
* `AlgebraicGeometry.Space.isRepresentable_sheafify_sup`,
  `AlgebraicGeometry.Space.isOpenSubspace_sheafify_sup`: the union of two subspaces.

## References

* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03XW](https://stacks.math.columbia.edu/tag/03XW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- A finite type is smaller than the cofinality of the bound of a big fppf site. -/
theorem mk_lt_cutoff_ord_cof_of_finite (B : BigFppfSite.{u}) (ι : Type u) [Finite ι] :
    Cardinal.mk ι < B.cutoff.ord.cof :=
  (Cardinal.lt_aleph0_of_finite ι).trans B.aleph0_lt_cutoff_cof

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The union of a finite non-empty family of representable open subspaces of a sheaf on the big
fppf site of $S$ is representable. The union is the sheafification of the union of the subfunctors.
-/
theorem isRepresentable_sheafify_iSup_of_finite
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} [Nonempty ι] [Finite ι] (X : ι → Subfunctor F)
    (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) :
    ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable :=
  isRepresentable_sheafify_iSup B S hS hF (mk_lt_cutoff_ord_cof_of_finite B ι) X hXopen hXrep

/-- The union of a finite non-empty family of representable open subspaces of a sheaf on the big
fppf site of $S$ is an open subspace. -/
theorem isOpenSubspace_sheafify_iSup_of_finite
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {ι : Type u} [Nonempty ι] [Finite ι] (X : ι → Subfunctor F)
    (hXopen : ∀ i, IsOpenImmersion B S hS (X i).ι)
    (hXrep : ∀ i, (X i).toFunctor.IsRepresentable) :
    IsOpenSubspace B S hS ((⨆ i, X i).sheafify (BigFppfOver.topology B S hS)) :=
  isOpenSubspace_sheafify_iSup B S hS hF (mk_lt_cutoff_ord_cof_of_finite B ι) X hXopen hXrep

/-- The supremum of the family `G`, `H` indexed by two elements is `G ⊔ H`. -/
private theorem iSup_uliftBool_eq_sup (G H : Subfunctor F) :
    (⨆ i : ULift.{u} Bool, bif i.down then G else H) = G ⊔ H :=
  le_antisymm (iSup_le fun i ↦ by rcases i with ⟨b⟩; cases b <;> simp)
    (sup_le (le_iSup_of_le (ULift.up true) (by simp))
      (le_iSup_of_le (ULift.up false) (by simp)))

/-- A property of `G` and `H` holds for each member of the family indexed by two elements. -/
private theorem forall_uliftBool_cond {P : Subfunctor F → Prop} {G H : Subfunctor F}
    (hG : P G) (hH : P H) : ∀ i : ULift.{u} Bool, P (bif i.down then G else H) := by
  rintro ⟨_ | _⟩
  exacts [hH, hG]

/-- The union of two representable open subspaces of a sheaf on the big fppf site of $S$ is
representable. -/
theorem isRepresentable_sheafify_sup
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) {G H : Subfunctor F}
    (hG : IsOpenImmersion B S hS G.ι) (hH : IsOpenImmersion B S hS H.ι)
    (hGr : G.toFunctor.IsRepresentable) (hHr : H.toFunctor.IsRepresentable) :
    ((G ⊔ H).sheafify (BigFppfOver.topology B S hS)).toFunctor.IsRepresentable := by
  rw [← iSup_uliftBool_eq_sup G H]
  exact isRepresentable_sheafify_iSup_of_finite hF _
    (forall_uliftBool_cond (P := fun K ↦ IsOpenImmersion B S hS K.ι) hG hH)
    (forall_uliftBool_cond (P := fun K ↦ K.toFunctor.IsRepresentable) hGr hHr)

/-- The union of two representable open subspaces of a sheaf on the big fppf site of $S$ is an open
subspace. -/
theorem isOpenSubspace_sheafify_sup
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F) {G H : Subfunctor F}
    (hG : IsOpenImmersion B S hS G.ι) (hH : IsOpenImmersion B S hS H.ι)
    (hGr : G.toFunctor.IsRepresentable) (hHr : H.toFunctor.IsRepresentable) :
    IsOpenSubspace B S hS ((G ⊔ H).sheafify (BigFppfOver.topology B S hS)) := by
  rw [← iSup_uliftBool_eq_sup G H]
  exact isOpenSubspace_sheafify_iSup_of_finite hF _
    (forall_uliftBool_cond (P := fun K ↦ IsOpenImmersion B S hS K.ι) hG hH)
    (forall_uliftBool_cond (P := fun K ↦ K.toFunctor.IsRepresentable) hGr hHr)

end AlgebraicGeometry.Space

end
