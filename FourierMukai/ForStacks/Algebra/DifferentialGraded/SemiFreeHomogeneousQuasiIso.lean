/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.DifferentialGraded.HomogeneousMapComp
public import FourierMukai.ForStacks.Algebra.DifferentialGraded.SemiFreeOrthogonal

/-!
# Homogeneous maps out of a semi-free module and quasi-isomorphisms

For a semi-free differential graded module `F` and a quasi-isomorphism `β : U ⟶ V`, composition
with `β` is surjective and injective on the cohomology of the homogeneous maps out of `F`:
[Avr98, Proposition 1.3.2], the statement on `Hom`, on elements.

## Main definitions

* `DifferentialGradedModule.homogeneousMapClass`: the morphism `F ⟶ U⟦n⟧` of the homotopy
  category attached to a closed homogeneous map of degree `n`.

## Main results

* `DifferentialGradedModule.IsSemiFree.exists_homogeneousMap_comp_sub_eq_differential`,
  `DifferentialGradedModule.IsSemiFree.exists_homogeneousMapDifferential_eq`: surjectivity and
  injectivity on cohomology.

## Implementation notes

`DifferentialGradedModule.IsSemiFree.bijective_comp_of_quasiIso`, on the morphisms `F ⟶ U⟦n⟧` of
the homotopy category, is read on homogeneous maps by AxiomMath's dictionary of Stacks Tag 09LC:
`DifferentialGradedModule.General.homOfClosed` (a closed homogeneous map of degree `n` is a
homomorphism into the `n`-th shift),
`DifferentialGradedModule.homotopic_zero_iff_exists_homogeneousMapDifferential` (it is
null-homotopic exactly when it is a coboundary) and the natural isomorphism
`DifferentialGradedModule.quotientShiftIso` between the class of a shift and the shift of a
class.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Proposition 1.3.2.
* [Stacks Project, Tag 09LC](https://stacks.math.columbia.edu/tag/09LC)

## Tags

differential graded module, semi-free, quasi-isomorphism, homogeneous map
-/

@[expose] public section

universe u v w

open CategoryTheory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R] {B : DifferentialGradedAlgebra.{u, v} R}

section HomogeneousMapClass

variable {F U V : DifferentialGradedModule.{u, v, w} B} {n : ℤ}

/-- The morphism `F ⟶ U⟦n⟧` of the homotopy category attached to a closed homogeneous map
`F → U` of degree `n` (Stacks Tag 09LC): the class of the homomorphism into the `n`-th shift
with the same underlying map. -/
noncomputable def homogeneousMapClass (f : HomogeneousMap B F U n)
    (hf : homogeneousMapDifferential B f = 0) :
    (toHomotopyCategory B).obj F ⟶ ((toHomotopyCategory B).obj U)⟦n⟧ :=
  (toHomotopyCategory B).map (General.homOfClosed B F U f hf) ≫ (quotientShiftIso U n).hom

/-- Every morphism `F ⟶ U⟦n⟧` of the homotopy category is the class of a closed homogeneous map
of degree `n`. -/
theorem exists_homogeneousMapClass_eq
    (α : (toHomotopyCategory B).obj F ⟶ ((toHomotopyCategory B).obj U)⟦n⟧) :
    ∃ (f : HomogeneousMap B F U n) (hf : homogeneousMapDifferential B f = 0),
      homogeneousMapClass f hf = α := by
  obtain ⟨g, hg⟩ := (toHomotopyCategory B).map_surjective (α ≫ (quotientShiftIso U n).inv)
  have hcl : homogeneousMapDifferential B
      (⟨g.toFun, General.toFun_mem_homogeneousMapSubmodule B F U g⟩ : HomogeneousMap B F U n) =
        0 :=
    (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift B F U n _).2 ⟨g, rfl⟩
  refine ⟨_, hcl, ?_⟩
  rw [homogeneousMapClass, ← General.eq_homOfClosed B F U _ hcl g rfl, hg, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- Two closed homogeneous maps of degree `n` have the same class in the homotopy category
exactly when their difference is the differential of a homogeneous map of degree `n - 1`. -/
theorem homogeneousMapClass_eq_iff {f f' : HomogeneousMap B F U n}
    (hf : homogeneousMapDifferential B f = 0) (hf' : homogeneousMapDifferential B f' = 0) :
    homogeneousMapClass f hf = homogeneousMapClass f' hf' ↔
      ∃ g : HomogeneousMap B F U (n - 1), (homogeneousMapDifferential B g).1 = f.1 - f'.1 := by
  have hF : (General.homOfClosed B F U f hf - General.homOfClosed B F U f' hf').toFun =
      (f - f').1 := by
    rw [Hom.hom_sub_toFun, General.homOfClosed_toFun, General.homOfClosed_toFun]
    rfl
  rw [homogeneousMapClass, homogeneousMapClass, cancel_mono, ← sub_eq_zero, ← Functor.map_sub,
    show (toHomotopyCategory B).map _ = 0 ↔ Homotopic _ 0 from
      CategoryTheory.Quotient.functor_map_eq_iff (homotopyRel B) _ 0,
    homotopic_zero_iff_exists_homogeneousMapDifferential B (f - f') _ hF]
  rfl

/-- The class of the composite of a closed homogeneous map with a homomorphism `φ` of
differential graded modules is the composite of its class with the shift of the class of `φ`. -/
theorem homogeneousMapClass_compHomogeneousMap (φ : U ⟶ V) {f : HomogeneousMap B F U n}
    (hf : homogeneousMapDifferential B f = 0) :
    homogeneousMapClass (φ.compHomogeneousMap f)
        (φ.homogeneousMapDifferential_compHomogeneousMap_eq_zero hf) =
      homogeneousMapClass f hf ≫ ((toHomotopyCategory B).map φ)⟦n⟧' := by
  have h : General.homOfClosed B F V (φ.compHomogeneousMap f)
      (φ.homogeneousMapDifferential_compHomogeneousMap_eq_zero hf) =
        ((General.homOfClosed B F U f hf : F ⟶ shift U n) ≫ shiftMap φ n : F ⟶ shift V n) :=
    (General.eq_homOfClosed B F V _ _ _ (LinearMap.ext fun x ↦ by
      rw [Hom.comp_toFun_apply, shiftMap_toFun, General.homOfClosed_toFun,
        Hom.compHomogeneousMap_val, LinearMap.comp_apply])).symm
  rw [homogeneousMapClass, homogeneousMapClass, h, Functor.map_comp, Category.assoc,
    Category.assoc, quotient_map_shiftMap_comp_quotientShiftIso]

end HomogeneousMapClass

section SemiFree

variable {F U V : DifferentialGradedModule.{u, v, w} B} {n : ℤ}

/-- **Proposition 1.3.2** [Avr98] on homogeneous maps, surjectivity on cohomology: for a
semi-free module `F` and a quasi-isomorphism `β : U ⟶ V`, every closed homogeneous map
`f' : F → V` of degree `n` is `β ∘ f` for a closed homogeneous map `f : F → U` of degree `n`, up
to the differential of a homogeneous map of degree `n - 1`. -/
theorem IsSemiFree.exists_homogeneousMap_comp_sub_eq_differential [F.IsSemiFree]
    (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) (β : U ⟶ V)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) {f' : HomogeneousMap B F V n}
    (hf' : homogeneousMapDifferential B f' = 0) :
    ∃ f : HomogeneousMap B F U n, homogeneousMapDifferential B f = 0 ∧
      ∃ g : HomogeneousMap B F V (n - 1),
        (homogeneousMapDifferential B g).1 = f'.1 - β.toFun ∘ₗ f.1 := by
  obtain ⟨α, hα⟩ := (IsSemiFree.bijective_comp_of_quasiIso hB β hβq n).2
    (homogeneousMapClass f' hf')
  obtain ⟨f, hf, rfl⟩ := exists_homogeneousMapClass_eq α
  exact ⟨f, hf, (homogeneousMapClass_eq_iff hf'
    (β.homogeneousMapDifferential_compHomogeneousMap_eq_zero hf)).1
      (hα.symm.trans (homogeneousMapClass_compHomogeneousMap β hf).symm)⟩

/-- **Proposition 1.3.2** [Avr98] on homogeneous maps, injectivity on cohomology: for a
semi-free module `F` and a quasi-isomorphism `β : U ⟶ V`, a closed homogeneous map `f : F → U`
of degree `n` whose composite `β ∘ f` is the differential of a homogeneous map of degree `n - 1`
is the differential of a homogeneous map of degree `n - 1`. -/
theorem IsSemiFree.exists_homogeneousMapDifferential_eq [F.IsSemiFree]
    (hB : ∀ k : ℤ, 0 < k → B.grading k = ⊥) (β : U ⟶ V)
    (hβq : QuasiIso ((forgetToCochainComplex B).map β)) {f : HomogeneousMap B F U n}
    (hf : homogeneousMapDifferential B f = 0) {g' : HomogeneousMap B F V (n - 1)}
    (hg' : (homogeneousMapDifferential B g').1 = β.toFun ∘ₗ f.1) :
    ∃ g : HomogeneousMap B F U (n - 1), (homogeneousMapDifferential B g).1 = f.1 := by
  have h0 : homogeneousMapDifferential B (0 : HomogeneousMap B F U n) = 0 :=
    Subtype.ext (by simp)
  have hc := (homogeneousMapClass_eq_iff
    (β.homogeneousMapDifferential_compHomogeneousMap_eq_zero hf)
    (β.homogeneousMapDifferential_compHomogeneousMap_eq_zero h0)).2 ⟨g', by rw [hg']; simp⟩
  rw [homogeneousMapClass_compHomogeneousMap β hf, homogeneousMapClass_compHomogeneousMap β h0]
    at hc
  obtain ⟨g, hg⟩ := (homogeneousMapClass_eq_iff hf h0).1
    ((IsSemiFree.bijective_comp_of_quasiIso hB β hβq n).1 hc)
  exact ⟨g, by simpa using hg⟩

end SemiFree

end DifferentialGradedModule
