/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/Absolute.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Composition
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.RingTheory.PseudoCoherentMap.Defs

/-!
# Relative pseudo-coherence over a pseudo-coherent ring map

An object of `D(A)` is *`m`-pseudo-coherent relative to `R`* if it is `m`-pseudo-coherent over every
polynomial ring `R[x₁, …, x_n]` that surjects onto `A`
(`PseudoCoherence.IsRelativelyPseudoCoherentFrom`). If `R → A` is a pseudo-coherent ring map, this
holds exactly when the object is `m`-pseudo-coherent over `A`
(`DCAG.PseudoCoherence.IsPseudoCoherentFrom`), and the same for pseudo-coherence.

## Main results

* `PseudoCoherence.relativelyPseudoCoherent_iff_pseudoCoherent`: the two equivalences.

## References

* [The Stacks Project, Lemma 15.83.11 (0DHQ)](https://stacks.math.columbia.edu/tag/0DHQ)
-/

@[expose] public section

open CategoryTheory
open DCAG.PseudoCoherence

namespace PseudoCoherence

universe u

attribute [local instance] HasDerivedCategory.standard


private lemma isPseudoCoherent_iff_of_iso
    {S : Type u} [Ring S] {K L : DerivedCategory (ModuleCat.{u} S)} (e : K ≅ L) :
    IsPseudoCoherent K ↔ IsPseudoCoherent L :=
  ⟨fun h ↦ h.ofIso e, fun h ↦ h.ofIso e.symm⟩

private lemma isModulePseudoCoherent_restrictScalars_ringEquiv
    {S : Type u} {T : Type u} [Ring S] [Ring T] (e : S ≃+* T) :
    IsModulePseudoCoherent (R := S)
      ((ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of T T)) := by
  let e' : S ≃ₗ[S] (ModuleCat.restrictScalars e.toRingHom).obj (ModuleCat.of T T) :=
    { e.toAddEquiv with map_smul' := fun r s ↦ e.map_mul r s }
  have := Module.Finite.equiv e'
  have := Module.Free.of_equiv e'
  exact isModulePseudoCoherent_of_finite_free _

/-- Over `A` itself the empty polynomial presentation is available, so relative
`m`-pseudo-coherence over `A` is `m`-pseudo-coherence. -/
private lemma selfRelativePseudoCoherentFrom_iff
    {A : Type u} [CommRing A] (L : CochainComplex (ModuleCat.{u} A) ℤ) (m : ℤ) :
    IsRelativelyPseudoCoherentFrom (R := A) (DerivedCategory.Q.obj L) m ↔
      IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m := by
  let e : MvPolynomial (Fin 0) A ≃ₐ[A] A := MvPolynomial.isEmptyAlgEquiv A (Fin 0)
  let f : MvPolynomial (Fin 0) A →ₐ[A] A := e.toAlgHom
  let F := ModuleCat.restrictScalars.{u} f.toRingHom
  have hModule : IsModulePseudoCoherent (R := MvPolynomial (Fin 0) A)
      ((ModuleCat.restrictScalars f.toRingHom).obj (ModuleCat.of A A)) :=
    isModulePseudoCoherent_restrictScalars_ringEquiv e.toRingEquiv
  have hRestriction :=
    (pseudoCoherentFrom_and_pseudoCoherent_iff_restrictScalars.{u, u, u}
      f.toRingHom hModule L m).1
  have hPresentation :
      IsPseudoCoherentFrom (F.mapDerivedCategory.obj (DerivedCategory.Q.obj L)) m ↔
        IsPseudoCoherentFrom (DerivedCategory.Q.obj L) m :=
    (isPseudoCoherentFrom_iso_iff (F.mapDerivedCategoryFactors.app L) m).trans
      hRestriction.symm
  exact ⟨fun h ↦ hPresentation.mp (h 0 f e.surjective), fun h ↦
    (isPseudoCoherentFrom_polynomialPresentation_independent
      (DerivedCategory.Q.obj L) m).1.mp ⟨0, f, e.surjective, hPresentation.mpr h⟩⟩

/-- Over `A` itself relative pseudo-coherence is pseudo-coherence. -/
private lemma selfRelativePseudoCoherent_iff
    {A : Type u} [CommRing A] (L : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsRelativelyPseudoCoherent (R := A) (DerivedCategory.Q.obj L) ↔
      IsPseudoCoherent (DerivedCategory.Q.obj L) := by
  rw [IsRelativelyPseudoCoherent, pseudoCoherent_iff_all (DerivedCategory.Q.obj L)]
  exact forall_congr' fun m ↦ selfRelativePseudoCoherentFrom_iff L m

/-- Relative `m`-pseudo-coherence over `R` is invariant under isomorphism in `D(A)`. -/
lemma isRelativelyPseudoCoherentFrom_iff_of_iso
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L) (m : ℤ) :
    IsRelativelyPseudoCoherentFrom (R := R) K m ↔
      IsRelativelyPseudoCoherentFrom (R := R) L m :=
  forall_congr' fun _ ↦ forall_congr' fun f ↦ imp_congr_right fun _ ↦
    isPseudoCoherentFrom_iso_iff
      ((ModuleCat.restrictScalars.{u} f.toRingHom).mapDerivedCategory.mapIso e) m

private lemma isRelativelyPseudoCoherent_iff_of_iso
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FiniteType R A] {K L : DerivedCategory (ModuleCat.{u} A)} (e : K ≅ L) :
    IsRelativelyPseudoCoherent (R := R) K ↔ IsRelativelyPseudoCoherent (R := R) L :=
  forall_congr' fun m ↦ isRelativelyPseudoCoherentFrom_iff_of_iso e m

/-- Stacks 0DHQ. Let `R → A` be a pseudo-coherent ring map. An object of `D(A)` is
`m`-pseudo-coherent relative to `R` exactly when it is `m`-pseudo-coherent, and it is
pseudo-coherent relative to `R` exactly when it is pseudo-coherent. -/
@[stacks 0DHQ]
theorem relativelyPseudoCoherent_iff_pseudoCoherent
    {R : Type u} {A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    (hRA : Algebra.PseudoCoherent R A)
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) :
    (IsRelativelyPseudoCoherentFrom (R := R) K m ↔ IsPseudoCoherentFrom K m) ∧
    (IsRelativelyPseudoCoherent (R := R) K ↔ IsPseudoCoherent K) := by
  let L := (DerivedCategory.Q (C := ModuleCat.{u} A)).objPreimage K
  let e := (DerivedCategory.Q (C := ModuleCat.{u} A)).objObjPreimageIso K
  have hcomp := relativelyPseudoCoherent_iff_of_comp (R := R) (A := A) (B := A)
    (Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent.mp hRA)
    (DerivedCategory.Q.obj L) m
  exact ⟨(isRelativelyPseudoCoherentFrom_iff_of_iso e m).symm.trans
      (hcomp.1.symm.trans
        ((selfRelativePseudoCoherentFrom_iff L m).trans (isPseudoCoherentFrom_iso_iff e m))),
    (isRelativelyPseudoCoherent_iff_of_iso e).symm.trans
      (hcomp.2.symm.trans
        ((selfRelativePseudoCoherent_iff L).trans (isPseudoCoherent_iff_of_iso e)))⟩

end PseudoCoherence
