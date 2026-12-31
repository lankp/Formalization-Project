/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/PseudoCoherentMap/Quotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.MoreOnAlgebra.Absolute
public import Preliminaries.MoreOnAlgebra.Flat
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Finite
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Pseudo-coherence of a quotient of a flat algebra of finite presentation

## Main results

* `Algebra.pseudoCoherent_quotient_iff_isModulePseudoCoherent`: for `B` flat of finite presentation
  over `A`, the map `A → B ⧸ I` is pseudo-coherent if and only if the `B`-module `I` is.
* `DCAG.PseudoCoherence.isModulePseudoCoherent_ideal_iff_quotient`: an ideal `I` of `B` is a
  pseudo-coherent module if and only if `B ⧸ I` is.

## References

* [Stacks Project, Tag 0697](https://stacks.math.columbia.edu/tag/0697)
* [Stacks Project, Tag 0673](https://stacks.math.columbia.edu/tag/0673)
* [Stacks Project, Tag 0DHQ](https://stacks.math.columbia.edu/tag/0DHQ)
* [Stacks Project, Tag 064V](https://stacks.math.columbia.edu/tag/064V)
* [Stacks Project, Tag 067J](https://stacks.math.columbia.edu/tag/067J)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DCAG.PseudoCoherence PseudoCoherence

universe u

namespace DCAG.PseudoCoherence

attribute [local instance] HasDerivedCategory.standard

/-- A ring is pseudo-coherent as a module over itself. -/
private lemma isModulePseudoCoherent_self (B : Type u) [CommRing B] :
    IsModulePseudoCoherent (R := B) B :=
  ⟨(CochainComplex.singleFunctor (ModuleCat.{u} B) 0).obj (ModuleCat.of B B),
    (isBoundedFiniteFree_single _ 0).isBoundedAboveFiniteFree, ⟨Iso.refl _⟩⟩

/-- The sequence `0 → I → B → B ⧸ I → 0`. -/
private def idealShortComplex {B : Type u} [CommRing B] (I : Ideal B) :
    ShortComplex (ModuleCat.{u} B) :=
  ShortComplex.mk (ModuleCat.ofHom I.subtype)
    (ModuleCat.ofHom (Ideal.Quotient.mkₐ B I).toLinearMap)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ Ideal.Quotient.eq_zero_iff_mem.mpr x.property))

/-- The sequence `0 → I → B → B ⧸ I → 0` is exact. -/
private lemma shortExact_idealShortComplex {B : Type u} [CommRing B] (I : Ideal B) :
    (idealShortComplex I).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr <| le_antisymm
    (by rintro x ⟨y, rfl⟩; exact Ideal.Quotient.eq_zero_iff_mem.mpr y.property)
    fun x hx ↦ ⟨⟨x, Ideal.Quotient.eq_zero_iff_mem.mp hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).mpr I.subtype_injective
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (Ideal.Quotient.mk_surjective (I := I))

/-- An ideal `I` of `B` is a pseudo-coherent module if and only if `B ⧸ I` is. -/
theorem isModulePseudoCoherent_ideal_iff_quotient {B : Type u} [CommRing B] (I : Ideal B) :
    IsModulePseudoCoherent (R := B) I ↔ IsModulePseudoCoherent (R := B) (B ⧸ I) := by
  have hS := shortExact_idealShortComplex I
  have : PreservesFiniteLimits (CochainComplex.singleFunctor (ModuleCat.{u} B) 0) :=
    inferInstanceAs (PreservesFiniteLimits
      (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 0))
  have : PreservesFiniteColimits (CochainComplex.singleFunctor (ModuleCat.{u} B) 0) :=
    inferInstanceAs (PreservesFiniteColimits
      (HomologicalComplex.single (ModuleCat.{u} B) (ComplexShape.up ℤ) 0))
  have : Mono (idealShortComplex I).f := hS.mono_f
  have : Epi (idealShortComplex I).g := hS.epi_g
  have hSC := hS.map (CochainComplex.singleFunctor (ModuleCat.{u} B) 0)
  have hTd : DerivedCategory.triangleOfSES hSC ∈ distinguishedTriangles := by
    simpa using DerivedCategory.triangleOfSES_distinguished hSC
  have hthree := isPseudoCoherent_of_distinguished (DerivedCategory.triangleOfSES hSC) hTd
  have hB : IsPseudoCoherent (DerivedCategory.triangleOfSES hSC).obj₂ :=
    isModulePseudoCoherent_self B
  exact ⟨fun h ↦ hthree.1 h hB, fun h ↦ hthree.2.2 hB h⟩

end DCAG.PseudoCoherence

namespace Algebra

attribute [local instance] HasDerivedCategory.standard

/-- Let `B` be flat and of finite presentation over `A`, and `I` an ideal of `B`.  Then `A → B ⧸ I`
is pseudo-coherent if and only if `I` is a pseudo-coherent `B`-module. -/
@[stacks 0697]
theorem pseudoCoherent_quotient_iff_isModulePseudoCoherent
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
    [Algebra.FinitePresentation A B] (I : Ideal B) :
    Algebra.PseudoCoherent A (B ⧸ I) ↔ IsModulePseudoCoherent (R := B) I := by
  have hAB : Algebra.PseudoCoherent A B := .of_flat_of_finitePresentation A B
  have : Module.Finite B (B ⧸ I) :=
    Module.Finite.of_surjective (Algebra.linearMap B (B ⧸ I)) Ideal.Quotient.mk_surjective
  have hdef : Algebra.PseudoCoherent A (B ⧸ I) ↔
      IsModuleRelativelyPseudoCoherent (R := A) (A := B ⧸ I) (B ⧸ I) :=
    Algebra.pseudoCoherent_iff_isModuleRelativelyPseudoCoherent
  have hfinite := isRelativelyPseudoCoherentFrom_and_isRelativelyPseudoCoherent_iff_restrictScalars
    (R := A) (A := B) (B := B ⧸ I)
    ((DerivedCategory.singleFunctor (ModuleCat.{u} (B ⧸ I)) 0).obj
      (ModuleCat.of (B ⧸ I) (B ⧸ I))) 0
  dsimp only at hfinite
  have habs := relativelyPseudoCoherent_iff_pseudoCoherent (R := A) (A := B) hAB
    ((ModuleCat.restrictScalars.{u} (algebraMap B (B ⧸ I))).mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} (B ⧸ I)) 0).obj
        (ModuleCat.of (B ⧸ I) (B ⧸ I)))) 0
  have hsingle := ((ModuleCat.restrictScalars.{u}
    (algebraMap B (B ⧸ I))).mapDerivedCategorySingleFunctor 0).app (ModuleCat.of (B ⧸ I) (B ⧸ I))
  refine (hdef.trans (hfinite.2.trans (habs.2.trans ?_))).trans
    (isModulePseudoCoherent_ideal_iff_quotient I).symm
  exact ⟨fun h ↦ h.ofIso hsingle, fun h ↦ h.ofIso hsingle.symm⟩

end Algebra
