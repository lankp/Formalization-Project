/-
Copyright (c) 2026 Formalization of Lank--Pauwels.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.DerivedPushforward.QuasicoherentWeakSerre
import FourierMukai.Scheme.SchemeNeemanTransport
import FourierMukai.Scheme.AffineNeemanEndpointM3
import FourierMukai.Scheme.Inputs
import FourierMukai.WeakApproximability.ZeroDetectingGenerator
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Induced
import Mathlib.Topology.Sets.Closeds
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowSerreImage
import StacksFrontier.AlgebraicGeometry.ConormalAlgebra.RestrictIdealSheaf
import StacksFrontier.Homology.PseudoCoherentRelative.TildeOpenImmersion

/-!
# The scheme statement of Neeman's weak approximability

This file states Neeman, *Bounded t-structures on the category of perfect
complexes*, Acta Math. 233 (2024), Theorem 3.2(iv), in the repository's
all-sheaves model.  The category is `D_qc(X)`: AxiomMath's full subcategory
`DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)` of
`D(X) = DerivedCategory X.Modules` on complexes all of whose cohomology sheaves are
quasicoherent.  Its t-structure is induced by the canonical t-structure on `D(X)`, not by
an arbitrary transported t-structure.  Compactness is `IsCompactAb` in this
full subcategory.

The generator condition is Neeman's zero-detection condition
`IsPaperGenerator`, through `PaperWeakApproximationData`.  It is deliberately
**not** `IsGenerator`, which fails for the regular module over the integers (its shifts do
not separate `ℤ --2--> ℤ`).

For a closed `Z`, cohomological support means that every cohomology sheaf
restricts to zero on the open complement `Z.compl`.  Open restriction preserves
finite limits and colimits, so this condition is a Serre class.  Consequently
the supported category is triangulated and inherits the standard t-structure.
-/

@[expose] public section

namespace RelativeFM.SchemeWeakApproxStatementM1

open RelativeWeakApprox
open RelativeWeakApprox.PaperM2
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open AlgebraicGeometry
open scoped AlgebraicGeometry ZeroObject
open DerivedCategoryB (derivedCategoryB)

universe v u w
noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-! ## Standard truncations preserve cohomological inverse images -/

/-- In degrees at most `n`, the standard `≤ n` truncation map is an
isomorphism on cohomology.  This is the long-exact-sequence argument, stated
for every abelian category. -/
lemma isIso_homology_truncLEι_general
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (X : DerivedCategory C) (n i : ℤ) (hi : i ≤ n) :
    IsIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) := by
  let t : TStructure (DerivedCategory C) := DerivedCategory.TStructure.t
  let T := (t.triangleLEGE n (n + 1) (by omega)).obj X
  have hT : T ∈ distTriang (DerivedCategory C) :=
    t.triangleLEGE_distinguished n (n + 1) (by omega) X
  have hz (k : ℤ) (hk : k < n + 1) :
      IsZero ((DerivedCategory.homologyFunctor C k).obj
        ((t.truncGE (n + 1)).obj X)) :=
    DerivedCategory.isZero_of_isGE _ (n + 1) k hk
  have hepi : Epi ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) := by
    apply (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT i).mpr
    exact (hz i (by omega)).eq_of_tgt _ _
  have hmono : Mono ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncLEι n).app X)) := by
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
      T hT (i - 1) i (by omega)).mpr
    exact (hz (i - 1) (by omega)).eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- In degrees greater than `n`, the standard `≥ n+1` truncation map is an
isomorphism on cohomology. -/
lemma isIso_homology_truncGEπ_general
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (X : DerivedCategory C) (n i : ℤ) (hi : n < i) :
    IsIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app X)) := by
  let t : TStructure (DerivedCategory C) := DerivedCategory.TStructure.t
  let T := (t.triangleLEGE n (n + 1) (by omega)).obj X
  have hT : T ∈ distTriang (DerivedCategory C) :=
    t.triangleLEGE_distinguished n (n + 1) (by omega) X
  have hz (k : ℤ) (hk : n < k) :
      IsZero ((DerivedCategory.homologyFunctor C k).obj
        ((t.truncLE n).obj X)) :=
    DerivedCategory.isZero_of_isLE _ n k hk
  have hepi : Epi ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app X)) := by
    apply (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff
      T hT i (i + 1) (by omega)).mpr
    exact (hz (i + 1) (by omega)).eq_of_tgt _ _
  have hmono : Mono ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app X)) := by
    apply (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT i).mpr
    exact (hz i hi).eq_of_src _ _
  exact isIso_of_mono_of_epi _

/-- The lower standard truncation preserves any cohomological inverse image
whose defining cohomology property contains a zero object. -/
lemma cohomologyWithin_truncLE
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (X : DerivedCategory C) (hX : derivedCategoryB P X) (n : ℤ) :
    derivedCategoryB P ((DerivedCategory.TStructure.t.truncLE n).obj X) := by
  intro i
  by_cases hi : n < i
  · exact P.prop_of_isZero (DerivedCategory.isZero_of_isLE _ n i hi)
  · have hi' : i ≤ n := by omega
    let _ := isIso_homology_truncLEι_general X n i hi'
    exact P.prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor C i).map
        ((DerivedCategory.TStructure.t.truncLEι n).app X))).symm (hX i)

/-- The upper standard truncation preserves any cohomological inverse image
whose defining cohomology property contains a zero object. -/
lemma cohomologyWithin_truncGE
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (X : DerivedCategory C) (hX : derivedCategoryB P X) (n : ℤ) :
    derivedCategoryB P ((DerivedCategory.TStructure.t.truncGE (n + 1)).obj X) := by
  intro i
  by_cases hi : n < i
  · let _ := isIso_homology_truncGEπ_general X n i hi
    exact P.prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor C i).map
        ((DerivedCategory.TStructure.t.truncGEπ (n + 1)).app X))) (hX i)
  · exact P.prop_of_isZero
      (DerivedCategory.isZero_of_isGE _ (n + 1) i (by omega))

/-- A triangulated cohomological inverse image inherits the canonical
t-structure whenever the defining property contains zero. -/
theorem cohomologyWithin_hasInducedStandardTStructure
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    [(derivedCategoryB P).IsTriangulated] :
    (derivedCategoryB P).HasInducedTStructure DerivedCategory.TStructure.t := by
  apply ObjectProperty.HasInducedTStructure.mk'
  intro X hX n
  constructor
  · exact cohomologyWithin_truncLE P X hX n
  · simpa using cohomologyWithin_truncGE P X hX (n - 1)

/-! ## The restricted standard t-structure on `D_qc(X)` -/

/-- Quasicoherent cohomology is stable under standard truncation, so `D_qc(X)`
inherits the canonical t-structure on `D(X)`. -/
noncomputable instance isDQCoh_hasInducedStandardTStructure (X : Scheme.{u}) :
    (derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).HasInducedTStructure
        DerivedCategory.TStructure.t := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
    inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).IsClosedUnderIsomorphisms
  have : ObjectProperty.ContainsZero (C := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf) :=
    inferInstanceAs (SheafOfModules.isQuasicoherent X.ringCatSheaf).ContainsZero
  exact cohomologyWithin_hasInducedStandardTStructure (C := X.Modules)
    (SheafOfModules.isQuasicoherent X.ringCatSheaf)

/-! ## Transport and object-property invariance -/

section TransportPaperData

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type w} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Bundle the coproduct-free transport theorem as paper weak approximation
Data.  No global coproduct existence is required on either category. -/
noncomputable def transportPaperWeakApproximationData (F : C ⥤ D)
    [F.IsEquivalence] [F.CommShift ℤ] [F.Additive] [F.IsTriangulated]
    (W : PaperWeakApproximationData C) : PaperWeakApproximationData D := by
  let h := SchemeNeemanTransportM5.exists_paper_weakApproximation_of_equivalence
    F W.G W.t W.A W.A_pos W.G_compact W.G_paperGenerates W.G_mem_le
    W.hom_vanishing W.exists_triangle
  exact
    { G := F.obj W.G
      t := transportTStructure F W.t
      A := h.choose
      isWeakApproximationData.A_pos := h.choose_spec.1
      isWeakApproximationData.G_compact := h.choose_spec.2.1
      isWeakApproximationData.G_paperGenerates := h.choose_spec.2.2.1
      isWeakApproximationData.G_mem_le := h.choose_spec.2.2.2.1
      isWeakApproximationData.hom_vanishing := h.choose_spec.2.2.2.2.1
      isWeakApproximationData.exists_triangle := h.choose_spec.2.2.2.2.2 }

@[simp] lemma transportPaperWeakApproximationData_t (F : C ⥤ D)
    [F.IsEquivalence] [F.CommShift ℤ] [F.Additive] [F.IsTriangulated]
    (W : PaperWeakApproximationData C) :
    (transportPaperWeakApproximationData F W).t = transportTStructure F W.t := rfl

end TransportPaperData

/-! ## Cohomological support on a closed subset -/

/-- Sheaves supported on `Z`: their restriction to the open complement is
zero.  This is the kernel of open restriction. -/
abbrev SheafSupportedOn (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    ObjectProperty X.Modules :=
  Functor.kernel
    (Scheme.Modules.restrictFunctor (AlgebraicGeometry.Scheme.Opens.ι (X := X) Z.compl))

/-- The objects of `D(X)` all of whose cohomology sheaves are supported on `Z` form a strictly
full subcategory: `SheafSupportedOn X Z` is a Serre class (the kernel of an exact functor), and
AxiomMath's `DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms` applies. -/
instance isClosedUnderIsomorphisms_derivedCategoryB_sheafSupportedOn
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    (derivedCategoryB (SheafSupportedOn X Z)).IsClosedUnderIsomorphisms :=
  DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms _
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

/-- Objects of the repository's `D_qc,Z(X)` model: quasicoherent cohomology
sheaves, each supported on `Z`. -/
def IsDQCohSupported (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    ObjectProperty (DerivedCategory X.Modules) :=
  derivedCategoryB (A := X.Modules) (SheafOfModules.isQuasicoherent X.ringCatSheaf) ⊓
    derivedCategoryB (SheafSupportedOn X Z)

/-- The full subcategory `D_qc,Z(X)` in the all-sheaves model. -/
abbrev DqcSupported (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) : Type (u + 1) :=
  (IsDQCohSupported X Z).FullSubcategory

/-- The supported cohomological category is triangulated.  The quasicoherent
part uses the repository's proved 01IE extension theorem; the supported part
is the kernel of an exact open-restriction functor. -/
noncomputable instance isDQCohSupported_isTriangulated
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    (IsDQCohSupported X Z).IsTriangulated := by
  unfold IsDQCohSupported
  infer_instance

/-- The supported category inherits the restricted standard t-structure. -/
noncomputable instance isDQCohSupported_hasInducedStandardTStructure
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    (IsDQCohSupported X Z).HasInducedTStructure DerivedCategory.TStructure.t := by
  let : (derivedCategoryB (SheafSupportedOn X Z)).HasInducedTStructure
      DerivedCategory.TStructure.t :=
    cohomologyWithin_hasInducedStandardTStructure (SheafSupportedOn X Z)
  unfold IsDQCohSupported
  infer_instance

/-- The restricted standard t-structure on `D_qc,Z(X)`. -/
noncomputable def dqcSupportedStandardTStructure
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) :
    TStructure (DqcSupported X Z) :=
  (IsDQCohSupported X Z).tStructure DerivedCategory.TStructure.t

@[simp] lemma dqcSupportedStandardTStructure_le
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X)
    (E : DqcSupported X Z) (n : ℤ) :
    (dqcSupportedStandardTStructure X Z).le n E =
      DerivedCategory.TStructure.t.le n E.obj := rfl

/-- Supported paper-strength weak approximation data with the restricted
standard t-structure. -/
def DqcSupportedStandardPaperWeakApproximationData
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) : Type (u + 1) :=
  { W : PaperWeakApproximationData (DqcSupported X Z) //
      W.t = dqcSupportedStandardTStructure X Z }

/-- The supported scheme predicate in Neeman's Theorem 3.2(iv).  In the
theorem, `X` is qcqs and `Z.compl` is quasi-compact; those are hypotheses on
the proof, not extra inputs hidden in this definition. -/
def NeemanSupportedWeakApproximability
    (X : Scheme.{u}) (Z : TopologicalSpace.Closeds X) : Prop :=
  Nonempty (DqcSupportedStandardPaperWeakApproximationData X Z)

end
end RelativeFM.SchemeWeakApproxStatementM1

#print axioms RelativeFM.SchemeWeakApproxStatementM1.cohomologyWithin_hasInducedStandardTStructure
#print axioms RelativeFM.SchemeWeakApproxStatementM1.isDQCoh_hasInducedStandardTStructure
#print axioms RelativeFM.SchemeWeakApproxStatementM1.transportPaperWeakApproximationData
#print axioms RelativeFM.SchemeWeakApproxStatementM1.isDQCohSupported_isTriangulated
#print axioms RelativeFM.SchemeWeakApproxStatementM1.isDQCohSupported_hasInducedStandardTStructure
