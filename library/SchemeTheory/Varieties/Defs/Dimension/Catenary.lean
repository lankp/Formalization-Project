/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Defs/Dimension/Catenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Catenary.Defs
public import Preliminaries.CommutativeAlgebra.Catenary.Localization
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Topology.Noetherian.CatenaryOpenCovering

/-!
# Catenarity of a scheme locally of finite type over a field

The underlying topological space of a scheme locally of finite type over a field is catenary.

## Main results

* `AlgebraicGeometry.isCatenarySpace_of_locallyOfFiniteType_over_field`: a scheme locally of finite
  type over a field is catenary.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open IrreducibleClosedsCodim

universe u

namespace AlgebraicGeometry

/-- A module containing an element with zero annihilator has full support. -/
private lemma support_eq_univ_of_smul_eq_zero_imp {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (m : M) (h : ∀ r : R, r • m = 0 → r = 0) : Module.support R M = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ Module.mem_support_iff'.mpr
    ⟨m, fun r hr hr0 ↦ hr (by simp [h r hr0])⟩

/-- The prime spectrum of a catenary ring is a catenary topological space. -/
@[ega "IV 5.1.1" "5.1.1.4"]
private lemma isCatenarySpace_of_ring_isCatenary {R : Type*} [CommRing R]
    (hR : Ring.IsCatenary R) :
    IrreducibleClosedsCodim.IsCatenarySpace (PrimeSpectrum R) := by
  have hOrder : Catenary.IsCatenaryOrder (IrreducibleCloseds (PrimeSpectrum R)) :=
    (Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum R).mp hR.isCatenaryOrder
  intro Y Z hYZ
  obtain ⟨⟨N, hN⟩, hlen⟩ := hOrder Y Z hYZ
  have hfin : topCodim Y Z ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top N)
    rw [topCodim_le_iff]
    intro s hs ht
    exact_mod_cast hN s hs ht
  refine ⟨hfin, ?_⟩
  intro s hs
  obtain ⟨t, ht, htdim⟩ := exists_maximalChain_length_eq_topCodim Y Z hYZ hfin
  let s' : RelSeries {(a, b) : IrreducibleCloseds (PrimeSpectrum R) ×
      IrreducibleCloseds (PrimeSpectrum R) | a ⋖ b} :=
    ⟨s.length, s.toFun, hs.2.2⟩
  let t' : RelSeries {(a, b) : IrreducibleCloseds (PrimeSpectrum R) ×
      IrreducibleCloseds (PrimeSpectrum R) | a ⋖ b} :=
    ⟨t.length, t.toFun, ht.2.2⟩
  have h := hlen s' t' hs.1 hs.2.1 ht.1 ht.2.1
  exact (congrArg (fun n : ℕ ↦ (n : ℕ∞)) h).trans htdim

/-- A field is a Cohen–Macaulay module over itself. -/
private lemma isCohenMacaulay_self_of_field (k : Type u) [Field k] :
    Module.IsCohenMacaulay k k := by
  intro p _
  let A := Localization.AtPrime p.asIdeal
  let M := LocalizedModule p.asIdeal.primeCompl k
  have hm : IsLocalRing.maximalIdeal A = ⊥ := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, eq_bot_iff,
      ← Ideal.map_bot (f := algebraMap k A)]
    exact Ideal.map_mono (Ideal.eq_bot_of_prime p.asIdeal).le
  have hs : Module.support A M = Set.univ :=
    support_eq_univ_of_smul_eq_zero_imp (1 : M) fun r h ↦ by simpa [M, smul_eq_mul] using h
  have : Subsingleton (PrimeSpectrum A) := (PrimeSpectrum.localization_comap_injective A
    p.asIdeal.primeCompl).subsingleton
  change Module.depth A (IsLocalRing.maximalIdeal A) M = Module.supportDim A M
  rw [hm, Module.depth_bot_eq_zero, Module.supportDim, hs]
  exact Order.krullDim_eq_zero.symm

/-- A field is universally catenary. -/
private lemma isUniversallyCatenary_of_field (k : Type u) [Field k] :
    Ring.IsUniversallyCatenary k :=
  .of_isCohenMacaulay_of_support_eq_univ (isCohenMacaulay_self_of_field k)
    (support_eq_univ_of_smul_eq_zero_imp (1 : k) fun r h ↦ by simpa [smul_eq_mul] using h)

/-- The underlying topological space of a scheme locally of finite type over a field is
catenary. -/
@[stacks 0A21 "catenary"]
theorem isCatenarySpace_of_locallyOfFiniteType_over_field
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] :
    IrreducibleClosedsCodim.IsCatenarySpace X := by
  apply CatenaryTopologicalSpace.isCatenary_of_hasOpenCoveringByCatenarySpaces
  refine ⟨X.affineOpens, fun U ↦ U.1, fun U ↦ U.1.isOpen, ?_, fun U ↦ ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
    obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    exact ⟨⟨U, hU⟩, hxU⟩
  let : Algebra k Γ(X, U.1) :=
    ((f.appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra
  have : Algebra.FiniteType k Γ(X, U.1) :=
    (f.finiteType_appLE (isAffineOpen_top (Spec (.of k))) U.2 (by simp)).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact CatenaryTopologicalSpace.isCatenary_of_homeomorph U.2.isoSpec.symm.schemeIsoToHomeo
    (isCatenarySpace_of_ring_isCatenary (isUniversallyCatenary_of_field k _))

end AlgebraicGeometry

end
