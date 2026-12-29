/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/SchemeTypesAndCatenary/Catenary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Data.List.TFAE
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunction
public import Preliminaries.Topology.Noetherian.CatenaryOpenCovering
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.CommutativeAlgebra.Catenary.Defs

/-!
# Locality of catenarity for schemes

A scheme is catenary if and only if it has an open covering by catenary schemes. Equivalently,
the coordinate ring of every affine open is catenary, or this holds on one affine open covering.
Every locally closed subscheme of a catenary scheme is catenary, and a scheme is catenary
exactly when all of its local rings are.

## Main results

* `AlgebraicGeometry.isCatenarySpace_tfae`: the four equivalent local criteria.

## Implementation notes

The four entries of `List.TFAE` occur in the source's order. Open coverings are families of
scheme opens satisfying `TopologicalSpace.IsOpenCover`. The coordinate ring of an affine open
`U` is `Γ(S, U)`. A locally closed subscheme is represented by an immersion. Catenarity of a
scheme is the canonical topological predicate `IrreducibleClosedsCodim.IsCatenarySpace`, while
catenarity of a ring is `Ring.IsCatenary`; the local ring of `X` at `x` is `X.presheaf.stalk x`.

The passage between `Ring.IsCatenary` and the order-theoretic `Catenary.IsCatenaryOrder` on the
prime spectrum is used by both tags, so it is proved once here.

## References

* [Stacks Project, Tag 02IX](https://stacks.math.columbia.edu/tag/02IX)
* [Stacks Project, Tag 02J0](https://stacks.math.columbia.edu/tag/02J0)
-/

@[expose] public section

open TopologicalSpace IrreducibleClosedsCodim

namespace AlgebraicGeometry

universe u

/-- Catenarity of a ring as a condition on the order of primes of its spectrum. -/
public theorem catenaryOrder_of_ringIsCatenary {R : Type*} [CommRing R]
    (hR : Ring.IsCatenary R) : Catenary.IsCatenaryOrder (PrimeSpectrum R) := by
  intro p q hpq
  obtain ⟨hbound, n, hn⟩ := hR p q hpq
  refine ⟨hbound, fun s t hs ht hs' ht' => ?_⟩
  let s' : LTSeries (PrimeSpectrum R) := ⟨s.length, s.toFun, fun i => (s.step i).lt⟩
  let t' : LTSeries (PrimeSpectrum R) := ⟨t.length, t.toFun, fun i => (t.step i).lt⟩
  exact (hn s' hs ht s.step).trans (hn t' hs' ht' t.step).symm

/-- Catenarity of a ring, stated with `Ring.IsCatenary`, agrees with `IsCatenaryRing`. -/
public theorem ringIsCatenary_iff_primeChain (R : Type*) [CommRing R] :
    Ring.IsCatenary R ↔ _root_.IsCatenaryRing R := by
  classical
  constructor
  · intro h p q hpq
    obtain ⟨⟨N, hN⟩, n, hn⟩ := h p q hpq
    refine ⟨⟨N, fun c => hN c.series c.head_eq c.last_eq⟩, fun c d hc hd => ?_⟩
    exact (hn c.series c.head_eq c.last_eq hc).trans
      (hn d.series d.head_eq d.last_eq hd).symm
  · intro h p q hpq
    obtain ⟨⟨N, hN⟩, heq⟩ := h p q hpq
    refine ⟨⟨N, fun s hs ht => hN ⟨s, hs, ht⟩⟩, ?_⟩
    by_cases hex : ∃ c : PrimeChain R p q, c.IsMaximal
    · obtain ⟨c, hc⟩ := hex
      exact ⟨c.length, fun s hs ht hsat => heq ⟨s, hs, ht⟩ c hsat hc⟩
    · exact ⟨0, fun s hs ht hsat => (hex ⟨⟨s, hs, ht⟩, hsat⟩).elim⟩

/-- A ring whose spectrum is a catenary order is catenary. -/
public theorem ringIsCatenary_of_catenaryOrder {R : Type*} [CommRing R]
    (hR : Catenary.IsCatenaryOrder (PrimeSpectrum R)) : Ring.IsCatenary R := by
  refine (ringIsCatenary_iff_primeChain R).mpr fun p q hpq => ?_
  obtain ⟨⟨N, hN⟩, heq⟩ := hR p q hpq
  refine ⟨⟨N, fun c => hN c.series c.head_eq c.last_eq⟩, fun c d hc hd => ?_⟩
  let c' : RelSeries {(a, b) : PrimeSpectrum R × PrimeSpectrum R | a ⋖ b} :=
    ⟨c.length, c.series.toFun, hc⟩
  let d' : RelSeries {(a, b) : PrimeSpectrum R × PrimeSpectrum R | a ⋖ b} :=
    ⟨d.length, d.series.toFun, hd⟩
  exact heq c' d' c.head_eq c.last_eq d.head_eq d.last_eq

public theorem catenarySpace_of_order {X : Type*} [TopologicalSpace X]
    (hX : Catenary.IsCatenaryOrder (IrreducibleCloseds X)) : IsCatenarySpace X := by
  intro Y Z hYZ
  obtain ⟨⟨N, hN⟩, hlen⟩ := hX Y Z hYZ
  have hfin : topCodim Y Z ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ENat.natCast_ne_top N)
    rw [topCodim_le_iff]
    intro s hs ht
    exact_mod_cast hN s hs ht
  refine ⟨hfin, fun s hs => ?_⟩
  obtain ⟨t, ht, htdim⟩ := exists_maximalChain_length_eq_topCodim Y Z hYZ hfin
  let s' : RelSeries {(a, b) : IrreducibleCloseds X × IrreducibleCloseds X | a ⋖ b} :=
    ⟨s.length, s.toFun, hs.2.2⟩
  let t' : RelSeries {(a, b) : IrreducibleCloseds X × IrreducibleCloseds X | a ⋖ b} :=
    ⟨t.length, t.toFun, ht.2.2⟩
  exact (congrArg (fun n : ℕ => (n : ℕ∞)) (hlen s' t' hs.1 hs.2.1 ht.1 ht.2.1)).trans htdim

public theorem catenaryOrder_of_catenarySpace {X : Type*} [TopologicalSpace X]
    (hX : IsCatenarySpace X) : Catenary.IsCatenaryOrder (IrreducibleCloseds X) := by
  intro Y Z hYZ
  obtain ⟨hfin, heq⟩ := hX Y Z hYZ
  refine ⟨⟨(topCodim Y Z).toNat, ?_⟩, ?_⟩
  · intro s hs ht
    have h := length_le_topCodim Y Z s hs ht
    rw [← ENat.natCast_toNat hfin] at h
    exact_mod_cast h
  · intro s t hs ht hs' ht'
    let s' : LTSeries (IrreducibleCloseds X) :=
      ⟨s.length, s.toFun, fun i => (s.step i).lt⟩
    let t' : LTSeries (IrreducibleCloseds X) :=
      ⟨t.length, t.toFun, fun i => (t.step i).lt⟩
    exact_mod_cast (heq s' ⟨hs, ht, s.step⟩).trans (heq t' ⟨hs', ht', t.step⟩).symm

@[ega "0 16.1.4"]
private theorem ringIsCatenary_iff_primeSpectrum (R : Type*) [CommRing R] :
    Ring.IsCatenary R ↔ IsCatenarySpace (PrimeSpectrum R) :=
  ⟨fun h => catenarySpace_of_order
      ((Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum R).mp
        (catenaryOrder_of_ringIsCatenary h)),
    fun h => ringIsCatenary_of_catenaryOrder
      ((Catenary.isCatenaryRing_iff_isCatenarySpace_primeSpectrum R).mpr
        (catenaryOrder_of_catenarySpace h))⟩

private theorem isCatenarySpace_affineOpen_iff_ring (S : Scheme.{u}) (U : S.affineOpens) :
    IsCatenarySpace (U : S.Opens).toScheme ↔ Ring.IsCatenary Γ(S, U) := by
  let e := U.2.isoSpec.hom.homeomorph
  exact ⟨fun h => (ringIsCatenary_iff_primeSpectrum _).mpr
      (CatenaryTopologicalSpace.isCatenary_of_homeomorph e h),
    fun h => CatenaryTopologicalSpace.isCatenary_of_homeomorph e.symm
      ((ringIsCatenary_iff_primeSpectrum _).mp h)⟩

private theorem isCatenarySpace_iff_openCover (S : Scheme.{u}) :
    IsCatenarySpace S ↔
      ∃ (ι : Type u) (U : ι → S.Opens), IsOpenCover U ∧
        ∀ i, IsCatenarySpace (U i).toScheme := by
  constructor
  · intro hS
    obtain ⟨ι, V, hVopen, hVcover, hVcat⟩ :=
      (CatenaryTopologicalSpace.isCatenary_iff_hasOpenCoveringByCatenarySpaces S).mp hS
    refine ⟨ι, fun i => ⟨V i, hVopen i⟩, ?_, hVcat⟩
    exact Opens.ext (by simpa only [Opens.coe_iSup, Opens.coe_top, Opens.coe_mk] using hVcover)
  · rintro ⟨ι, U, hUcover, hUcat⟩
    apply (CatenaryTopologicalSpace.isCatenary_iff_hasOpenCoveringByCatenarySpaces S).mpr
    refine ⟨ι, fun i => (U i : Set S), fun i => (U i).2, ?_, hUcat⟩
    simpa only [Opens.coe_iSup, Opens.coe_top] using
      congrArg (fun W : S.Opens => (W : Set S)) hUcover

private theorem openCover_iff_allAffineCatenary (S : Scheme.{u}) :
    (∃ (ι : Type u) (U : ι → S.Opens), IsOpenCover U ∧
      ∀ i, IsCatenarySpace (U i).toScheme) ↔
    (∀ U : S.affineOpens, Ring.IsCatenary Γ(S, U)) := by
  constructor
  · rintro ⟨ι, U, hcov, hcat⟩ V
    exact (isCatenarySpace_affineOpen_iff_ring S V).mp
      (CatenaryTopologicalSpace.isCatenary_of_isOpen
        ((isCatenarySpace_iff_openCover S).mpr ⟨ι, U, hcov, hcat⟩) (V : Set S) V.1.2)
  · exact fun h => ⟨S.affineOpens, fun V => (V : S.Opens), iSup_affineOpens_eq_top S,
      fun V => (isCatenarySpace_affineOpen_iff_ring S V).mpr (h V)⟩

private theorem allAffineCatenary_iff_affineCover (S : Scheme.{u}) :
    (∀ U : S.affineOpens, Ring.IsCatenary Γ(S, U)) ↔
      ∃ (ι : Type u) (U : ι → S.affineOpens),
        IsOpenCover (fun i => (U i : S.Opens)) ∧
          ∀ i, Ring.IsCatenary Γ(S, U i) := by
  constructor
  · exact fun h => ⟨S.affineOpens, fun U => U, iSup_affineOpens_eq_top S, h⟩
  · rintro ⟨ι, U, hcov, hcat⟩ V
    exact (openCover_iff_allAffineCatenary S).mp ⟨ι, fun i => (U i : S.Opens), hcov,
      fun i => (isCatenarySpace_affineOpen_iff_ring S (U i)).mpr (hcat i)⟩ V

/-- A scheme is catenary exactly when this holds on an open covering, or when the rings of
sections of every affine open (equivalently, of one affine open covering) are catenary. -/
@[stacks 02IX "local criteria"]
public theorem isCatenarySpace_tfae (S : Scheme.{u}) :
    List.TFAE [
      IsCatenarySpace S,
      ∃ (ι : Type u) (U : ι → S.Opens),
        IsOpenCover U ∧ ∀ i, IsCatenarySpace (U i).toScheme,
      ∀ U : S.affineOpens, Ring.IsCatenary Γ(S, U),
      ∃ (ι : Type u) (U : ι → S.affineOpens),
        IsOpenCover (fun i ↦ (U i : S.Opens)) ∧
          ∀ i, Ring.IsCatenary Γ(S, U i)] := by
  apply List.tfae_of_forall (b := IsCatenarySpace S)
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isCatenarySpace_iff_openCover S).symm
  · exact (openCover_iff_allAffineCatenary S).symm.trans
      (isCatenarySpace_iff_openCover S).symm
  · exact (allAffineCatenary_iff_affineCover S).symm.trans
      ((openCover_iff_allAffineCatenary S).symm.trans
        (isCatenarySpace_iff_openCover S).symm)

end AlgebraicGeometry

end
