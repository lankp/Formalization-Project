/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/Specialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Separation.Connected
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.Topology.Spectral.ConstructibleProfinite
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Going down and open maps

## Main results

* `primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation`: `Spec S → Spec R` is open if `S` is
  flat and of finite presentation over `R`.
* `isOpenMap_comap_satisfiesGoingDown`: `R → S` satisfies going down if `Spec S → Spec R` is open.

## References

* [Stacks Project, Tag 0407](https://stacks.math.columbia.edu/tag/0407)
-/

@[expose] public section

end

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

end

/-! ### Stacks 00HY

Stacks 00HY — for a ring map `f : R → S`, a specialization-stable image of `Spec S` in
`Spec R` is closed — is Mathlib's `PrimeSpectrum.isClosed_range_of_stableUnderSpecialization`
(and `PrimeSpectrum.stableUnderSpecialization_range_iff`), both already carrying the tag
upstream. -/

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

end

/-! ### Stacks 00I0

Stacks 00I0 — a constructible subset of `Spec R` stable under specialization is closed, and one
stable under generalization is open — is Mathlib's
`PrimeSpectrum.isClosed_of_stableUnderSpecialization_of_isConstructible` and
`PrimeSpectrum.isOpen_of_stableUnderGeneralization_of_isConstructible`, both already carrying
the tag upstream. -/

@[expose] public section

/-! ### Stacks 00I1

Stacks 00I1 — a finitely presented ring map satisfying going down induces an open map on prime
spectra — is Mathlib's
`PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation`, which already carries
the tag upstream. The flat specialisation below is kept only because other draft files call it;
it is that Mathlib lemma with `Algebra.HasGoingDown` obtained from flatness. -/

/-- If `R → S` is flat and of finite presentation, then the induced map `Spec S → Spec R`
is open. -/
@[ega "IV 1.10.4" "b) ⇒ a), special case",
  ega "IV 11.3.1" "special case",
  sga "1 IV 6.6" "affine case with F = O_X",
  sga "1 VIII 4.9" "special case",
  sga "3 V 10.1.1" "Remark b), special case",
  sga "3 V 4.1.1" "Openness clause",
  sga "3 VIA 2.1.3" "partial",
  sga "3 X 5.4" "special case",
  sga "3 XVI 2.1" "special case"]
theorem primeSpectrum_comap_isOpenMap_of_flat_of_finitePresentation
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] [Algebra.FinitePresentation R S] :
    IsOpenMap (PrimeSpectrum.comap (algebraMap R S)) :=
  PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

end

@[expose] public section

open PrimeSpectrum

-- `RingHom.SatisfiesGoingDown`, the going-down property phrased through
-- `PrimeSpectrum.comap`, is imported from
-- `Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs`.

section GoingDownSketch
variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

open Topology in
/-- `PrimeSpectrum.comap` of a ring homomorphism is a spectral map: it is continuous
and preimages of compact opens are compact opens. -/
@[ega "I 1.2.3" "more general"]
private theorem isSpectralMap_comap_aux {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) : IsSpectralMap (comap φ) := by
  classical
  refine ⟨continuous_comap φ, fun s hso hsc => ?_⟩
  obtain ⟨T, hT⟩ := (PrimeSpectrum.isCompact_isOpen_iff).mp ⟨hsc, hso⟩
  refine (PrimeSpectrum.isCompact_isOpen_iff.mpr ⟨T.image φ, ?_⟩).1
  rw [← hT, Set.preimage_compl, preimage_comap_zeroLocus, Finset.coe_image]

open Topology in
/-- A spectral map between spectral spaces is continuous for the constructible topologies. -/
private theorem continuous_constr_of_isSpectralMap_aux {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f := by
  rw [continuous_generateFrom_iff]
  rintro s (⟨hso, hsc⟩ | ⟨hsc, hso⟩)
  · exact (hf.isCompact_preimage_of_isOpen hso hsc).isOpen_constructibleTopology_of_isOpen
      (hf.isOpen_preimage _ hso)
  · exact IsCompact.isOpen_constructibleTopology_of_isClosed
      (hf.isCompact_preimage_of_isOpen hsc.isOpen_compl hso) (hsc.preimage hf.continuous)

open Topology in
/-- Each basic open is closed (indeed clopen) in the constructible topology on `Spec S`. -/
private theorem basicOpen_isClosed_constr_aux {S : Type*} [CommRing S] (t : S) :
    IsClosed (X := WithConstructibleTopology (PrimeSpectrum S))
      (WithTopology.ofTopology ⁻¹' (basicOpen t : Set (PrimeSpectrum S))) := by
  rw [basicOpen_eq_zeroLocus_compl, Set.preimage_compl, isClosed_compl_iff]
  exact WithConstructibleTopology.isOpen_iff.mpr <|
    IsCompact.isOpen_constructibleTopology_of_isClosed
      (basicOpen_eq_zeroLocus_compl t ▸ isCompact_basicOpen t) (isClosed_zeroLocus _)

/-- If `comap φ` is open, `p ≤ p'` and `q'` lies over `p'`, then `p` lies in the image of
every basic open `D(t)` with `t ∉ q'`. -/
theorem mem_image_basicOpen_of_isOpenMap (h : IsOpenMap (comap φ)) {p p' : PrimeSpectrum R}
    (hpp' : p ≤ p') {q' : PrimeSpectrum S} (hq' : comap φ q' = p') {t : S}
    (ht : t ∉ q'.asIdeal) : p ∈ comap φ '' (basicOpen t : Set (PrimeSpectrum S)) :=
  (h _ (basicOpen t).isOpen).stableUnderGeneralization ((le_iff_specializes p p').mp hpp')
    ⟨q', ht, hq'⟩

open Topology in
/-- If `comap φ` is open, `p ≤ p'` and `q'` lies over `p'`, then some prime `q ≤ q'` lies
over `p`. -/
theorem exists_le_comap_eq_of_isOpenMap (h : IsOpenMap (comap φ)) {p p' : PrimeSpectrum R}
    (hpp' : p ≤ p') {q' : PrimeSpectrum S} (hq' : comap φ q' = p') :
    ∃ q ≤ q', comap φ q = p := by
  -- Compactness in the constructible topology: produce a single prime
  -- `q ≤ q'` of `S` lying over `p`.  This replaces the directed-colimit argument.
  set M := q'.asIdeal.primeCompl
  let F : Set (PrimeSpectrum S) := {q | comap φ q = p}
  -- Work in the constructible topology on `Spec S` via the `WithConstructibleTopology`
  -- structure wrapper; sets of `PrimeSpectrum S` are transported by `ofTopology ⁻¹'`.
  let C : M → Set (WithConstructibleTopology (PrimeSpectrum S)) :=
    fun t => WithTopology.ofTopology ⁻¹' (F ∩ (basicOpen (t : S) : Set (PrimeSpectrum S)))
  have hFcl : IsClosed (X := WithConstructibleTopology (PrimeSpectrum S))
      (WithTopology.ofTopology ⁻¹' F) := by
    apply WithConstructibleTopology.isClosed_iff.mpr
    have hcont : Continuous[constructibleTopology (PrimeSpectrum S),
        constructibleTopology (PrimeSpectrum R)] (comap φ) :=
      continuous_constr_of_isSpectralMap_aux (isSpectralMap_comap_aux φ)
    have hsingle : IsClosed[constructibleTopology (PrimeSpectrum R)]
        ({p} : Set (PrimeSpectrum R)) := by
      convert WithConstructibleTopology.isClosed_iff.mp
        (isClosed_singleton (X := WithConstructibleTopology (PrimeSpectrum R))
          (x := WithTopology.toTopology _ p)) using 1
      ext r
      simp
    -- goal `IsClosed[constructibleTopology S] (toTopology ⁻¹' (ofTopology ⁻¹' F))` is defeq
    -- to `IsClosed[constructibleTopology S] (comap φ ⁻¹' {p})`.
    exact @IsClosed.preimage (PrimeSpectrum S) (PrimeSpectrum R)
      (constructibleTopology (PrimeSpectrum S)) (constructibleTopology (PrimeSpectrum R))
      (comap φ) hcont {p} hsingle
  have hCcl : ∀ t : M, IsClosed (X := WithConstructibleTopology (PrimeSpectrum S)) (C t) := by
    intro t
    have hcl := hFcl.inter (basicOpen_isClosed_constr_aux (t : S))
    rwa [← Set.preimage_inter] at hcl
  have hFIP : ∀ (I : Finset M), (⋂ t ∈ I, C t).Nonempty := by
    intro I
    let m : S := ∏ t ∈ I, (t : S)
    have hmM : m ∈ M := Submonoid.prod_mem _ (fun t _ => t.property)
    obtain ⟨q, hqB, hqf⟩ := mem_image_basicOpen_of_isOpenMap φ h hpp' hq' hmM
    refine ⟨WithTopology.toTopology _ q,
      Set.mem_iInter₂.mpr fun t htI => ⟨hqf, fun hmem => hqB ?_⟩⟩
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun t : M => (t : S)) htI
    rw [show m = t * r from hr]
    exact Ideal.mul_mem_right _ _ hmem
  obtain ⟨qw, hq⟩ := CompactSpace.iInter_nonempty hCcl hFIP
  simp only [Set.mem_iInter] at hq
  exact ⟨WithTopology.ofTopology qw, fun x hx => by_contra fun hxq' => (hq ⟨x, hxq'⟩).2 hx,
    (hq ⟨1, M.one_mem⟩).1⟩

end GoingDownSketch

/-- Stacks Tag 0407 (Lemma 10.41.2): if the induced map on prime spectra
`φ* = PrimeSpectrum.comap φ : Spec(S) → Spec(R)` is an open map, then `φ`
satisfies going down. -/
@[stacks 0407]
theorem isOpenMap_comap_satisfiesGoingDown
    {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (h : IsOpenMap (comap φ)) : φ.SatisfiesGoingDown :=
  fun _ _ hpp' _ hq' => exists_le_comap_eq_of_isOpenMap φ h hpp' hq'

end
