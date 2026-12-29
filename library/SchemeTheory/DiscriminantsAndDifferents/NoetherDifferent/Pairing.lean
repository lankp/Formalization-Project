/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/NoetherDifferent/Pairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.Algebra.Algebra.Epi
public import Mathlib.RingTheory.Kaehler.Basic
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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange

/-!
# The canonical pairing with the diagonal annihilator

For a finite-open factorization of a commutative algebra, the relative dualizing module pairs
canonically with the diagonal annihilator, the annihilator of the kernel of multiplication. On
the finite intermediate algebra this pairing contracts an `A`-linear functional against the first
tensor factor.

## Main results

* `DCAG.Discriminant.specMap_ulift_isOpenImmersion`: the ring-theoretic criterion of an open
  embedding on spectra together with bijectivity of the away localizations makes the induced
  morphism of spectra an open immersion.

## Implementation notes

A bilinear pairing is represented as a linear map into a linear-map space. The construction is
returned together with its defining formula, so its value is characterized without unfolding an
opaque choice. The formula is stated for an element of the target annihilator whose underlying
tensor is the canonical base change of an element of the annihilator for the finite model.

## References

* [Stacks Project, Tag 0BVP](https://stacks.math.columbia.edu/tag/0BVP)
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Discriminant

universe u v w

section SpecMapProof

open Topology CategoryTheory Opposite

/-- A ring map whose induced map on prime spectra is an open embedding, and whose away
localizations over basic opens inside the image are bijective, induces an open immersion on
spectra after lifting to a common universe. -/
theorem specMap_ulift_isOpenImmersion {C : Type v} {D : Type w}
    [CommRing C] [CommRing D] (f : C →+* D)
    (hopen : Topology.IsOpenEmbedding (PrimeSpectrum.comap f))
    (haway : ∀ g : C,
      (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum C)) ⊆
        Set.range (PrimeSpectrum.comap f) →
      Function.Bijective (Localization.awayMap f g)) :
    AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom f.ulift.{max v w, max v w})) := by
  classical
  let eC : ULift.{max v w} C ≃+* C := ULift.ringEquiv
  let eD : ULift.{max v w} D ≃+* D := ULift.ringEquiv
  let hC := PrimeSpectrum.homeomorphOfRingEquiv eC
  let hD := PrimeSpectrum.homeomorphOfRingEquiv eD
  let fU : ULift.{max v w} C →+* ULift.{max v w} D :=
    f.ulift.{max v w, max v w}
  have hcomap (q : PrimeSpectrum (ULift.{max v w} D)) :
      PrimeSpectrum.comap fU q = hC.symm (PrimeSpectrum.comap f (hD q)) := by
    apply PrimeSpectrum.ext
    ext x
    rfl
  have hopenU : Topology.IsOpenEmbedding (PrimeSpectrum.comap fU) := by
    apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    · rw [show PrimeSpectrum.comap fU =
        (fun q => hC.symm (PrimeSpectrum.comap f (hD q))) from funext hcomap]
      exact hC.symm.continuous.comp (hopen.continuous.comp hD.continuous)
    · exact fun q₁ q₂ h => hD.injective (hopen.injective
        (by simpa only [hcomap, hC.apply_symm_apply] using congrArg hC h))
    · rw [show PrimeSpectrum.comap fU =
        (fun q => hC.symm (PrimeSpectrum.comap f (hD q))) from funext hcomap]
      exact hC.symm.isOpenMap.comp (hopen.isOpenMap.comp hD.isOpenMap)
  let _ : Algebra (ULift.{max v w} C) (ULift.{max v w} D) := fU.toAlgebra
  let schemeMap : AlgebraicGeometry.Scheme.Spec.obj
        (op (CommRingCat.of (ULift.{max v w} D))) ⟶
      AlgebraicGeometry.Scheme.Spec.obj
        (op (CommRingCat.of (ULift.{max v w} C))) :=
    AlgebraicGeometry.Spec.map (CommRingCat.ofHom fU)
  refine AlgebraicGeometry.IsOpenImmersion.of_forall_source_exists schemeMap
    (fun _ _ hxy => hopenU.injective hxy) fun q => ?_
  let q₀ := hD q
  let p₀ := PrimeSpectrum.comap f q₀
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hp, hg⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show p₀ ∈ Set.range (PrimeSpectrum.comap f) from ⟨q₀, rfl⟩)
      hopen.isOpen_range
  have hfg : f g ∉ q₀.asIdeal := by
    simpa [p₀, PrimeSpectrum.comap_asIdeal] using hp
  let Cg := Localization.Away g
  let Dg := Localization.Away (f g)
  let iC : ULift.{max v w} C →+* ULift.{max v w} Cg :=
    (algebraMap C Cg).ulift.{max v w, max v w}
  let iD : ULift.{max v w} D →+* ULift.{max v w} Dg :=
    (algebraMap D Dg).ulift.{max v w, max v w}
  let fAway : ULift.{max v w} Cg →+* ULift.{max v w} Dg :=
    (Localization.awayMap f g).ulift.{max v w, max v w}
  have awayMap_comp_algebraMap (x : C) :
      Localization.awayMap f g (algebraMap C Cg x) = algebraMap D Dg (f x) := by
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
  let _ : Algebra (ULift.{max v w} C) (ULift.{max v w} Cg) := iC.toAlgebra
  let _ : IsLocalization.Away (ULift.up g) (ULift.{max v w} Cg) := by
    refine IsLocalization.Away.mk (ULift.up g) ?_ ?_ ?_
    · change IsUnit (ULift.up (algebraMap C Cg g))
      exact IsUnit.map (ULift.ringEquiv : ULift.{max v w} Cg ≃+* Cg).symm.toMonoidHom
        (IsLocalization.map_units Cg
          ⟨g, (Submonoid.mem_powers_iff g g).mpr ⟨1, by simp⟩⟩)
    · intro z
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g z.down
      refine ⟨n, ⟨a⟩, ?_⟩
      apply ULift.ext
      simpa [iC, RingHom.algebraMap_toAlgebra] using ha
    · intro a b hab
      have hab' : algebraMap C Cg a.down = algebraMap C Cg b.down :=
        congrArg ULift.down hab
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq g hab'
      refine ⟨n, ?_⟩
      apply ULift.ext
      simpa using hn
  let _ : Algebra (ULift.{max v w} D) (ULift.{max v w} Dg) := iD.toAlgebra
  let _ : IsLocalization.Away (ULift.up (f g)) (ULift.{max v w} Dg) := by
    refine IsLocalization.Away.mk (ULift.up (f g)) ?_ ?_ ?_
    · change IsUnit (ULift.up (algebraMap D Dg (f g)))
      exact IsUnit.map (ULift.ringEquiv : ULift.{max v w} Dg ≃+* Dg).symm.toMonoidHom
        (IsLocalization.map_units Dg
          ⟨f g, (Submonoid.mem_powers_iff (f g) (f g)).mpr ⟨1, by simp⟩⟩)
    · intro z
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (f g) z.down
      refine ⟨n, ⟨a⟩, ?_⟩
      apply ULift.ext
      simpa [iD, RingHom.algebraMap_toAlgebra] using ha
    · intro a b hab
      have hab' : algebraMap D Dg a.down = algebraMap D Dg b.down :=
        congrArg ULift.down hab
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (f g) hab'
      refine ⟨n, ?_⟩
      apply ULift.ext
      simpa using hn
  have hCopen : AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom iC)) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (ULift.up g)
  have hDopen : AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom iD)) :=
    AlgebraicGeometry.IsOpenImmersion.of_isLocalization (ULift.up (f g))
  have hfAway : Function.Bijective fAway := by
    refine ⟨fun x y hxy => ULift.ext ((haway g hg).injective (congrArg ULift.down hxy)),
      fun z => ?_⟩
    obtain ⟨x, hx⟩ := (haway g hg).surjective z.down
    exact ⟨⟨x⟩, ULift.ext hx⟩
  let _ : IsIso (CommRingCat.ofHom fAway) :=
    (RingEquiv.toCommRingCatIso (RingEquiv.ofBijective fAway hfAway)).isIso_hom
  have hsq :
      AlgebraicGeometry.Spec.map (CommRingCat.ofHom iD) ≫
          AlgebraicGeometry.Spec.map (CommRingCat.ofHom fU) =
        AlgebraicGeometry.Spec.map (CommRingCat.ofHom fAway) ≫
          AlgebraicGeometry.Spec.map (CommRingCat.ofHom iC) := by
    rw [← AlgebraicGeometry.Spec.map_comp, ← AlgebraicGeometry.Spec.map_comp]
    congr 1
    ext x
    change algebraMap D Dg (f x.down) =
      Localization.awayMap f g (algebraMap C Cg x.down)
    exact (awayMap_comp_algebraMap x.down).symm
  have hcomp : AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom iD) ≫ schemeMap) := by
    rw [hsq]
    infer_instance
  have hq : q ∈ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom iD)).opensRange := by
    change (q : PrimeSpectrum (ULift.{max v w} D)) ∈ Set.range
      (PrimeSpectrum.comap (algebraMap (ULift.{max v w} D) (ULift.{max v w} Dg)))
    rw [PrimeSpectrum.localization_away_comap_range
      (R := ULift.{max v w} D) (S := ULift.{max v w} Dg)
      (r := ULift.up (f g))]
    change ULift.up (f g) ∉ (q : PrimeSpectrum (ULift.{max v w} D)).asIdeal
    have hnot : f g ∉
        (PrimeSpectrum.comap (eD.symm : D →+* ULift.{max v w} D) q).asIdeal := by
      simpa [q₀, hD, PrimeSpectrum.homeomorphOfRingEquiv] using hfg
    exact hnot
  exact ⟨_, AlgebraicGeometry.Spec.map (CommRingCat.ofHom iD), hDopen, hq, hcomp⟩

end SpecMapProof

end DCAG.Discriminant
