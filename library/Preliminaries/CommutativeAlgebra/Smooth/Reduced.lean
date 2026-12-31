/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular

/-!
# Smooth algebras over a reduced ring

## Main results

* `Algebra.isReduced_of_smooth`: a smooth algebra over a reduced ring is reduced.

## References

* [Stacks Project, Tag 00NP](https://stacks.math.columbia.edu/tag/00NP)
* [Stacks Project, Tag 00TV](https://stacks.math.columbia.edu/tag/00TV)
* [Stacks Project, Tag 033B](https://stacks.math.columbia.edu/tag/033B)
* [Stacks Project, Tag 0C21](https://stacks.math.columbia.edu/tag/0C21)
-/

@[expose] public section

open TensorProduct

namespace DCAG.Smooth.ReducedBase

/-- Every model `Ap` of the localization of a smooth algebra `A` over a perfect field `k` at a prime
`p` is a regular local ring: the residue field `κ(p)` is a separable extension of `k`, so smoothness
of `A` at `p` is regularity of `A_p` by Lemma 00TV. See also [EGA, IV 17.15.1], [EGA, IV 17.15.9],
[SGA, 1 II 5.10]. -/
private lemma isRegularLocalRing_of_smooth_of_perfectField {k A : Type*} [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] (p : Ideal A) [p.IsPrime]
    (Ap : Type*) [CommRing Ap] [Algebra A Ap] [IsLocalization.AtPrime Ap p] :
    IsRegularLocalRing Ap := by
  have : Algebra.IsSeparableExtension k p.ResidueField :=
    Algebra.isSeparableExtension_of_perfectField k p.ResidueField
  refine (Algebra.isSmoothAt_iff_isRegularLocalRing (k := k) p Ap).mp ?_
  have : Algebra.FormallySmooth A (Localization.AtPrime p) := .of_isLocalization p.primeCompl
  exact .comp k A (Localization.AtPrime p)

/-- A smooth algebra over a perfect field is reduced: it is regular at every maximal ideal, and a
regular local ring is a domain by Lemma 00NP. -/
private lemma isReduced_of_smooth_of_perfectField (k A : Type*) [Field k] [PerfectField k]
    [CommRing A] [Algebra k A] [Algebra.Smooth k A] : IsReduced A :=
  isReduced_ofLocalizationMaximal A fun J hJ ↦
    have := hJ.isPrime
    have := isRegularLocalRing_of_smooth_of_perfectField (k := k) J (Localization.AtPrime J)
    have := IsRegularLocalRing.isDomain (Localization.AtPrime J)
    inferInstance

/-- Its base change to the algebraic closure of the base field is smooth over a perfect field, hence
reduced. -/
private lemma isGeometricallyReduced_of_smooth (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [Algebra.Smooth k A] : Algebra.IsGeometricallyReduced k A :=
  (Algebra.isGeometricallyReduced_field_iff k A).mpr
    (isReduced_of_smooth_of_perfectField (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] A))

/-- The Noetherian case of Stacks 033B: a smooth algebra over a reduced Noetherian ring is reduced.
The fibres are smooth over a field, hence reduced, and reducedness ascends along a flat ring map of
Noetherian rings with reduced fibres (Lemma 0C21). -/
private lemma isReduced_of_smooth_of_isNoetherianRing (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [IsNoetherianRing R] [IsReduced R] [Algebra.Smooth R S] : IsReduced S :=
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  isReduced_of_flat_of_isReduced_fiber (R := R) (S := S) fun p _ ↦
    have := isGeometricallyReduced_of_smooth p.ResidueField (p.Fiber S)
    Algebra.isReduced_of_isGeometricallyReduced p.ResidueField

/-- Let `R₀` be of finite type over `ℤ`, let `R` be a reduced `R₀`-algebra and let `S₀` be a smooth
one. Then `S₀ ⊗ B` is reduced for every finitely generated subalgebra `B ⊆ R`. -/
private lemma isReduced_tensorProduct_of_smooth_of_fg {R₀ R S₀ : Type*} [CommRing R₀] [CommRing R]
    [CommRing S₀] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra.FiniteType ℤ R₀] [IsReduced R]
    [Algebra.Smooth R₀ S₀] (B : Subalgebra R₀ R) (hB : B.FG) : IsReduced (S₀ ⊗[R₀] B) :=
  have : Algebra.FiniteType ℤ B := ‹Algebra.FiniteType ℤ R₀›.trans ⟨B.fg_top.mpr hB⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have : IsReduced (B ⊗[R₀] S₀) := isReduced_of_smooth_of_isNoetherianRing B (B ⊗[R₀] S₀)
  isReduced_of_injective (Algebra.TensorProduct.comm R₀ S₀ B) (AlgEquiv.injective _)

/-- Let `R → S` be a smooth ring map. If `R` is reduced, then `S` is reduced. See also
[SGA, 1 II 3.1]. -/
@[stacks 033B]
theorem _root_.Algebra.isReduced_of_smooth (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S]
    [Algebra.Smooth R S] [IsReduced R] : IsReduced S := by
  obtain ⟨R₀, S₀, _, _, hR₀, _, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R S
  have : Algebra.FiniteType ℤ R₀ := ⟨R₀.fg_top.mpr hR₀⟩
  have : IsReduced (S₀ ⊗[R₀] R) :=
    IsReduced.tensorProduct_of_flat_of_forall_fg
      (isReduced_tensorProduct_of_smooth_of_fg (S₀ := S₀))
  exact isReduced_of_injective
    (e.toRingEquiv.trans (Algebra.TensorProduct.comm R₀ R S₀).toRingEquiv) (RingEquiv.injective _)

end DCAG.Smooth.ReducedBase
