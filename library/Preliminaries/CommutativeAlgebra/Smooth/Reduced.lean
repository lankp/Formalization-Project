/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.RingTheory.LocalProperties.Reduced

public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
import Preliminaries.Tags.EgaSgaAttribute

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

@[expose] public section

open TensorProduct

namespace DCAG.Smooth.ReducedBase

/-- **A smooth algebra over a perfect field is regular.** Every model `Ap` of the localization of a
smooth algebra `A` over a perfect field `k` at a prime `p` is a regular local ring: the residue
field `κ(p)` is a separable extension of `k`, so smoothness of `A` at `p` is regularity of `A_p` by
Lemma 00TV. -/
@[ega "IV 17.15.1" "special case",
  ega "IV 17.15.9" "b ⇒ a",
  sga "1 II 5.10" "smooth implies regular"]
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
  isReduced_ofLocalizationMaximal A fun J hJ =>
    have := hJ.isPrime
    have := isRegularLocalRing_of_smooth_of_perfectField (k := k) J (Localization.AtPrime J)
    have := IsRegularLocalRing.isDomain (Localization.AtPrime J)
    inferInstance

/-- **A smooth algebra over a field is geometrically reduced.** Its base change to the algebraic
closure of the base field is smooth over a perfect field, hence reduced. -/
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
  isReduced_of_flat_of_isReduced_fiber (R := R) (S := S) fun p _ =>
    have := isGeometricallyReduced_of_smooth p.ResidueField (p.Fiber S)
    Algebra.isReduced_of_isGeometricallyReduced p.ResidueField

/-- The finitely generated stage of the limit argument. Let `R` be a reduced `R₀`-algebra with `R₀`
of finite type over `𝐙`, and let `S₀` be a smooth `R₀`-algebra. Then `S₀ ⊗_{R₀} B` is reduced for
every finitely generated `R₀`-subalgebra `B ⊆ R`: such a `B` is of finite type over `𝐙`, hence
Noetherian, and is reduced as a subring of `R`, so the Noetherian case applies. -/
private lemma isReduced_tensorProduct_of_smooth_of_fg {R₀ R S₀ : Type*} [CommRing R₀] [CommRing R]
    [CommRing S₀] [Algebra R₀ R] [Algebra R₀ S₀] [Algebra.FiniteType ℤ R₀] [IsReduced R]
    [Algebra.Smooth R₀ S₀] (B : Subalgebra R₀ R) (hB : B.FG) : IsReduced (S₀ ⊗[R₀] B) :=
  have : Algebra.FiniteType ℤ B := ‹Algebra.FiniteType ℤ R₀›.trans ⟨B.fg_top.mpr hB⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  have : IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  have : IsReduced (B ⊗[R₀] S₀) := isReduced_of_smooth_of_isNoetherianRing B (B ⊗[R₀] S₀)
  isReduced_of_injective (Algebra.TensorProduct.comm R₀ S₀ B) (AlgEquiv.injective _)

/-- **Stacks Tag 033B.** Let `R → S` be a smooth ring map. If `R` is reduced, then `S` is
reduced. -/
@[stacks 033B "The ring map is an `Algebra R S` instance and smoothness of it is Mathlib's \
  `Algebra.Smooth R S` (equivalently `(algebraMap R S).Smooth`, by `RingHom.smooth_algebraMap`); \
  reducedness is `IsReduced`. No Noetherian hypothesis, so this is not an instance of Mathlib's \
  `AlgebraicGeometry.GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian`.", sga "1 II 3.1" "reduced, O_y ⇒ O_x"]
public theorem _root_.Algebra.isReduced_of_smooth (R S : Type*) [CommRing R] [CommRing S]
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

end

@[expose] public section

end
