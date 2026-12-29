/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/PermanenceOfProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Smooth.Flat
import Preliminaries.CommutativeAlgebra.CompleteIntersection.BaseChange
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.Etale.Height
public import Preliminaries.Tags.StacksAttribute

/-!
# Permanence of local properties under étale maps

Let `A → B` be an étale ring map and `𝔮 ⊂ B` a prime lying over `𝔭 ⊂ A`. Then `A_𝔭` is
Noetherian, resp. regular, if and only if `B_𝔮` is; the Noetherian statement holds more generally
for flat ring maps of finite type. An étale algebra over a Dedekind domain is a finite product of
Dedekind domains, and its localization at a maximal ideal with nonzero contraction to the base
is a discrete valuation ring.

## Main results

* `isNoetherianRing_localization_iff_of_flat_of_finiteType`: for a flat finite type map, `A_𝔭` is
  Noetherian if and only if `B_𝔮` is.
* `isNoetherianRing_localization_iff_of_etale`: the same for an étale map.
* `isRegularLocalRing_localization_iff_of_etale`: for an étale map, `A_𝔭` is regular if and only
  if `B_𝔮` is.

## References

* [Stacks Project, Tag 0AGY](https://stacks.math.columbia.edu/tag/0AGY)
* [Stacks Project, Tag 0AGZ](https://stacks.math.columbia.edu/tag/0AGZ)
* [Stacks Project, Tag 0AH0](https://stacks.math.columbia.edu/tag/0AH0)
* [Stacks Project, Tag 0AP2](https://stacks.math.columbia.edu/tag/0AP2)
-/

@[expose] public section

/-! ### Noetherian local rings -/

section

section

public section

/-- For a flat finite type map, the local rings at primes lying over one another are Noetherian
simultaneously. -/
@[stacks 0AGZ]
public theorem isNoetherianRing_localization_iff_of_flat_of_finiteType
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] [Algebra.FiniteType A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    IsNoetherianRing (Localization.AtPrime p) ↔
      IsNoetherianRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.EssFiniteType A (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp A B (Localization.AtPrime q)
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp A _ _
  refine ⟨fun _ ↦ Algebra.EssFiniteType.isNoetherianRing (Localization.AtPrime p) _,
    fun _ ↦ ?_⟩
  have : Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat
    (A := Localization.AtPrime q)
    (isNoetherian_of_linearEquiv
      (Algebra.TensorProduct.rid (Localization.AtPrime p) (Localization.AtPrime q)
        (Localization.AtPrime q)).symm.toLinearEquiv)

end

end

section

@[expose] public section

/-- For an étale map, the local rings at primes lying over one another are Noetherian
simultaneously. -/
@[stacks 0AGY "Lemma 0AGZ of the section: for an étale ring map `A → B` and a prime `𝔮 ⊂ B`
lying over `𝔭 ⊂ A`, `A_𝔭` is Noetherian if and only if `B_𝔮` is."]
public lemma isNoetherianRing_localization_iff_of_etale
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    IsNoetherianRing (Localization.AtPrime p) ↔
      IsNoetherianRing (Localization.AtPrime q) :=
  isNoetherianRing_localization_iff_of_flat_of_finiteType p q

end

end

end

/-! ### Regular local rings -/

section

section

open IsLocalRing
open scoped TensorProduct

/-- For an étale map, the local rings at primes lying over one another have the same dimension. -/
private lemma ringKrullDim_localization_eq_of_etale
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    ringKrullDim (Localization.AtPrime p) = ringKrullDim (Localization.AtPrime q) :=
  RingHom.Etale.ringKrullDim_localization_atPrime_eq (f := algebraMap A B)
    (RingHom.etale_algebraMap.mpr inferInstance) p q (q.over_def p)

/-- Local rings at corresponding primes under an étale ring map are regular simultaneously. -/
@[stacks 0AH0]
public theorem isRegularLocalRing_localization_iff_of_etale
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Algebra.Etale A B]
    (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime] [q.LiesOver p] :
    IsRegularLocalRing (Localization.AtPrime p) ↔
      IsRegularLocalRing (Localization.AtPrime q) := by
  let := Localization.AtPrime.algebraOfLiesOver p q
  have hdim := ringKrullDim_localization_eq_of_etale p q
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp A _ _
  constructor
  · intro hreg
    have : IsNoetherianRing (Localization.AtPrime p) := hreg.toIsNoetherian
    have : IsNoetherianRing (Localization.AtPrime q) :=
      isNoetherianRing_localization_iff_of_etale p q |>.mp inferInstance
    rw [isRegularLocalRing_iff,
      ← Algebra.FormallyUnramified.map_maximalIdeal (R := Localization.AtPrime p),
      DCAG.CompleteIntersection.BaseChange.spanFinrank_map_of_flat_of_isLocalHom _
        (IsNoetherian.noetherian _), hreg.spanFinrank_maximalIdeal, hdim]
  · intro hreg
    have : IsNoetherianRing (Localization.AtPrime q) := hreg.toIsNoetherian
    have : IsNoetherianRing (Localization.AtPrime p) :=
      isNoetherianRing_localization_iff_of_etale p q |>.mpr inferInstance
    rw [isRegularLocalRing_iff,
      ← DCAG.CompleteIntersection.BaseChange.spanFinrank_map_of_flat_of_isLocalHom
        (A' := Localization.AtPrime q) (maximalIdeal (Localization.AtPrime p))
        (IsNoetherian.noetherian _),
      Algebra.FormallyUnramified.map_maximalIdeal,
      hreg.spanFinrank_maximalIdeal, ← hdim]

attribute [stacks 0AGY "Lemma 0AH0 of the section: for an étale ring map `A → B` and a prime
`𝔮 ⊂ B` lying over `𝔭 ⊂ A`, `A_𝔭` is regular if and only if `B_𝔮` is."]
  isRegularLocalRing_localization_iff_of_etale

end

end

end
