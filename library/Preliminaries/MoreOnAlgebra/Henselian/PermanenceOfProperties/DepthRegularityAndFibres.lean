/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/PermanenceOfProperties/DepthRegularityAndFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.FormalFibres.HenselizationShared
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions

/-!
# Permanence under henselization: depth, Cohen–Macaulayness, regularity, and fibres

## References

* [Stacks Project, Tag 06LL](https://stacks.math.columbia.edu/tag/06LL)
* [Stacks Project, Tag 06LM](https://stacks.math.columbia.edu/tag/06LM)
* [Stacks Project, Tag 06LN](https://stacks.math.columbia.edu/tag/06LN)
* [Stacks Project, Tag 0AP3](https://stacks.math.columbia.edu/tag/0AP3)
* [Stacks Project, Tag 07QQ](https://stacks.math.columbia.edu/tag/07QQ)
-/

@[expose] public section

/-! ### Stacks Tag 06LL -/

section

section

end

end

/-! ### Stacks Tag 06LM -/

section

section

end

end

/-! ### Stacks Tag 06LN -/

section

section

end

end

/-! ### Stacks Tag 0AP3 -/

section

section

end

end

/-! ### Stacks Tag 07QQ -/

section

section

open IsLocalRing

universe u v

open CategoryTheory CategoryTheory.Limits

/-- Let `Rh` and `Rsh` be respectively a henselization and a strict henselization of a
Noetherian local ring `R`. Over every prime `p` of `R`, their fibres are finite products of the
residue fields at exactly the primes lying over `p`, and all the corresponding residue-field
extensions are separable algebraic. See also [EGA, IV 18.8.12]. -/
@[stacks 07QQ]
theorem henselization_fibres_equiv_pi_residueFields
    (R Rh Rsh : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    [IsHenselization R (ResidueField R) Rh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R κsep Rsh]
    (p : Ideal R) [p.IsPrime] :
    (∃ (t : ℕ) (q : Fin t → Ideal Rh) (hq : ∀ i, (q i).IsPrime)
        (hlo : ∀ i, (q i).LiesOver p),
      (letI : ∀ i, (q i).IsPrime := hq
       letI : ∀ i, Algebra p.ResidueField (q i).ResidueField := fun i ↦
         (Ideal.ResidueField.map p (q i) (algebraMap R Rh) (hlo i).over).toAlgebra
       Nonempty
         (TensorProduct R p.ResidueField Rh ≃ₐ[p.ResidueField]
           (∀ i, (q i).ResidueField)) ∧
       (∀ i, Algebra.IsSeparable p.ResidueField (q i).ResidueField) ∧
       (∀ i, Algebra.IsAlgebraic p.ResidueField (q i).ResidueField)) ∧
      Function.Injective q ∧
      (∀ q' : Ideal Rh, ∀ _ : q'.IsPrime, q'.LiesOver p ↔ ∃ i, q i = q')) ∧
    (∃ (s : ℕ) (r : Fin s → Ideal Rsh) (hr : ∀ i, (r i).IsPrime)
        (hlo : ∀ i, (r i).LiesOver p),
      (letI : ∀ i, (r i).IsPrime := hr
       letI : ∀ i, Algebra p.ResidueField (r i).ResidueField := fun i ↦
         (Ideal.ResidueField.map p (r i) (algebraMap R Rsh) (hlo i).over).toAlgebra
       Nonempty
         (TensorProduct R p.ResidueField Rsh ≃ₐ[p.ResidueField]
           (∀ i, (r i).ResidueField)) ∧
       (∀ i, Algebra.IsSeparable p.ResidueField (r i).ResidueField) ∧
       (∀ i, Algebra.IsAlgebraic p.ResidueField (r i).ResidueField)) ∧
      Function.Injective r ∧
      (∀ r' : Ideal Rsh, ∀ _ : r'.IsPrime, r'.LiesOver p ↔ ∃ i, r i = r')) := by
  have hnoeth := isNoetherianRing_iff_henselizations R Rh Rsh κsep
  have : IsNoetherianRing Rh := hnoeth.1.mp inferInstance
  have : IsNoetherianRing Rsh := hnoeth.2.mp inferInstance
  constructor
  · exact Algebra.IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField
      (DCAG.Henselization.Shared.isFilteredColimitEtale_of_ind R Rh
        (IsHenselization.ind_etale_of_universe_le (R := R) (ResidueField R) (Rh := Rh))) p
  · exact Algebra.IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField
      (DCAG.Henselization.Shared.isFilteredColimitEtale_of_ind R Rsh
        (IsHenselization.ind_etale_of_universe_le (R := R) κsep (Rh := Rsh))) p

end

end
