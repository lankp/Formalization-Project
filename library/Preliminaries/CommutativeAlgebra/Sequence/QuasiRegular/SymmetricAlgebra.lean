/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/SymmetricAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.CommutativeAlgebra.QuasiRegular.Algebra
public import Preliminaries.CommutativeAlgebra.SymmetricPower.MonomialBasis
public import Preliminaries.MoreOnAlgebra.RegularIdealSheaf.Algebra
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The conormal module of a quasi-regular sequence

Let `R` be a commutative ring, let `f : Fin c → R` be a finite sequence and let
`J = (f₀, …, f_{c-1})` be the ideal it generates.  The sequence is quasi-regular
(`RingTheory.Sequence.IsQuasiRegular`) if the map

`Φ : (R/J)[T₀, …, T_{c-1}] → ⨁_d J^d/J^{d+1}`

that sends `Tᵢ` to the class of `f i` is bijective; `Φ` is
`DCAG.RingTheory.QuasiRegular.associatedGradedMap`.  This file proves the statement in degree one:
the classes of the generators form a basis of `J/J²` over `R/J`.

## Main definitions

* `DCAG.RingTheory.QuasiRegular.generatorClass`: the class of `f i` in `J/J²`, the degree-one piece
  `Tcomp R f 1` of the associated graded module.
* `DCAG.RingTheory.QuasiRegular.basisGeneratorClass`: the basis of `J/J²` over `R/J` by these
  classes, for a sequence with `Φ` injective.

## Main results

* `DCAG.RingTheory.QuasiRegular.span_generatorClass` and
  `DCAG.RingTheory.QuasiRegular.linearIndependent_generatorClass`: the classes generate `J/J²` for
  every sequence, and are linearly independent if `Φ` is injective.
* `DCAG.RingTheory.QuasiRegular.bijective_associatedGradedMap_of_isQuasiRegular`: `Φ` is bijective
  for a quasi-regular sequence.

## Implementation notes

The statements have the bijectivity or injectivity of `Φ` as hypothesis and not
`RingTheory.Sequence.IsQuasiRegular`, which keeps the reindexing of `List.ofFn` out of the proofs;
the two conditions are the same by `DCAG.RingTheory.RegularIdealSheaf.isQuasiRegular_ofFn_iff`.

The classes are independent since `Φ` maps the linear polynomial `∑ᵢ āᵢ Tᵢ` into the single summand
`J/J²`, and the coefficients of the polynomial are determined by it.

## References

* [Stacks Project, Tag 061N](https://stacks.math.columbia.edu/tag/061N)
* [Stacks Project, Tag 061P](https://stacks.math.columbia.edu/tag/061P)
* [Stacks Project, Tag 063B](https://stacks.math.columbia.edu/tag/063B)
-/

@[expose] public section

namespace DCAG.RingTheory.QuasiRegular

variable {R : Type*} [CommRing R] {c : ℕ}

/-! ### Elementary lemmas on the associated graded module -/

/-- An element of `R` lies in `J^1 R` exactly when it lies in `J`. -/
private theorem mem_JpowM_one_iff {f : Fin c → R} {x : R} : x ∈ JpowM R f 1 ↔ x ∈ Jid f := by
  rw [JpowM_self, pow_one]

/-- A generator `f i` lies in `J^1 R = J`. -/
theorem mem_JpowM_one (f : Fin c → R) (i : Fin c) : f i ∈ JpowM R f 1 :=
  mem_JpowM_one_iff.mpr (Ideal.subset_span (Set.mem_range_self i))

/-- Graded classes in equal degrees of elements with equal underlying values agree.  This moves
the degree of a class past the dependency of `J^d/J^{d+1}` on `d`. -/
theorem gradedClass_congr (f : Fin c → R) {d d' : ℕ} (h : d = d') (a : JpowM R f d)
    (a' : JpowM R f d') (ha : (a : R) = (a' : R)) :
    gradedClass f d a = gradedClass f d' a' := by
  subst h
  rw [show a = a' from Subtype.ext ha]

/-! ### Degree one: the conormal module `J/J²` -/

/-- The class `f̄ᵢ` of the generator `f i` in the conormal module `J/J²`, the degree-one piece of
the associated graded module. -/
noncomputable def generatorClass (f : Fin c → R) (i : Fin c) : Tcomp R f 1 :=
  Submodule.Quotient.mk ⟨f i, mem_JpowM_one f i⟩

/-- The quasi-regularity map sends the variable `Tᵢ` to the class `f̄ᵢ` in the degree-one
summand. -/
theorem associatedGradedMap_X_eq (f : Fin c → R) (i : Fin c) :
    associatedGradedMap f (MvPolynomial.X i)
      = DirectSum.lof (qrRbar f) ℕ (fun n => Tcomp R f n) 1 (generatorClass f i) := by
  rw [associatedGradedMap_X, imgTargetLin_eq_gradedClass]
  exact gradedClass_congr f (show qrMdeg (Finsupp.single i 1) = 1 by
    simp [qrMdeg, Finsupp.single_apply]) _ ⟨f i, mem_JpowM_one f i⟩
    (by simp [fpow, Finsupp.single_apply])

/-- The scalar `a mod J` acts on the generator class `f̄ᵢ` as the class of `a · f i`. -/
theorem smul_generatorClass (f : Fin c → R) (a : R) (i : Fin c)
    (hmem : a * f i ∈ JpowM R f 1) :
    (Ideal.Quotient.mk (Jid f) a) • generatorClass f i
      = Submodule.Quotient.mk ⟨a * f i, hmem⟩ := by
  have h : (Ideal.Quotient.mk (Jid f) a) • generatorClass f i = a • generatorClass f i := by
    rw [show (Ideal.Quotient.mk (Jid f) a) = a • (1 : qrRbar f) by
      simp [Algebra.smul_def, Ideal.Quotient.algebraMap_eq], smul_assoc, one_smul]
  exact h.trans (map_smul (Submodule.mkQ _) a _).symm

/-- **The classes of the generators span `J/J²` over `R/J`**, for any finite sequence: an element
of `J` is a combination `∑ᵢ aᵢ f i`, and its class is the matching combination of the classes. -/
theorem span_generatorClass (f : Fin c → R) :
    Submodule.span (qrRbar f) (Set.range (generatorClass f)) = ⊤ := by
  refine top_unique fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (mem_JpowM_one_iff.mp z.2)
    have hmem : ∀ i, a i * f i ∈ JpowM R f 1 := fun i =>
      mem_JpowM_one_iff.mpr (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self i)))
    have hsum : ∑ i, (⟨a i * f i, hmem i⟩ : JpowM R f 1) = z := by
      refine Subtype.ext ?_
      rw [AddSubmonoidClass.coe_finsetSum]
      simpa [smul_eq_mul] using ha
    have key : ∑ i, (Ideal.Quotient.mk (Jid f) (a i)) • generatorClass f i
        = (Submodule.Quotient.mk z : Tcomp R f 1) :=
      calc ∑ i, (Ideal.Quotient.mk (Jid f) (a i)) • generatorClass f i
          = ∑ i, (Tsub R f 1).mkQ ⟨a i * f i, hmem i⟩ :=
            Finset.sum_congr rfl fun i _ => smul_generatorClass f (a i) i (hmem i)
        _ = (Tsub R f 1).mkQ (∑ i, (⟨a i * f i, hmem i⟩ : JpowM R f 1)) := (map_sum _ _ _).symm
        _ = (Submodule.Quotient.mk z : Tcomp R f 1) := by rw [hsum]; rfl
    rw [← key]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **The classes of the generators are linearly independent in `J/J²` over `R/J`** when the
quasi-regularity map is injective. -/
theorem linearIndependent_generatorClass (f : Fin c → R)
    (h : Function.Injective (associatedGradedMap f)) :
    LinearIndependent (qrRbar f) (generatorClass f) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have hp : associatedGradedMap f
        (∑ j, g j • (MvPolynomial.X j : MvPolynomial (Fin c) (qrRbar f)))
      = DirectSum.lof (qrRbar f) ℕ (fun n => Tcomp R f n) 1
          (∑ j, g j • generatorClass f j) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, map_smul, associatedGradedMap_X_eq]
  rw [hg, map_zero] at hp
  have hzero : (∑ j, g j • (MvPolynomial.X j : MvPolynomial (Fin c) (qrRbar f))) = 0 :=
    h (hp.trans (map_zero _).symm)
  have hc := congrArg (fun p : MvPolynomial (Fin c) (qrRbar f) => p.coeff (Finsupp.single i 1))
    hzero
  simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hco : ∀ j : Fin c,
      (g j • (MvPolynomial.X j : MvPolynomial (Fin c) (qrRbar f))).coeff (Finsupp.single i 1)
      = if j = i then g j else 0 := by
    intro j
    rw [show g j • (MvPolynomial.X j : MvPolynomial (Fin c) (qrRbar f))
        = MvPolynomial.monomial (Finsupp.single j 1) (g j) by
      rw [MvPolynomial.X, MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
      MvPolynomial.coeff_monomial]
    exact if_congr (Finsupp.single_left_inj one_ne_zero) rfl rfl
  rw [Finset.sum_congr rfl fun j _ => hco j] at hc
  simpa using hc

/-- **The conormal module `J/J²` of a quasi-regular sequence is free on the classes of the
generators**, over `R/J`. -/
@[ega "IV 16.9.3" "(i), special case", sga "1 II 4.14" "(ii)", sga "7 VI 4.14" "more general"]
noncomputable def basisGeneratorClass (f : Fin c → R)
    (h : Function.Injective (associatedGradedMap f)) :
    Module.Basis (Fin c) (qrRbar f) (Tcomp R f 1) :=
  Module.Basis.mk (linearIndependent_generatorClass f h) (span_generatorClass f).ge

/-! ### The hypothesis is quasi-regularity -/

/-- The hypothesis used throughout this file is quasi-regularity of the sequence in the sense of
Stacks tag 061P, by `DCAG.RingTheory.RegularIdealSheaf.isQuasiRegular_ofFn_iff`. -/
theorem bijective_associatedGradedMap_of_isQuasiRegular (f : Fin c → R)
    (h : RingTheory.Sequence.IsQuasiRegular R (List.ofFn f)) :
    Function.Bijective (associatedGradedMap f) :=
  (DCAG.RingTheory.RegularIdealSheaf.isQuasiRegular_ofFn_iff f).mp h

end DCAG.RingTheory.QuasiRegular

end
