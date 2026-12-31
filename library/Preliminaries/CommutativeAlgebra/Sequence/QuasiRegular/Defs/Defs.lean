/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Sequence/QuasiRegular/Defs/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Quasi-regular sequences

## Main definitions

* `RingTheory.Sequence.IsQuasiRegular M rs`: the canonical map
  `(R/J)[X_1, …, X_c] ⊗_{R/J} (M/JM) → ⨁_{n ≥ 0} J^n M / J^{n+1} M` of the sequence
  `rs = f_1, …, f_c`, with `J = (f_1, …, f_c)`, is an isomorphism.

## Main results

* `RingTheory.Sequence.isQuasiRegular_map_iff`: the image of `rs` in an `R`-algebra is quasi-regular
  if and only if the canonical map indexed by `rs` is bijective.

## References

* [Stacks Project, Tag 061N](https://stacks.math.columbia.edu/tag/061N)
-/

@[expose] public section

namespace RingTheory.Sequence

/-- **Stacks 061N.** A sequence `rs = f_1, …, f_c` in `R` is *`M`-quasi-regular* if the canonical
map `(R/J)[X_1, …, X_c] ⊗_{R/J} (M/JM) → ⨁_{n ≥ 0} J^n M / J^{n+1} M`, `X^e ⊗ m̄ ↦ f^e m`, with
`J = (f_1, …, f_c)`, is an isomorphism. -/
@[stacks 061P,
  ega "0 15.1.7" "quasi-regular half",
  ega "0 15.1.4" "M-quasi-regular",
  ega "0 15.2.2" "special case",
  ega "IV 19.5.1",
  ega "IV 19.5.5.2" "more general"]
def IsQuasiRegular {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
    (rs : List R) : Prop :=
  Function.Bijective (quasiRegularCanonicalMap (M := M) fun i : Fin rs.length ↦ rs[i])

/-- Quasi-regularity of the image of a list in an `R`-algebra `S`, read off the canonical map
indexed by `Fin rs.length`. -/
theorem isQuasiRegular_map_iff {R : Type*} [CommRing R] (rs : List R) (S : Type*)
    [CommRing S] [Algebra R S] (N : Type*) [AddCommGroup N] [Module S N] :
    IsQuasiRegular N (rs.map (algebraMap R S)) ↔
      Function.Bijective
        (quasiRegularCanonicalMap (M := N) (fun i : Fin rs.length ↦ algebraMap R S rs[i])) :=
  bijective_quasiRegularCanonicalMap_congr (List.length_map ..) _ _ fun _ ↦ by simp

end RingTheory.Sequence
