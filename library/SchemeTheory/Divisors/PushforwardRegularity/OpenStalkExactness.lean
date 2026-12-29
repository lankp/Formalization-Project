/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PushforwardRegularity/OpenStalkExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.SheavesOfModules.Exactness

/-!
# The quotient sequence of a flat pushforward at a stalk, after restricting the base

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes, let `F` be an
`𝒪_X`-module flat over `S`, let `s : S` and let `a ∈ 𝒪_{S,s}` be a nonzerodivisor. Inside the
proof of [Stacks, Tag 0EY0] one shrinks `S` to an open neighbourhood `U ∋ s` on which `a` is
represented by an actual section `r`, forms the quotient `F' / r F'` of the inverse image `F'` of
`F` on `X ×_S U`, and reads the exactness statement
`(f_* F)_s --a--> (f_* F)_s ⟶ (f'_* (F'/rF'))_t` off the base-change comparison map
`c : (f_* F)_s ⟶ (f'_* F')_t`.

`StacksFrontier/AlgebraicGeometry/PushforwardRegularity/Quotient.lean` proves that exactness
statement on `S` itself, and
`StacksFrontier/AlgebraicGeometry/PushforwardRegularity/OpenBaseChange.lean` proves that `c` is
an isomorphism of abelian groups. What is missing, and what this file supplies, is the
*semilinearity* of `c` over the ring isomorphism `𝒪_{S,s} ≅ 𝒪_{U,t}` and the transport of
flatness over `S` to flatness over `U`; with those two the statement over `U` follows from the
statement over `S` applied to `f' : X ×_S U ⟶ U`.

Both come from one computation. For an open immersion `h : X' ⟶ X` and an `𝒪_X`-module `M`,
Mathlib's `Scheme.Modules.restrictStalkNatIso` identifies the stalk of `M` at `h x'` with the
stalk of its restriction at `x'`, and that identification is semilinear over `h.stalkMap x'`
(`restrictStalkInv_smul`): on germs it is the statement that the action of `Γ(X', U)` on
`Γ(M ∣_h, U) = Γ(M, h ''ᵁ U)` is the action of `Γ(X, h ''ᵁ U)` transported by `h.appIso U`.
Composing with the comparison of restriction and inverse image gives the semilinear
identification `pullbackStalkComparison` of the stalk of `F` with the stalk of `h^* F`, which is
simultaneously `𝒪_S`-*linear* for the composite morphism to `S` — whence flatness transports —
and the first factor of `c`.

## Main results

* `DCAG.RingTheory.Flat.flat_of_ringEquiv`: flatness transports along a ring isomorphism.

## Implementation notes

The multiplication endomorphism `m` of the inverse image is taken as a parameter together with
its action on sections, exactly as in `stalkMap_cokernel_eq_zero_iff`, rather than constructed.
This is what keeps the statement usable both for a multiplication map built on `X ×_S U` and for
one transported from the base, and no such endomorphism exists in Mathlib or in either Lean tree
to reuse.

Several statements are deliberately restated at one spelling before being rewritten with
(`germM_smul` for `PresheafOfModules.germ_smul`, `stalkMapM` for a stalk map, the `hmem`
membership proofs taken as parameters): `TopCat.Presheaf.stalk F x` and
`(TopCat.Presheaf.stalkFunctor C x).obj F` are definitionally equal and not syntactically equal,
as are `X.presheaf` and `(sheafToPresheaf _ _).obj X.sheaf`, and a goal mixing two such
spellings is not type-correct at `implicit` transparency, so `rw` and `simp` refuse it.

`flat_of_ringEquiv` is proved by `Module.Flat.trans` for the algebra structure given by the
inverse isomorphism, rather than by transporting the flatness criterion, because the submodule
lattices are literally the same; Mathlib has no ring-isomorphism transport for `Module.Flat`.

The universe is the single scheme universe `u` throughout.

## References

* [Stacks Project, Tag 0EY0](https://stacks.math.columbia.edu/tag/0EY0)
* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

namespace DCAG.RingTheory.Flat

/-- **Flatness transports along a ring isomorphism.** If `e : R ≃+* R'` and a module carries
actions of both rings that agree through `e`, then flatness over `R` implies flatness over
`R'`. -/
lemma flat_of_ringEquiv {R R' N : Type u} [CommRing R] [CommRing R'] [AddCommGroup N]
    [Module R N] [Module R' N] (e : R ≃+* R')
    (hcompat : ∀ (a : R) (n : N), a • n = e a • n) [Module.Flat R N] :
    Module.Flat R' N := by
  let _ : Algebra R' R := (e.symm : R' →+* R).toAlgebra
  have halg : ∀ (b : R') (x : R), b • x = e.symm b * x := fun _ _ => rfl
  have hflatRR' : Module.Flat R' R := by
    refine Module.Flat.of_linearEquiv (R := R') (N := R) (M := R')
      { toFun := e, invFun := e.symm, map_add' := e.map_add
        map_smul' := fun b x => by
          rw [halg b x, map_mul, e.apply_symm_apply]
          rfl
        left_inv := e.symm_apply_apply, right_inv := e.apply_symm_apply }
  let _ : IsScalarTower R' R N := ⟨fun b x n => by
    rw [halg b x, hcompat (e.symm b * x) n, map_mul, e.apply_symm_apply, mul_smul,
      hcompat x n]⟩
  exact Module.Flat.trans R' R N

end DCAG.RingTheory.Flat

end
