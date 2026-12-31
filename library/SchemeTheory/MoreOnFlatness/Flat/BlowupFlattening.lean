/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/BlowupFlattening.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.MoreOnFlatness.Flat.BlowupGeometricallyIntegralFibres
public import SchemeTheory.MoreOnMorphisms.ReducedFibreFromSmoothLocus

/-!
# Free strict transforms on an affine blowup, II

Let $R → S$ be flat and of finite presentation with geometrically integral fibres and let $f ∈ R$.
Let $M$ be a finite $S$-module that is of finite presentation away from $f$ and free of rank $r$ at
the primes $\mathfrak pS$ with $f ∉ \mathfrak p$. Then there is a finitely generated ideal $I$ with
$V(I) = V(f)$ such that on every chart of the blowup of $I$ the strict transform of $M$ is free of
rank $r$ near the generic points of the fibres.

## Main results

* `exists_fg_ideal_forall_blowup_chart_exists_away_basis`

## References

* [Stacks Project, Tag 05FT](https://stacks.math.columbia.edu/tag/05FT)
* [Stacks Project, Tag 0810](https://stacks.math.columbia.edu/tag/0810)
-/

@[expose] public section

open scoped TensorProduct

universe u v

/-- Let `R → S` be flat and of finite presentation with geometrically integral fibres and let
`f : R`. Let `M` be a finite `S`-module that is of finite presentation away from `f` and free of
rank `r` at every prime `pS` with `f ∉ p`. Then there is a finitely generated ideal `I` of `R` with
`V(I) = V(f)` such that, for every `a ∈ I` with chart `R' = R[I/a]` and `S' = S ⊗[R] R'`, the
quotient of `S' ⊗[S] M` by its `a`-power torsion is free of rank `r` away from some `g : S'` outside
`p'S'`, for every prime `p'` of `R'`. -/
@[stacks 0810]
theorem exists_fg_ideal_forall_blowup_chart_exists_away_basis
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] [Module.Flat R S]
    (M : Type v) [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]
    [Module.Finite S M] (f : R) (r : ℕ)
    (hfibre : ∀ (p : Ideal R) (hp : p.IsPrime),
      letI := hp
      Algebra.IsGeometricallyIntegral p.ResidueField (p.Fiber S))
    (hfp : Module.FinitePresentation (Localization.Away (algebraMap R S f))
      (LocalizedModule (Submonoid.powers (algebraMap R S f)) M))
    (hrank : ∀ (p : Ideal R) (hp : p.IsPrime), f ∉ p →
      letI := hp
      let q := Ideal.map (algebraMap R S) p
      ∀ hq : q.IsPrime,
        letI := hq
        Nonempty
          (LocalizedModule q.primeCompl M ≃ₗ[Localization q.primeCompl]
            (Fin r → Localization q.primeCompl))) :
    ∃ I : Ideal R, I.FG ∧
      (∀ (p : Ideal R), p.IsPrime → (f ∈ p ↔ I ≤ p)) ∧
      ∀ (a : R) (ha : a ∈ I),
        letI : Fact (a ∈ I) := ⟨ha⟩
        let R' := Blowup I a
        let S' := S ⊗[R] R'
        let N := S' ⊗[S] M
        let M' := N ⧸ Submodule.torsion' S' N
          (Submonoid.powers (algebraMap S S' (algebraMap R S a)))
        ∀ (p' : Ideal R') (_hp' : p'.IsPrime), ∃ g : S',
          g ∉ Ideal.map Algebra.TensorProduct.includeRight p' ∧
          Nonempty
            (LocalizedModule (Submonoid.powers g) M' ≃ₗ[Localization.Away g]
              (Fin r → Localization.Away g)) := by
  have : Module.Projective R S := by
    refine Algebra.projective_of_geometricallyIntegral_fibres ?_
    intro p hp
    let : Algebra p.ResidueField (S ⊗[R] p.ResidueField) := Algebra.TensorProduct.rightAlgebra
    refine Algebra.IsGeometricallyIntegral.of_algEquiv
      (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.comm R p.ResidueField S).toRingEquiv)
        (fun x ↦ by
          simp [Algebra.TensorProduct.comm_tmul,
            Algebra.TensorProduct.right_algebraMap_apply])) (hfibre p hp)
  exact exists_fg_ideal_forall_blowup_chart_exists_away_basis_of_projective
    R S M f r hfibre hfp hrank

end
