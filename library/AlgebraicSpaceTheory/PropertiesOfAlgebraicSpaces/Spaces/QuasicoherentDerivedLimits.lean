/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedLimits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Preliminaries.CohomologyOnSites.DerivedLimit.InverseLimitOfAcyclicTower
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceAcyclicCover
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived inverse limits with quasi-coherent cohomology on an algebraic space

Let `S` be a scheme, let `X` be an algebraic space over `S` and work on the small étale ringed
site of `X`.

* If `E` is an object of `D_QCoh(𝒪_X)` then the canonical map `E ⟶ R lim τ_{≥ -n} E` into a
  derived limit of the tower of canonical truncations from below is an isomorphism.
* If `(K_n)` is an inverse system of `D_QCoh(𝒪_X)` whose transition maps on cohomology sheaves
  are surjective, then the ordinary inverse limit `lim H^q(K_n)`, placed in degree zero, is
  already the derived inverse limit of the system `n ↦ H^q(K_n)`, and `lim H^q(K_n)` has no
  higher cohomology on an affine étale chart.

Both arguments are the source's.  The affine étale charts cover the small étale site, and on an
affine chart a quasi-coherent module has no higher cohomology and a surjection of quasi-coherent
modules is surjective on sections; feeding that into the site-theoretic criteria of Tags 0D6P
and 0BKY gives the three statements.  Surjectivity on sections makes each tower of sections over
an affine chart Mittag-Leffler, so its first derived inverse limit vanishes, which is the
remaining input of Tag 0BKY.

## Main results

* `AlgebraicGeometry.Space.isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects`: Stacks 08F6 at
  a free module
  universe, from its inputs on the affine étale charts.

The tags are registered on the forms with those inputs supplied, at the module universe of the
structure rings:
`AlgebraicGeometry.Space.isIso_of_isDerivedLimit_truncGETower_ringUniverse` (08F6) and the
three clauses of 0D3E, all in
`StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedLimitsCohomology.lean`.

## Implementation notes

*The inputs, and why they are arguments.*  The statements here are given at a free module
universe `m`, and three inputs are explicit arguments.  At the module universe `u` of the
structure rings each of them is a theorem of this library, and the registered forms of the tags
supply them there.

* `hcover` is the statement that every étale chart of `X` is covered, in the small étale
  topology, by affine étale charts.  The library has the cover-dense form of this — the
  inclusion of the affine étale charts is a special cocontinuous functor,
  `AlgebraicGeometry.Space.AffineEtale.inclusion_isSpecialCocontinuous`, Stacks 04JS — but
  `CategoryTheory.GrothendieckTopology.HasEnoughObjects` indexes its covering families in the
  morphism universe `u` of the site, whereas the covering families produced there are indexed in
  `u + 1`; the reindexed form is `AlgebraicGeometry.Space.hasEnoughObjects_isAffineChart`.
* `h03DW` and `h03DWab` are the two readings — in modules over the sections of the structure
  sheaf, and in abelian groups — of the vanishing of the higher cohomology of a quasi-coherent
  module on an affine étale chart.  That is the étale-site analogue of Serre's criterion
  (Stacks 01XB), namely Stacks 03DW, equivalently Descent, Proposition 03DX (2).  At module
  universe `u` they are `AlgebraicGeometry.Space.isZero_rightDerived_evaluation_of_isAffineChart`
  and `AlgebraicGeometry.Space.isZero_rightDerived_sectionsFunctor_of_isAffineChart`.  The two
  readings are separate arguments because the two site-theoretic
  criteria used below phrase acyclicity in the two different ways and the library has no
  comparison of the derived functors of the two sections functors at this universe profile.
* `h03DWepi` is the surjectivity face of the same Stacks 03DW: a surjection of quasi-coherent
  modules is surjective on the sections over an affine étale chart.  At module universe `u` it
  is `AlgebraicGeometry.Space.epi_sectionsFunctor_map_of_isQuasicoherentOnSite`.

None of the three mentions the object `E` or the system `(K_n)` of the conclusions; each is a
statement about quasi-coherent modules and affine charts alone.

*Universes.*  The small étale site of an algebraic space has objects in `Type (u + 1)` and
morphisms in `Type u`, so its ringed site is an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`;
the module universe `m` stays free, as in
`AlgebraicGeometry.Space.QuasicoherentDerivedCategory`.  The two sheafification hypotheses and
Grothendieck abelianness of the modules are instance arguments for the same reason as there: the
library supplies them at module universe `u`, and the statements are given at a free one.

*Membership in `D_QCoh`.*  Quasi-coherence of the cohomology sheaves is carried as a hypothesis
on each cohomology sheaf rather than by placing the objects in the full subcategory
`AlgebraicGeometry.Space.QuasicoherentDerivedCategory`, so that the statements apply to an
arbitrary object and an arbitrary inverse system of the ambient derived category; for an object
of the subcategory the hypothesis is its defining property.  A derived limit is presented by its
structural morphism to the product together with the distinguished triangle characterising it,
and the canonical map out of `E` is pinned down by requiring its composites with the product
projections to be the truncation maps.

## References

* [Stacks Project, Tag 08F6](https://stacks.math.columbia.edu/tag/08F6)
* [Stacks Project, Tag 0D3E](https://stacks.math.columbia.edu/tag/0D3E)
* [Stacks Project, Tag 0D6P](https://stacks.math.columbia.edu/tag/0D6P)
* [Stacks Project, Tag 0BKY](https://stacks.math.columbia.edu/tag/0BKY)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

universe u m g

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    [HasSheafify (smallEtaleRingedSite B S hS F hF).J AddCommGrpCat.{m}]
    [(smallEtaleRingedSite B S hS F hF).J.WEqualsLocallyBijective AddCommGrpCat.{m}]

/-! ### Convergence of the truncation tower -/

/-- **Stacks Project, Tag 08F6, at a free module universe.** Let `S` be a scheme, let `X` be an
algebraic space over `S` and let `E` be an object of `D_QCoh(𝒪_X)`. Then the canonical map from `E`
to a derived limit `L` of the tower `n ↦ τ_{≥ -n} E` of canonical truncations from below is an
isomorphism.

The derived limit is presented by its structural morphism `p` to the product of the tower and
the distinguished triangle `hL` characterising it; the map `c` out of `E` is the canonical one
because its composites with the product projections are required to be the truncation maps.

This is Spaltenstein's local criterion in the form
`DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic`, Tag 0D6P with
`d = 0`, applied on the small étale site of `X`: the affine étale charts cover it, which is the
argument `hcover`, and a quasi-coherent module has no higher cohomology on an affine chart,
which is the argument `h03DW`.  The registered form, with both supplied at the module universe of
the structure rings, is
`AlgebraicGeometry.Space.isIso_of_isDerivedLimit_truncGETower_ringUniverse`, in
`StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentDerivedLimitsCohomology.lean`. -/
theorem isIso_of_isDerivedLimit_truncGETower_of_hasEnoughObjects
    [EnoughInjectives (Modules.{u, m} B S hS F hF)]
    (E : DerivedCategory (Modules.{u, m} B S hS F hF))
    (hE : ∀ q : ℤ, ((DerivedCategory.homologyFunctor
      (Modules.{u, m} B S hS F hF) q).obj E).IsQuasicoherentOnSite)
    (hcover : (smallEtaleRingedSite B S hS F hF).J.HasEnoughObjects
      (IsAffineChart B S hS F))
    (h03DW : ∀ U : SmallEtale B S hS F, IsAffineChart B S hS F U →
      ∀ M : Modules.{u, m} B S hS F hF, M.IsQuasicoherentOnSite → ∀ p : ℕ, 0 < p →
        IsZero (((SheafOfModules.evaluation.{m}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O)
          (op U)).rightDerived p).obj M))
    [HasProduct fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩]
    (L : DerivedCategory (Modules.{u, m} B S hS F hF))
    (c : E ⟶ L)
    (p : L ⟶ ∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩)
    (δ : (∏ᶜ fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) ⟶ L⟦(1 : ℤ)⟧)
    (hL : Triangle.mk p (Pi.lift fun n : ℕ ↦
      Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
        (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) n -
        Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
          (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) (n + 1) ≫
          (DCAG.DerivedLimit.truncGETower
            (Modules.{u, m} B S hS F hF) E).map (homOfLE (Nat.le_succ n)).op) δ ∈
        distTriang (DerivedCategory (Modules.{u, m} B S hS F hF)))
    (hc : ∀ n : ℕ, c ≫ p ≫ Pi.π (fun n : ℕ ↦ (DCAG.DerivedLimit.truncGETower
      (Modules.{u, m} B S hS F hF) E).obj ⟨n⟩) n =
        (DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app E) :
    IsIso c :=
  DCAG.Cohomology.AcyclicCover.isIso_to_isDerivedLimit_truncGETower_of_acyclic
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O) E
    (IsAffineChart B S hS F) hcover
    (fun V hV r hr i => h03DW V hV _ (hE i) r hr)
    L c p δ hL hc

end AlgebraicGeometry.Space

end
