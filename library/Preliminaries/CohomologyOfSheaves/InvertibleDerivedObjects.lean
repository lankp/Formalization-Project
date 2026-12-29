/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InvertibleDerivedObjects.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandNoSliceSheafify
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleSummandSheafify
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactorOrthogonal
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.CohomologyOfSheaves.DerivedQCoh.StructureSheafAsADerivedUnit
public import Preliminaries.CohomologyOfSheaves.PseudoCoherentIso
public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedMonoidalStructure
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorFlatVanishing
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.ModuleInDegreeZero
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertible objects of the derived category of a ringed space

Let `(X, 𝒪_X)` be a ringed space. An object of `D(𝒪_X)` is invertible for the derived tensor
product exactly when the structure sheaf admits a locally finite direct product decomposition
`𝒪_X = ∏_{n ∈ ℤ} 𝒪_n` on whose factors the cohomology sheaves become invertible modules
`ℋ^n`, with the object itself the sum `⨁ ℋ^n[-n]`; such an object is perfect.

## Main definitions

* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition`: a locally finite direct product
  decomposition `𝒪_X = ∏_{n ∈ ℤ} 𝒪_n` of the structure sheaf, the convention under which
  only finitely many factors are nonzero near any point.
* `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.proj` and
  `DCAG.Cohomology.InvertibleDerived.ProductDecomposition.toOXMod`: the projection
  `𝒪_X ⟶ 𝒪_n` of ring sheaves and the restriction of scalars along it, which views an
  `𝒪_n`-module as an `𝒪_X`-module.
* `DCAG.Cohomology.InvertibleDerived.HasInvertibleModuleDecomposition`: clause (2) of
  Stacks 0FPG, that such a decomposition exists together with invertible `𝒪_n`-modules `ℋ^n`
  and an identification `M = ⨁ ℋ^n[-n]` in `D(𝒪_X)`.
* `DCAG.Cohomology.InvertibleDerived.IsInvertibleObject`: clause (1) of Stacks 0FPG, that `M`
  is invertible for the derived tensor product of Stacks 0FPB, in the sense of Stacks 0FFN.
* `DCAG.Cohomology.InvertibleDerived.HasLocalInvertibleDegree`: clause (3) of Stacks 0FPG,
  that `M` is locally an invertible module placed in a single degree.

## Main results

* `DCAG.Cohomology.InvertibleDerived.isPerfect_of_hasInvertibleModuleDecomposition`: the
  perfectness conclusion of Stacks 0FPG, from clause (2).
* `DCAG.Cohomology.InvertibleDerived.exists_exactPairing_of_isInvertibleObject`: the first step
  of the source's proof of `(1) ⟹ (2)`, that an invertible object of `D(𝒪_X)` has a left dual
  there. A step of the proof, not a clause, so it carries no tag.

## Implementation notes

The three clauses are stated here and each carries `@[stacks 0FPG]`. The assertions of the tag
are proved in the files importing this one: `(2) ⟹ (1)` is
`isInvertibleObject_of_hasInvertibleModuleDecomposition_unconditional`
(`InvertibleDerivedFlatRestrictScalars.lean`), and under local stalks `(2) ⟺ (3)` is
`hasInvertibleModuleDecomposition_iff_hasLocalInvertibleDegree`
(`InvertibleDerivedClauseThreeToTwo.lean`).

The hypothesis of the perfectness assertion is inhabited over every ringed space —
`exists_hasInvertibleModuleDecomposition` below.

## References

* [Stacks Project, Tag 0FPG](https://stacks.math.columbia.edu/tag/0FPG)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.SheafOfModules.DerivedMonoidal StrictlyPerfect
open AlgebraicGeometry.RingedSpace.PseudoCoherence

universe u d

namespace DCAG.Cohomology.InvertibleDerived

variable (X : RingedSpace.{u, u})

/-- A **locally finite direct product decomposition** `𝒪_X = ∏_{n ∈ ℤ} 𝒪_n` of the structure
sheaf of a ringed space: a family of sheaves of commutative rings indexed by the integers, an
isomorphism of `𝒪_X` with their product, and the local finiteness condition that every point
has a neighbourhood on which all but finitely many of the factors are the zero ring. -/
public structure ProductDecomposition where
  /-- The factors `𝒪_n` of the decomposition. -/
  factor : ℤ → Sheaf (Opens.grothendieckTopology X.carrier) CommRingCat.{u}
  /-- The identification of the structure sheaf with the product of the factors. -/
  iso : X.sheaf ≅ ∏ᶜ factor
  /-- Local finiteness: near every point all but finitely many factors vanish. -/
  locallyFinite : ∀ x : X.carrier, ∃ U : Opens X.carrier, x ∈ U ∧
    {n : ℤ | ¬ Subsingleton ((factor n).obj.obj (op U))}.Finite

namespace ProductDecomposition

variable {X}

/-- The projection `𝒪_X ⟶ 𝒪_n` onto the `n`-th factor, as a morphism of the sheaves of
(not necessarily commutative) rings over which modules are taken. -/
public def proj (D : ProductDecomposition X) (n : ℤ) :
    DCAG.SheafOfModules.Tensor.ringSheaf X.sheaf ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n) :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (D.iso.hom ≫ Pi.π D.factor n)

/-- An `𝒪_n`-module viewed as an `𝒪_X`-module, by restriction of scalars along the projection
onto the `n`-th factor. -/
public abbrev toOXMod (D : ProductDecomposition X) (n : ℤ) :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)) ⥤ Mod X.sheaf :=
  SheafOfModules.restrictScalars (D.proj n)

/-- The projection `𝒪_X ⟶ 𝒪_n` of the sheaves of rings of the slice sites over an open set
`W`, obtained from `ProductDecomposition.proj` by restricting to the slice site. -/
public def projOver (D : ProductDecomposition X) (n : ℤ) (W : Opens X.carrier) :
    (StrictlyPerfect.structureSheafOfRings X).over W ⟶
      (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).over W :=
  ((Opens.grothendieckTopology X.carrier).overPullback RingCat.{u} W).map
    (show StrictlyPerfect.structureSheafOfRings X ⟶
      DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n) from D.proj n)

end ProductDecomposition

variable [inst : HasDerivedCategory.{d} (Mod X.sheaf)]

/-- **Clause (2) of Stacks 0FPG.** There is a locally finite direct product decomposition
`𝒪_X = ∏_{n ∈ ℤ} 𝒪_n` of the structure sheaf and for each `n` an invertible `𝒪_n`-module
`ℋ^n` such that `M = ⨁_{n ∈ ℤ} ℋ^n[-n]` in `D(𝒪_X)`, the `n`-th summand being `ℋ^n` viewed
as an `𝒪_X`-module and placed in degree `n`. -/
@[stacks 0FPG "clause (2) as a condition on M: that there is a locally finite direct product \
decomposition 𝒪_X = ∏_{n ∈ ℤ} 𝒪_n and for each n an invertible 𝒪_n-module ℋ^n, in the sense of \
DCAG 01CS, with M = ⨁ ℋ^n[-n] in D(𝒪_X). This is the clause, not an implication between \
clauses; the decomposition itself is `ProductDecomposition`"]
public def HasInvertibleModuleDecomposition (M : DerivedModules X.sheaf) : Prop :=
  letI : HasCoproducts.{u} (DerivedModules X.sheaf) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _
  ∃ (D : ProductDecomposition X)
      (H : ∀ n : ℤ, SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n))),
    (∀ n : ℤ, DCAG.SheafOfModules.Tensor.IsInvertibleModule (D.factor n) (H n)) ∧
      Nonempty (M ≅ ∐ fun n : ℤ =>
        (DerivedCategory.singleFunctor (Mod X.sheaf) n).obj ((D.toOXMod n).obj (H n)))

/-! ### Perfectness from a locally finite decomposition -/

variable {X}

omit inst in
/-- A point lying in every member of a finite family of opens lies in their intersection. -/
public theorem mem_finsetInf {ι : Type*} {s : Finset ι} {f : ι → Opens X.carrier}
    {x : X.carrier} (h : ∀ i ∈ s, x ∈ f i) : x ∈ s.inf f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.inf_insert]
      exact ⟨h a (Finset.mem_insert_self a s),
        ih fun i hi => h i (Finset.mem_insert_of_mem hi)⟩

omit inst in
/-- A factor of the decomposition which is the zero ring on an open contributes nothing there:
a module over it restricts to the zero module on every smaller open. -/
public theorem isZero_restrict_toOXMod (D : ProductDecomposition X) (n : ℤ)
    (L : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)))
    {U : Opens X.carrier} (hU : Subsingleton ((D.factor n).obj.obj (op U)))
    {W : Opens X.carrier} (hWU : W ≤ U) :
    IsZero ((restrictModules X W).obj ((D.toOXMod n).obj L)) := by
  have h1 : Subsingleton
      ((DCAG.SheafOfModules.Tensor.ringSheaf (D.factor n)).obj.obj (op U)) := hU
  exact DCAG.SheafOfModules.isZero_restrictModules_restrictScalars W (D.proj n) L
    (DCAG.SheafOfModules.subsingleton_of_subsingleton_of_le (homOfLE hWU) h1)

/-! ### Clause (1): invertibility for the derived tensor product

The monoidal structure is the derived tensor product of Stacks 0FPB and invertibility is the
notion of Stacks 0FFN. It is a `def` carrying `@[instance_reducible]` rather than an instance,
so it is introduced with `letI`.
-/

/-- **Clause (1) of Stacks 0FPG.** `M` is an invertible object of `D(𝒪_X)`: there is an object
`N` of `D(𝒪_X)` with `M ⊗^L N ≅ 𝒪_X` and `N ⊗^L M ≅ 𝒪_X`, the tensor product being the derived
tensor product and `𝒪_X` the structure sheaf in degree zero. -/
@[stacks 0FPG "clause (1) as a condition on M: that M is invertible in D(𝒪_X) in the sense of \
DCAG 0FFN, for the derived tensor product of DCAG 0FPB. This is the clause, not an \
implication between clauses"]
public def IsInvertibleObject (M : DerivedModules X.sheaf) : Prop :=
  letI := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
  MonoidalCategory.IsInvertible M

/-- **Clause (1) of Stacks 0FPG supplies the hypothesis of Stacks 0FPD.** An object of `D(𝒪_X)`
which is invertible for the derived tensor product admits a left dual there, in the sense of
Stacks 0FFP: its tensor inverse is one, with a coevaluation and an evaluation satisfying the two
triangle identities.

This is the first step of the source's proof of `(1) ⟹ (2)` — "then `N` is a left dual for `M`
in the monoidal category `D(𝒪_X)` and we conclude that `M` is perfect by Lemma 0FPD" — and a
step of a proof rather than a clause of the tag, so it carries no `@[stacks]` attribute. It is
`CategoryTheory.MonoidalCategory.IsInvertible.exists_exactPairing` read at the derived tensor
product. -/
public theorem exists_exactPairing_of_isInvertibleObject (M : DerivedModules X.sheaf)
    (hM : IsInvertibleObject M) :
    letI := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
    ∃ N : DerivedModules X.sheaf, Nonempty (CategoryTheory.ExactPairing M N) :=
  let := DCAG.Cohomology.MonoidalDerived.derivedCategoryMonoidalCategory.{u, d} X
  MonoidalCategory.IsInvertible.exists_exactPairing hM

/-! ### Clause (3): one invertible module in one degree, locally

Clause (3) of the source is stated under the hypothesis that every stalk `𝒪_{X, x}` is a local
ring, but the statement itself does not mention that hypothesis, and it is recorded here
without it; it is a condition on `M` alone, free of any `ProductDecomposition`.

The shape follows `DCAG.Cohomology.PerfectComplexes.IsPerfectComplex`: a cover of `X`, and
over each member a quasi-isomorphism from the local model to the restricted complex. Stating
it this way, rather than with an isomorphism in `D(𝒪_X|_{U_i})`, avoids needing a derived
category for each restricted space.
-/

/-- Invertibility of an `𝒪_Y`-module in the sense of Stacks 01CS, for a ringed space `Y`:
tensoring by it is an equivalence of the category of `𝒪_Y`-modules. This is
`DCAG.SheafOfModules.IsInvertible` read at the structure sheaf of `Y`, in the spelling of
`StrictlyPerfect.OXMod`. -/
public abbrev IsInvertibleModule (Y : RingedSpace.{u, u}) (L : StrictlyPerfect.OXMod.{u, u} Y) :
    Prop :=
  DCAG.SheafOfModules.IsInvertible Y.presheaf
    (StrictlyPerfect.structureSheafOfRings Y).property L

omit inst in
/-- **Clause (3) of Stacks 0FPG, at the level of complexes.** There is an open covering
`X = ⋃ U_i` and for each `i` an integer `n_i` and an invertible `𝒪_{U_i}`-module `L_i` such that
`L_i` placed in degree `n_i` is quasi-isomorphic to the restriction of the complex to `U_i`. -/
public def IsLocallyInvertibleModuleComplex (E : CochainComplex (Mod X.sheaf) ℤ) : Prop :=
  ∃ (I : Type u) (U : I → Opens X.carrier), iSup U = ⊤ ∧
    ∀ i : I, ∃ (n : ℤ) (L : StrictlyPerfect.OXMod.{u, u} (X.restrict (U i).isOpenEmbedding)),
      IsInvertibleModule _ L ∧
      ∃ f : (CochainComplex.singleFunctor _ n).obj L ⟶
          ((restrictModules X (U i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E,
        QuasiIso f

/-- **Clause (3) of Stacks 0FPG.** `M` is represented by a complex which, on each member of
some open covering of `X`, is quasi-isomorphic to an invertible module placed in a single
degree — the degree being allowed to vary with the member of the covering. -/
@[stacks 0FPG "clause (3) as a condition on M: that there is an open covering X = ⋃ U_i and for \
each i an integer n_i with M|_{U_i} represented by an invertible 𝒪_{U_i}-module placed in degree \
n_i. The source's condition that every stalk 𝒪_{X,x} is a local ring belongs to the equivalence \
of (3) with the other clauses, which is \
hasInvertibleModuleDecomposition_iff_hasLocalInvertibleDegree"]
public def HasLocalInvertibleDegree (M : DerivedModules X.sheaf) : Prop :=
  ∃ E : CochainComplex (Mod X.sheaf) ℤ,
    IsLocallyInvertibleModuleComplex E ∧ Nonempty (DerivedCategory.Q.obj E ≅ M)

/-! ### The one-factor decomposition, and the non-vacuity of clause (2)

`HasInvertibleModuleDecomposition` is an existential over a `ProductDecomposition`, and
`isPerfect_of_hasInvertibleModuleDecomposition` consumes it as a hypothesis. So the content of
that theorem depends on the datum having an inhabitant, and the declarations below exhibit one
over every ringed space, assuming nothing: the decomposition with `𝒪_0 = 𝒪_X` and every other
factor the zero ring, carrying the unit module in each degree. For it `⨁ ℋ^n[-n]` is `𝒪_X` placed
in degree zero, so the conclusion reads as the perfectness of the structure sheaf; the witness is
not degenerate.

These are not clauses of the tag and carry no tag.
-/

end DCAG.Cohomology.InvertibleDerived

end
