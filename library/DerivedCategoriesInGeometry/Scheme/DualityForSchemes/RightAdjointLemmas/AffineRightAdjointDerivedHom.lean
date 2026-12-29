/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineRightAdjointDerivedHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TildeFactorization
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.RingTheory.Noetherian.Orzech
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality.BaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointLemmas.AffineRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel

/-!
# The right adjoint of affine derived pushforward is derived Hom, and is not coherent

Let `φ : R ⟶ S` be a homomorphism of commutative rings, `Y = Spec R`, `X = Spec S` and
`f : X ⟶ Y` the induced morphism. [Stacks, Tag 0A9F] says two things: that `Rf_*` corresponds to
restriction of scalars `D(S) ⥤ D(R)` under derived sheafification, and that *hence* the right
adjoint of `Rf_*` corresponds to `RHom_R(S, -)`. [Stacks, Tag 0A9G] then exhibits the affine line
over a field as a separated finite-type morphism of Noetherian schemes whose right adjoint does not
preserve coherent cohomology, by computing `RHom_k(k[X], k)`.

`Scheme/DualityForSchemes/RightAdjointLemmas/AffineRightAdjoint.lean` proves the
"hence" with the right adjoint of derived restriction of scalars left as an abstract hypothesis,
because `Dualizing.derivedHom` — the functor 0A9F names — is stated at
`CategoryTheory.HasDerivedCategory.standard` while derived sheafification is stated at the locally
small models. This file removes that hypothesis. The comparison of models that the removal needs
turns out to be already available: `Dualizing.AnyModel.derivedHom` is `RHom_R(S, -)` between
*arbitrary* chosen models of `D(R)` and `D(S)`, with `Dualizing.AnyModel.derivedHom_eq_standard`
identifying it with `Dualizing.derivedHom` at the standard model. So no new comparison lemma is
required: the right thing is to state the transport at the locally small model with
`Dualizing.AnyModel.derivedHom`, which is what
`AlgebraicGeometry.derivedTilde_comp_rightAdjointIsoDerivedHom` does.

The same move is then made for 0A9G. Its obstruction is proved in `AffineLineExample.lean` at the
standard model only; the two statements there are combined below into the model-free algebraic fact
that `Hom_k(k[X], k)` is not a finite `k[X]`-module, and that fact is transported back to an
*arbitrary* model of the derived categories, so that it sits at the model the transport above uses.

## Main results

* `AlgebraicGeometry.derivedTilde_comp_rightAdjointIsoDerivedHom` — the conclusion of
  [Stacks, Tag 0A9F] with the comparison functor of [Stacks, Tag 06VT] and the square of
  [Stacks, Tag 0DJK] as hypotheses.
* `AlgebraicGeometry.derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom`
  — **the second assertion of [Stacks, Tag 0A9F]**, with both of those hypotheses discharged: a
  right adjoint of `Rf_* : D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` corresponds to
  `RHom_R(S, -)`.
* `AlgebraicGeometry.affineTwistedInverseImage` and
  `AlgebraicGeometry.derivedQuasicoherentPushforward_adj_affineTwistedInverseImage` — the right
  adjoint of `Rf_*` for a morphism of affine schemes, and the proof that it *is* one. This is the
  affine case of [Stacks, Tag 0A9E], obtained without Brown representability.

## Implementation notes

**Where the two halves of `@[stacks 0A9F]` sit.** Tag 0A9F asserts that `Rf_*` corresponds to
restriction of scalars — which is also [Stacks, Tag 0DJK], proved as
`AlgebraicGeometry.derivedTildeCompDerivedQuasicoherentPushforwardIso` in
`Scheme/DerivedCategoriesOfSchemes/AffineDerivedPushforward.lean`, where the
attribute for that half is attached — and that *hence* the right adjoint corresponds to
`RHom_R(S, -)`, which is
`AlgebraicGeometry.derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom`
below. The two inputs this needs are both discharged: that
the comparison functor of [Stacks, Tag 06VT] is an equivalence is
`DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence`, and [Stacks, Tag 0DJK] is the
declaration just named.

**The existence of the right adjoint is proved, not assumed.** The source cites
[Stacks, Tag 0A9E] for it, whose proof runs through Brown representability and needs compact
generation of `D_QCoh` ([Stacks, Tag 09IS]); that route is available here only in its affine case
with three hypotheses, as
`DCAG.Duality.isLeftAdjoint_quasiCoherentDerivedPushforward_of_affine`. Between affine schemes
the adjoint does not need that route at all: derived sheafification is an equivalence on either
side and carries derived restriction of scalars to `Rf_*`, so `Rf_*` is conjugate to a functor
which already has a right adjoint, and the conjugate of that right adjoint is one for `Rf_*`.
That is `AlgebraicGeometry.derivedQuasicoherentPushforward_adj_affineTwistedInverseImage`, and the
adjoint it produces is `AlgebraicGeometry.affineTwistedInverseImage`.

`AlgebraicGeometry.derivedTilde_comp_rightAdjointIsoDerivedHom` and
`AlgebraicGeometry.derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom`
keep the adjunction as the hypothesis `adjP`, because they are about an *arbitrary* right adjoint
`a` and so say more than the statement about the particular one; a right adjoint being unique up
to canonical isomorphism, the two readings agree.
`AlgebraicGeometry.exists_adj_derivedQuasicoherentPushforward_isoDerivedHom` is the combination
with no hypothesis left. The hypothesis in
`AlgebraicGeometry.polynomialRightAdjoint_homologyZero_not_finite` below could be discharged the
same way; it is kept because [Stacks, Tag 0A9G] itself takes the adjoint as given.

**Why 0A9G is stated about a module and not about a sheaf.** The source concludes that
`a(𝒪_Y)` does not have coherent cohomology sheaves. The dictionary between coherence of a
quasi-coherent module on `Spec A` and finiteness of the `A`-module it comes from is not formalized
here, so the conclusion is stated on the module side: an object of `D(k[X])` which derived
sheafification carries to `a(𝒪_Y)` has non-finite degree-zero cohomology. Derived sheafification
being an equivalence, that pins `a(𝒪_Y)` down and says the same thing.

**The exactness instance for coextension of scalars.** `Limits.PreservesFiniteColimits` of
`ModuleCat.coextendScalars` out of a division ring is a `local instance` of
`AffineLineExample.lean` and so is not visible outside it; the copy below is the only way to have
it here. Dropping `local` there and deleting this copy is a free deduplication.
`CategoryTheory.Functor.Additive` of the same functor is *not* re-proved: it is the public
`DCAG.KInjective.ChangeOfRings.coextendScalars_additive`, which
`library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/DerivedHomAnyModel.lean` already
brings in.

## References

* [Stacks Project, Tag 0A9F](https://stacks.math.columbia.edu/tag/0A9F)
* [Stacks Project, Tag 0A9G](https://stacks.math.columbia.edu/tag/0A9G)
* [Stacks Project, Tag 0A70](https://stacks.math.columbia.edu/tag/0A70)
* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 0DJK](https://stacks.math.columbia.edu/tag/0DJK)
* [Stacks Project, Tag 08D9](https://stacks.math.columbia.edu/tag/08D9)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace Dualizing.AnyModel

/-- **Coextension of scalars out of a division ring is exact.** It is a right adjoint, so it
preserves finite limits; it preserves epimorphisms because its left adjoint, restriction of
scalars, preserves projective objects — every module over a division ring is free, hence
projective.

This duplicates a `local instance` of
`StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/AffineLineExample.lean`; see the
implementation notes of this file. -/
instance preservesFiniteColimits_coextendScalars {A B : Type u} [DivisionRing A] [Ring B]
    (f : A →+* B) : PreservesFiniteColimits (ModuleCat.coextendScalars.{u, u, u} f) := by
  have hproj : (ModuleCat.restrictScalars.{u} f).PreservesProjectiveObjects :=
    { projective_obj := fun {M} _ =>
        ModuleCat.projective_of_categoryTheory_projective
          (P := (ModuleCat.restrictScalars.{u} f).obj M) }
  have : (ModuleCat.coextendScalars.{u, u, u} f).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction_of_preservesProjectiveObjects
      (ModuleCat.restrictCoextendScalarsAdj.{u} f)
  have : (ModuleCat.coextendScalars.{u, u, u} f).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  exact Functor.preservesFiniteColimits_of_preservesHomology _

end Dualizing.AnyModel

namespace AlgebraicGeometry

/-- **The right adjoint of derived pushforward between affine schemes is derived Hom.** Let
`φ : R ⟶ S` be a homomorphism of commutative rings. Suppose the comparison functor
`D(QCoh(𝒪_{Spec R})) ⥤ D_QCoh(𝒪_{Spec R})` of [Stacks, Tag 06VT] is an equivalence on `Spec R` and
on `Spec S` — equivalently, by
`DCAG.DerivedQCoh.derivedTilde_isEquivalence_iff_comparison`, that derived sheafification is an
equivalence, which is the remaining content of [Stacks, Tag 06Z0]. Let `P` be a functor
`D_QCoh(𝒪_{Spec S}) ⥤ D_QCoh(𝒪_{Spec R})` with a right adjoint `a`, and suppose `P` corresponds to
derived restriction of scalars under derived sheafification ([Stacks, Tag 0DJK]). Then `a`
corresponds to `RHom_R(S, -)`.

This is the conclusion of [Stacks, Tag 0A9F]. It strengthens
`AlgebraicGeometry.derivedTilde_comp_rightAdjointIso`, which leaves a right adjoint of derived
restriction of scalars as a hypothesis: here it is `Dualizing.AnyModel.derivedHom`, the functor the
tag names, at the locally small model at which derived sheafification is stated. No attribute is
attached, because the version of this with `hR` and `hS` discharged is the one that carries it,
`AlgebraicGeometry.derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom`
just below. -/
theorem derivedTilde_comp_rightAdjointIsoDerivedHom {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (hR : (derivedQuasicoherentComparison.{u} (Spec R)).IsEquivalence)
    (hS : (derivedQuasicoherentComparison.{u} (Spec S)).IsEquivalence)
    {P : (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory}
    {a : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory}
    (adjP : P ⊣ a)
    (hP : derivedTilde S ⋙ P ≅
      (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory ⋙ derivedTilde R) :
    Nonempty (derivedTilde R ⋙ a ≅
      Dualizing.AnyModel.derivedHom.{u, u, u, u, u} φ.hom ⋙ derivedTilde S) := by
  have := DCAG.DerivedQCoh.derivedTilde_isEquivalence R hR
  have := DCAG.DerivedQCoh.derivedTilde_isEquivalence S hS
  obtain ⟨adjRes⟩ :=
    Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom.{u, u, u, u, u} φ.hom
  exact ⟨derivedTilde_comp_rightAdjointIso φ adjP hP adjRes⟩

/-- **Stacks 0A9F.** Let `φ : R ⟶ S` be a homomorphism of commutative rings, `Y = Spec R`,
`X = Spec S` and `f = Spec φ : X ⟶ Y`. Let `a` be a right adjoint of
`Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. Then `a` corresponds to `RHom_R(S, -)` under derived
sheafification.

This is the second assertion of [Stacks, Tag 0A9F]; the first — that `Rf_*` corresponds to
restriction of scalars — is
`AlgebraicGeometry.derivedTildeCompDerivedQuasicoherentPushforwardIso`, which is also
[Stacks, Tag 0DJK] and is what discharges the hypothesis `hP` of
`AlgebraicGeometry.derivedTilde_comp_rightAdjointIsoDerivedHom` here. The other two hypotheses of
that statement, that the comparison functor of [Stacks, Tag 06VT] is an equivalence on the two
affine schemes, are `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence`.

`a` is arbitrary, so this says more than the corresponding statement about the particular right
adjoint `AlgebraicGeometry.affineTwistedInverseImage` constructed below; its existence is
`AlgebraicGeometry.derivedQuasicoherentPushforward_adj_affineTwistedInverseImage`, and
`AlgebraicGeometry.exists_adj_derivedQuasicoherentPushforward_isoDerivedHom` combines the two into
the tag with no hypothesis. The adjunction `adjP` is therefore **not** hypothetical: it is
constructed, and this statement is kept in the general form only because quantifying over `a`
says more. -/
@[stacks 0A9F "the right adjoint is derived Hom; the general form, which takes the adjunction \
adjP for an arbitrary right adjoint a of Rf_* as data. THAT DATA IS NOT HYPOTHETICAL: it is \
constructed by AlgebraicGeometry.derivedQuasicoherentPushforward_adj_affineTwistedInverseImage \
below, at the functor AlgebraicGeometry.affineTwistedInverseImage, by conjugating the adjunction \
of Tag 0A70 (Dualizing.AnyModel.restrictScalarsDerived_adj_derivedHom) along the derived \
sheafification equivalences of Tag 06Z0; the two combine into \
AlgebraicGeometry.exists_adj_derivedQuasicoherentPushforward_isoDerivedHom below, which assumes \
nothing beyond the ring map. This form is kept because quantifying over an arbitrary right \
adjoint says more, a right adjoint being unique up to canonical isomorphism"]
theorem derivedTilde_comp_rightAdjoint_derivedQuasicoherentPushforwardIsoDerivedHom
    {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {a : (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
        (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).FullSubcategory ⥤
      (DerivedCategoryB.derivedCategoryB (A := (Spec S).Modules)
        (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf)).FullSubcategory}
    (adjP : derivedQuasicoherentPushforward (Spec.map φ) ⊣ a) :
    Nonempty (derivedTilde R ⋙ a ≅
      Dualizing.AnyModel.derivedHom.{u, u, u, u, u} φ.hom ⋙ derivedTilde S) :=
  derivedTilde_comp_rightAdjointIsoDerivedHom φ
    (DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence R)
    (DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence S)
    adjP (derivedTildeCompDerivedQuasicoherentPushforwardIso φ)

end AlgebraicGeometry

end
