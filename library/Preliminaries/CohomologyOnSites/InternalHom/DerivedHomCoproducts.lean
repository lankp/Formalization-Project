/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedHomCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomOfAHomotopyColimit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomProducts
public import Preliminaries.ModulesOnSites.DerivedCountableCoproducts
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
import Mathlib.Topology.Sheaves.Functors
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.CategoryTheory.Sites.Sheaf
import Preliminaries.Tags.StacksAttribute
import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Preliminaries.DividedPowerAlgebra.Ring.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.DividedPowers.DPMorphism
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Limits.Elements
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Mathlib.CategoryTheory.Limits.ConeCategory
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
import SchemeTheory.MoreOnMorphisms.Thickenings
import Preliminaries.DividedPowerAlgebra.Extend.Existence
import Mathlib.Algebra.CharP.Algebra
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.DividedPowers.Basic
import Mathlib.RingTheory.DividedPowers.SubDPIdeal
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RingHom.Flat
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.DividedPowerAlgebra.Criteria
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Preliminaries.SitesAndSheaves.CoverLifting
import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Preliminaries.CommutativeAlgebra.DeRham.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.Data.Finset.Basic
import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
import Preliminaries.CohomologyOnSites.InternalHom.DerivedSectionsOnDerivedObjects
import Preliminaries.CohomologyOnSites.InternalHom.KFlatIntoKInjectiveIsKInjective

/-!
# Derived internal Hom out of a direct sum is the product of the derived internal Homs

Let `(𝒞, 𝒪)` be a ringed site, let `(Kₙ)` be a countable family of objects of `D(𝒪)` and let
`E ∈ D(𝒪)`. This file proves that the canonical map

`R𝑆heafHom_𝒪(⊕ₙ Kₙ, E) ⟶ ∏ₙ R𝑆heafHom_𝒪(Kₙ, E)`

induced by the coprojections is an isomorphism. This is the comparison that the last step of the
proof of [Stacks, Tag 0A0A] uses and that
`AlgebraicGeometry.RingedSite.isDerivedLimit_derivedSheafHom_of_isHomotopyColimit` carries as its
hypothesis `hcomp`; the section "What this file does not contain" of
`Preliminaries.CohomologyOnSites.InternalHom.DerivedHomOfAHomotopyColimit` records
that no declaration of the library asserted it. The *covariant* counterpart —
`R𝑆heafHom_𝒪(K, -)` preserves countable powers — is
`AlgebraicGeometry.RingedSite.preservesLimit_derivedSheafHom`, and the argument below is that
argument run in the other variable.

## Main results

* `AlgebraicGeometry.RingedSite.isIso_homSigmaComparison` — at the level of complexes, the
  internal Hom complex out of a direct sum is the product of the internal Hom complexes out of
  the summands. This is the contravariant companion of
  `AlgebraicGeometry.RingedSite.isIso_homPiComparison`.
* `AlgebraicGeometry.RingedSite.preservesLimit_derivedSheafHom_flip` — for a countable family
  `(Kₙ)` in `D(𝒪)`, the functor `R𝑆heafHom_𝒪(-, E) : D(𝒪)ᵒᵖ ⥤ D(𝒪)` preserves the product of
  the family `(op Kₙ)`, which is the opposite of the direct sum of the `Kₙ`.

## Implementation notes

**The shape of the argument.** It is the one of
`library/Preliminaries/CohomologyOnSites/InternalHom/DerivedHomProducts.lean`, with the
variances exchanged. Write each `Kₙ` as the class of a K-flat complex `Aₙ`
(`AlgebraicGeometry.RingedSite.kFlatModel`) and `E` as the class of a K-injective complex `B`
(`AlgebraicGeometry.RingedSite.kInjectiveModel`). Then:

* the termwise direct sum `∐ A` of the complexes `Aₙ`, with the images under `Q` of the
  canonical injections, is the direct sum of the `Kₙ` in `D(𝒪)` ([Stacks, Tag 0A5L], via
  `derivedCategory_Q_preservesCoproductsOfShape`), sheaves of modules on a small site being
  Grothendieck abelian and therefore having exact countable direct sums;
* `SheafHom(∐ A, B)` is the termwise product of the complexes `SheafHom(Aₙ, B)`, which is
  `AlgebraicGeometry.RingedSite.isIso_homSigmaComparison`;
* `SheafHom(Aₙ, B)` is K-injective by [Stacks, Tag 0A96], `Aₙ` being K-flat and `B`
  K-injective, so the class of `SheafHom(∐ A, B)` is in turn the product of the classes of the
  `SheafHom(Aₙ, B)` ([Stacks, Tag 0BK6], via
  `AlgebraicGeometry.RingedSite.isLimit_fan_Q_pi`);
* and on a K-injective target the derived internal Hom is the class of the internal Hom complex,
  by `AlgebraicGeometry.RingedSite.derivedSheafHomComparison` and its naturality in the source,
  `AlgebraicGeometry.RingedSite.derivedSheafHomComparison_naturality_id_target`.

So the image of a direct-sum cofan is a product fan, which is the assertion. Note that `∐ A` is
*not* required to be K-flat: the model comparison needs K-injectivity of the target only, and
K-flatness of the summands enters solely through Tag 0A96 for the factors `SheafHom(Aₙ, B)`.

**Why the internal Hom complex turns a direct sum in its source into a product.** Dually to the
covariant case, the internal Hom complex is characterised by its sections
(`AlgebraicGeometry.RingedSite.SheafHomComplex.sectionsEquiv`) and
`AlgebraicGeometry.RingedSite.homMap` acts on them by `AlgebraicGeometry.RingedSite.cochainConj`,
that is by composition. So it suffices that, over every object `U` of the site and in every
degree, precomposition with the injections identifies the cochains out of `(∐ A)|_U` with
families of cochains out of the `Aₙ|_U`; and that holds because the value groups of a cochain are
morphism groups out of `((∐ A).X p)|_U`, which is a coproduct — coproducts of complexes are
formed degreewise (`CategoryTheory.Limits.PreservesColimit` of `HomologicalComplex.eval`) and
restriction to a slice site preserves them, being a left adjoint
(`DCAG.SheafOfModules.overFunctor_preservesColimits`). This is the one asymmetry with the
covariant file, which could appeal to the right adjointness of restriction instead; both are
available for a ringed site with no hypothesis on the slices.

**What Mathlib supplies.** The passage between the direct sum in `D(𝒪)` and the product in
`D(𝒪)ᵒᵖ` is `CategoryTheory.Limits.Cofan.IsColimit.op`, and the passage from a limit fan to
invertibility of the induced map into the product is
`CategoryTheory.Limits.Fan.nonempty_isLimit_iff_isIso_piLift`; neither is restated here. What
Mathlib does *not* have is the statement itself in any form that could be instantiated: the
internal hom of a monoidal closed category is known there to preserve colimits in its covariant
variable only (`CategoryTheory.MonoidalClosed`, via `ihom.adjunction`), and `D(𝒪)` carries no
monoidal closed structure in this development anyway.

**Countability.** The covariant statement is proved for powers indexed by `ℕ` because its input,
[Stacks, Tag 0BK6], is about countable products of K-injective complexes. Here countability is
needed for a second, independent reason: that `Q` carries the termwise direct sum to the direct
sum in `D(𝒪)` is [Stacks, Tag 0A5L], which the library has for countable families only
(`derivedCategory_Q_preservesCoproductsOfShape`). The complex-level statement
`isIso_homSigmaComparison` is free of both restrictions and is proved for an arbitrary index type
in `Type`.

**Tagging.** Nothing here carries a Stacks tag. The statement is a step inside the proof of
[Stacks, Tag 0A0A] — the Stacks text asserts it in the course of that proof and gives it no tag
of its own — and 0A0A is already carried, with this input assumed, by
`AlgebraicGeometry.RingedSite.isDerivedLimit_tensorDerivedDual_of_isHomotopyColimit`; the
complex-level half is not any of the assertions of Tags 0A8X, 0A90 or 0A96. So no tag matches
and none is attached.

## References

* [Stacks Project, Tag 0A0A](https://stacks.math.columbia.edu/tag/0A0A)
* [Stacks Project, Tag 0A5L](https://stacks.math.columbia.edu/tag/0A5L)
* [Stacks Project, Tag 0A96](https://stacks.math.columbia.edu/tag/0A96)
* [Stacks Project, Tag 0BK6](https://stacks.math.columbia.edu/tag/0BK6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open CochainComplex.HomComplex

universe u

namespace AlgebraicGeometry.RingedSite

/-! ### Generalities on coproduct cofans -/

/-- A functor which preserves a coproduct carries a coproduct cofan to a coproduct cofan. This is
the colimit dual of `AlgebraicGeometry.RingedSite.isLimit_fan_map`. -/
def isColimit_cofan_map {C D : Type*} [Category C] [Category D] {J : Type} {Y : J → C}
    (F : C ⥤ D) {t : Cofan Y} (ht : IsColimit t) [PreservesColimit (Discrete.functor Y) F] :
    IsColimit (Cofan.mk (F.obj t.pt) (fun j => F.map (t.inj j))) :=
  Cofan.isColimitMapCoconeEquiv F Y t (isColimitOfPreserves F ht)

/-! ### Generalities on finite biproducts -/

variable (X : RingedSite.{u, u, u})

attribute [local instance] hasMapBifunctor_sheafTensor

/-- A coproduct of complexes is a coproduct in every degree. -/
def isColimit_cofan_eval {J : Type}
    (A : J → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [HasCoproduct A] (p : ℤ) :
    IsColimit (Cofan.mk ((∐ A).X p) (fun j => (Sigma.ι A j).f p)) :=
  isColimit_cofan_map (HomologicalComplex.eval _ _ p) (coproductIsCoproduct A)

/-- Restriction of sheaves of modules to a slice site preserves coproducts: it is a left adjoint,
pushforward along `CategoryTheory.Over.forget` being its right adjoint. -/
instance preservesColimit_overFunctor (U : X.C) {J : Type}
    (Y : J → SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :
    PreservesColimit (Discrete.functor Y)
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) := by
  have h : PreservesColimitsOfSize.{u, u}
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
    DCAG.SheafOfModules.overFunctor_preservesColimits.{u, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  have : PreservesColimitsOfSize.{0, 0}
      (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U) :=
    preservesColimitsOfSize_shrink _
  infer_instance

/-- A coproduct of complexes is a coproduct in every degree after restriction to a slice site. -/
def isColimit_cofan_eval_over {J : Type}
    (A : J → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [HasCoproduct A] (U : X.C) (p : ℤ) :
    IsColimit (Cofan.mk (((∐ A).X p).over U) (fun j => ((Sigma.ι A j).f p).over U)) :=
  isColimit_cofan_map
    (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U)
    (isColimit_cofan_eval X A p)

/-! ### The internal Hom complex turns a direct sum in its source into a product -/

section Sigma

variable {J : Type}
  (A : J → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
  [HasCoproduct A]
  (B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)

/-- **Precomposition with the injections identifies the cochains out of a direct sum with
families of cochains.** The value groups of a cochain are morphism groups out of a degree of the
direct sum complex restricted to the slice site, and that is a coproduct. -/
theorem bijective_cochainConj_sigma (U : X.C) (n : ℤ) :
    Function.Bijective (fun (c : Cochain (restrictComplex X (∐ A) U) (restrictComplex X B U) n)
      (j : J) => cochainConj X U (Sigma.ι A j) (𝟙 B) c) := by
  have key (c : Cochain (restrictComplex X (∐ A) U) (restrictComplex X B U) n) (j : J)
      (p q : ℤ) (hpq : p + n = q) :
      (cochainConj X U (Sigma.ι A j) (𝟙 B) c).v p q hpq =
        ((Sigma.ι A j).f p).over U ≫ c.v p q hpq := by
    rw [cochainConj_v, HomologicalComplex.id_f]
    have hid : SheafOfModules.Hom.over (𝟙 (B.X q)) U = 𝟙 ((B.X q).over U) := rfl
    rw [hid]
    exact congrArg (fun z => ((Sigma.ι A j).f p).over U ≫ z) (Category.comp_id (c.v p q hpq))
  refine ⟨fun c c' h => ?_, fun w => ?_⟩
  · refine Cochain.ext _ _ fun p q hpq => ?_
    refine Cofan.IsColimit.hom_ext (isColimit_cofan_eval_over X A U p) _ _ fun j => ?_
    have h1 : (cochainConj X U (Sigma.ι A j) (𝟙 B) c).v p q hpq =
        (cochainConj X U (Sigma.ι A j) (𝟙 B) c').v p q hpq :=
      congrArg (fun z : Cochain (restrictComplex X (A j) U) (restrictComplex X B U) n =>
        z.v p q hpq) (congrFun h j)
    rwa [key c j p q hpq, key c' j p q hpq] at h1
  · refine ⟨Cochain.mk fun p q hpq =>
      Cofan.IsColimit.desc (isColimit_cofan_eval_over X A U p) fun j => (w j).v p q hpq, ?_⟩
    funext j
    refine Cochain.ext _ _ fun p q hpq => ?_
    rw [key _ j p q hpq, Cochain.mk_v]
    exact Cofan.IsColimit.fac (isColimit_cofan_eval_over X A U p) _ j

variable [HasProduct fun j => (sheafHomComplex X (A j) B).obj]

/-- The comparison morphism from the internal Hom complex out of a direct sum to the product of
the internal Hom complexes out of the summands, induced by the injections. -/
def homSigmaComparison :
    (sheafHomComplex X (∐ A) B).obj ⟶ ∏ᶜ fun j => (sheafHomComplex X (A j) B).obj :=
  Pi.lift fun j => homMap X (Sigma.ι A j) (𝟙 B)

/-- The defining property of `AlgebraicGeometry.RingedSite.homSigmaComparison`. -/
theorem homSigmaComparison_π (j : J) :
    homSigmaComparison X A B ≫ Pi.π (fun j => (sheafHomComplex X (A j) B).obj) j =
      homMap X (Sigma.ι A j) (𝟙 B) := Pi.lift_comp_π _ _

omit [HasProduct fun j => (sheafHomComplex X (A j) B).obj] in
/-- **The induced maps of internal Hom complexes identify the sections of the internal Hom
complex out of a direct sum with families of sections.** This is
`AlgebraicGeometry.RingedSite.bijective_cochainConj_sigma` read through
`AlgebraicGeometry.RingedSite.SheafHomComplex.sectionsEquiv`. -/
theorem bijective_homMap_sections_sigma (U : X.C) (n : ℤ) :
    Function.Bijective (fun (s : ((sheafHomComplex X (∐ A) B).obj.X n).val.obj (op U))
      (j : J) => ((homMap X (Sigma.ι A j) (𝟙 B)).f n).val.app (op U) s) := by
  have hfac : (fun (s : ((sheafHomComplex X (∐ A) B).obj.X n).val.obj (op U)) (j : J) =>
      ((homMap X (Sigma.ι A j) (𝟙 B)).f n).val.app (op U) s) =
      (Equiv.piCongrRight fun j =>
          ((sheafHomComplex X (A j) B).sectionsEquiv U n).symm.toEquiv) ∘
        ((fun c (j : J) => cochainConj X U (Sigma.ι A j) (𝟙 B) c) ∘
          (sheafHomComplex X (∐ A) B).sectionsEquiv U n) :=
    rfl
  rw [hfac]
  exact (Equiv.piCongrRight _).bijective.comp
    ((bijective_cochainConj_sigma X A B U n).comp
      ((sheafHomComplex X (∐ A) B).sectionsEquiv U n).bijective)

/-- The comparison morphism is an isomorphism in every degree. -/
theorem isIso_f_homSigmaComparison (n : ℤ) : IsIso ((homSigmaComparison X A B).f n) := by
  have hsec : ∀ V : X.Cᵒᵖ, IsIso (((homSigmaComparison X A B).f n).val.app V) := by
    rintro ⟨U⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    refine bijective_of_comp_bijective
      (f := fun s => ((homSigmaComparison X A B).f n).val.app (op U) s)
      (g := fun (x : ((∏ᶜ fun j => (sheafHomComplex X (A j) B).obj).X n).val.obj (op U))
        (j : J) => ((Pi.π (fun j => (sheafHomComplex X (A j) B).obj) j).f n).val.app (op U) x)
      (bijective_fan_proj (isLimit_fan_sections X _
        (isLimit_fan_eval X (fun j => (sheafHomComplex X (A j) B).obj) n) U)) ?_
    convert bijective_homMap_sections_sigma X A B U n using 1
    funext s j
    simp only [Function.comp_apply]
    rw [← sections_comp_apply X ((homSigmaComparison X A B).f n)
      ((Pi.π (fun j => (sheafHomComplex X (A j) B).obj) j).f n) (op U) s,
      ← HomologicalComplex.comp_f, homSigmaComparison_π]
  exact DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_val_app _ hsec

/-- **The internal Hom complex out of a direct sum is the product of the internal Hom complexes
out of the summands.** The comparison morphism induced by the injections is an isomorphism of
complexes. This is the contravariant companion of
`AlgebraicGeometry.RingedSite.isIso_homPiComparison`. -/
theorem isIso_homSigmaComparison : IsIso (homSigmaComparison X A B) := by
  have : ∀ n, IsIso ((homSigmaComparison X A B).f n) := isIso_f_homSigmaComparison X A B
  exact HomologicalComplex.Hom.isIso_of_components _

end Sigma

/-! ### Derived internal Hom out of a countable direct sum -/

section Derived

attribute [local instance] HasDerivedCategory.standard

/-! #### Derived internal Hom out of a finite product -/

/-- Sheaves of modules on a small site have exact countable direct sums, being Grothendieck
abelian. This is the hypothesis of [Stacks, Tag 0A5L]. -/
theorem hasExactCountableDirectSums_sheafOfModules :
    HasExactCountableDirectSums (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  hasExactCountableDirectSums_of_isGrothendieckAbelian.{u} _

/-- **`Q` carries the termwise direct sum of a countable family of complexes of `𝒪`-modules to
the direct sum in `D(𝒪)`.** This is [Stacks, Tag 0A5L]. -/
instance preservesColimitsOfShape_discrete_Q (J : Type) [Countable J] :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :=
  derivedCategory_Q_preservesCoproductsOfShape _
    (hasExactCountableDirectSums_sheafOfModules X) J

/-- **Derived internal Hom into the class of a K-injective complex turns the direct sum of the
classes of K-flat complexes into a product.** -/
theorem preservesLimit_derivedSheafHom_flip_model
    (A : ℕ → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [HasCoproduct A] (hA : ∀ j, DCAG.SheafOfModules.IsKFlat X.O (A j))
    (B : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    [B.IsKInjective] :
    PreservesLimit (Discrete.functor fun j : ℕ => op (DerivedCategory.Q.obj (A j)))
      ((derivedSheafHomBifunctor X).flip.obj (DerivedCategory.Q.obj B)) := by
  set F := (derivedSheafHomBifunctor X).flip.obj (DerivedCategory.Q.obj B)
  set C : ℕ → CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ :=
    fun j => (sheafHomComplex X (A j) B).obj
  have hfan : IsLimit (Fan.mk (op (DerivedCategory.Q.obj (∐ A)))
      (fun j : ℕ => (DerivedCategory.Q.map (Sigma.ι A j)).op)) :=
    Cofan.IsColimit.op (isColimit_cofan_map DerivedCategory.Q (coproductIsCoproduct A))
  refine preservesLimit_of_preserves_limit_cone hfan ?_
  refine (Fan.isLimitMapConeEquiv F
    (fun j : ℕ => op (DerivedCategory.Q.obj (A j))) _).symm ?_
  have hiso := isIso_homSigmaComparison X A B
  refine isLimit_fan_of_iso (isLimit_fan_Q_pi C
    fun j => isKInjective_sheafHomComplex_of_isKFlat X (A j) B (hA j)) _
    (derivedSheafHomComparison X (∐ A) B ≪≫
      DerivedCategory.Q.mapIso (asIso (homSigmaComparison X A B)))
    (fun j => (derivedSheafHomComparison X (A j) B).symm) _ (fun j => ?_)
  have hnat := derivedSheafHomComparison_naturality_id_target X B (Sigma.ι A j)
  have hθ : DerivedCategory.Q.map (homSigmaComparison X A B) ≫
      DerivedCategory.Q.map (Pi.π C j) =
      DerivedCategory.Q.map (homMap X (Sigma.ι A j) (𝟙 B)) := by
    rw [← DerivedCategory.Q.map_comp, homSigmaComparison_π]
  rw [← Iso.eq_comp_inv] at hnat
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Iso.symm_hom, fan_mk_proj]
  rw [Category.assoc, ← Category.assoc (DerivedCategory.Q.map (homSigmaComparison X A B)), hθ,
    ← Category.assoc]
  exact hnat

/-- **Derived internal Hom into a fixed object turns a countable direct sum into a product.** For
every `E ∈ D(𝒪)` and every countable family `(Kₙ)` of objects of `D(𝒪)`, the functor
`R𝑆heafHom_𝒪(-, E) : D(𝒪)ᵒᵖ ⥤ D(𝒪)` preserves the product of the family `(op Kₙ)` in `D(𝒪)ᵒᵖ`,
that is it carries the direct sum of the `Kₙ` to the product of the `R𝑆heafHom_𝒪(Kₙ, E)`. -/
theorem preservesLimit_derivedSheafHom_flip
    (K : ℕ → DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (E : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    PreservesLimit (Discrete.functor fun n : ℕ => op (K n))
      ((derivedSheafHomBifunctor X).flip.obj E) := by
  have hmodel : PreservesLimit
      (Discrete.functor fun n : ℕ => op (DerivedCategory.Q.obj (kFlatModel X (K n))))
      ((derivedSheafHomBifunctor X).flip.obj
        (DerivedCategory.Q.obj (kInjectiveModel X E))) := by
    have : (kInjectiveModel X E).IsKInjective := isKInjective_kInjectiveModel X E
    exact preservesLimit_derivedSheafHom_flip_model X (fun n => kFlatModel X (K n))
      (fun n => isKFlat_kFlatModel X (K n)) (kInjectiveModel X E)
  have hK : PreservesLimit (Discrete.functor fun n : ℕ => op (K n))
      ((derivedSheafHomBifunctor X).flip.obj
        (DerivedCategory.Q.obj (kInjectiveModel X E))) :=
    preservesLimit_of_iso_diagram _
      (Discrete.natIso (F := Discrete.functor fun n : ℕ =>
          op (DerivedCategory.Q.obj (kFlatModel X (K n))))
        (G := Discrete.functor fun n : ℕ => op (K n))
        (fun n => (kFlatModelIso X (K n.as)).symm.op))
  exact preservesLimit_of_natIso _
    ((derivedSheafHomBifunctor X).flip.mapIso (kInjectiveModelIso X E))

end Derived

end AlgebraicGeometry.RingedSite

end
